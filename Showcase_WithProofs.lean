import Mathlib
import T21.End
import T21.ShapePolyhedron

/-!
# The Thomson problem for 21 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 21`: the minimizer consists of one point on an axis and of
twenty further points in five layers of four points each. It is unique up to orthogonal
transformations and relabelling of the points, its symmetry group consists of the identity, the
rotation by `π` about the axis and the reflections in two planes through the axis (the group `C₂ᵥ`),
and its convex hull is a polyhedron with 57 edges and 38 triangular faces.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section

namespace Thomson21

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-one distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 21 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 210 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 21 → Point) : ℝ :=
  ∑ i : Fin 21, ∑ j : Fin 21 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 21)` is the type of the permutations of the
labels `0, …, 20`. -/
def Congruent (Y Z : Fin 21 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 21)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 21 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## One point on the axis and five layers of four points -/

/-- The point of the unit sphere in the direction of the vector `(x, y, z)`: the vector divided by
its length `√(x² + y² + z²)`. Here `!₂[x, y, z]` is the Euclidean vector with coordinates
`(x, y, z)`. -/
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

/-- `X(p)` is a family of 21 points on the unit sphere that depends on ten real numbers
`p = (p 0, …, p 9)`. The label `0` is the point `(0, 0, 1)`. The other points lie in five layers of
four points, which have, from top to bottom, the labels `1, …, 4`, then `5, …, 8`, then
`9, …, 12`, then `13, …, 16`, then `17, …, 20`. Every layer is mapped onto itself by the changes of
sign of the first and of the second coordinate. In the second and in the fourth layer the four
points have the same height, in the other layers the two pairs of points `(±x, 0, z)` and
`(0, ±y, z')` have slightly different heights.
Here `![x₀, …, x₂₀]` is the family with the entries `x₀, …, x₂₀`. -/
def X (p : Fin 10 → ℝ) : Fin 21 → Point :=
  ![direction 0 0 1,
    direction 0 (p 0) 1, direction 0 (-p 0) 1, direction (p 1) 0 1, direction (-p 1) 0 1,
    direction 1 (p 2) (p 3), direction 1 (-p 2) (p 3),
      direction (-1) (p 2) (p 3), direction (-1) (-p 2) (p 3),
    direction 1 0 (p 4), direction (-1) 0 (p 4), direction 0 1 (p 5), direction 0 (-1) (p 5),
    direction 1 (p 6) (p 7), direction 1 (-p 6) (p 7),
      direction (-1) (p 6) (p 7), direction (-1) (-p 6) (p 7),
    direction 0 (p 8) (-1), direction 0 (-p 8) (-1),
      direction (p 9) 0 (-1), direction (-p 9) 0 (-1)]

/-- Ten decimal numbers with six decimal places, which approximate the ten parameters `p` of the
theorem. -/
def p₁ : Fin 10 → ℝ :=
  ![0.976558, 0.983694, 1.004496, 0.527675, -0.073094,
    -0.069308, 0.973874, -0.621340, 0.690824, 0.623170]

/-- `p` is a critical point: every coordinate `p k` differs by at most `10⁻⁶` from the decimal
number `p₁ k`, and the ten partial derivatives of the energy `E(X(q))` vanish at `q = p`. Here
`Function.update p k t` is the vector `p` with its coordinate `k` replaced by `t`. -/
def IsCriticalPoint (p : Fin 10 → ℝ) : Prop :=
  (∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => E (X (Function.update p k t))) 0 (p k)

/-! ## The symmetry group -/

/-- The map `(x, y, z) ↦ (s x, t y, z)`. For `s, t = 1` or `-1` these are four orthogonal
transformations that fix the axis through `(0, 0, 1)`: the identity (`s = t = 1`), the reflections
in the planes `x = 0` (`s = -1`, `t = 1`) and `y = 0` (`s = 1`, `t = -1`), and the rotation by `π`
about the axis (`s = t = -1`). -/
def signChange (s t : ℝ) (v : Point) : Point :=
  !₂[s * v 0, t * v 1, v 2]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 20}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 21 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `C₂ᵥ` of order four: the four maps `signChange s t` with
`s, t = 1` or `-1` are symmetries of `Z`, and every orthogonal transformation that is a symmetry of
`Z` is one of them. Here `⇑U` is the orthogonal transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupC2v (Z : Fin 21 → Point) : Prop :=
  (∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → IsSymmetry (signChange s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z →
      ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ⇑U = signChange s t

/-! ## The polyhedron -/

/-- The 57 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 21 × Fin 21) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 7), (1, 11), (2, 3), (2, 4),
   (2, 6), (2, 8), (2, 12), (3, 5), (3, 6), (3, 9), (4, 7), (4, 8), (4, 10), (5, 9), (5, 11),
   (5, 13), (6, 9), (6, 12), (6, 14), (7, 10), (7, 11), (7, 15), (8, 10), (8, 12), (8, 16),
   (9, 13), (9, 14), (9, 19), (10, 15), (10, 16), (10, 20), (11, 13), (11, 15), (11, 17),
   (12, 14), (12, 16), (12, 18), (13, 17), (13, 19), (14, 18), (14, 19), (15, 17), (15, 20),
   (16, 18), (16, 20), (17, 19), (17, 20), (18, 19), (18, 20), (19, 20)]

/-- The 38 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 21 × Fin 21 × Fin 21) :=
  [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (1, 3, 5), (1, 4, 7), (1, 5, 11), (1, 7, 11),
   (2, 3, 6), (2, 4, 8), (2, 6, 12), (2, 8, 12), (3, 5, 9), (3, 6, 9), (4, 7, 10), (4, 8, 10),
   (5, 9, 13), (5, 11, 13), (6, 9, 14), (6, 12, 14), (7, 10, 15), (7, 11, 15), (8, 10, 16),
   (8, 12, 16), (9, 13, 19), (9, 14, 19), (10, 15, 20), (10, 16, 20), (11, 13, 17), (11, 15, 17),
   (12, 14, 18), (12, 16, 18), (13, 17, 19), (14, 18, 19), (15, 17, 20), (16, 18, 20),
   (17, 19, 20), (18, 19, 20)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 21 → Point) (S : Set (Fin 21)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 21 vertices `Z 0, …, Z 20`, the 57 edges of the
list `edges` and the 38 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 21 → Point) : Prop :=
  ∀ S : Set (Fin 21), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

/-! ## The main theorem -/

/-- Ten decimal numbers with 100 decimal places, which approximate the ten parameters `p` of the
theorem from below. -/
def p₀ : Fin 10 → ℝ :=
  ![0.9765580200857912054985318398247372839256926196624190548402188087553620147931534390981650951162413412,
    0.9836944444373658887514309802310087478673250827338115695639751858913531046276662771941817283708395476,
    1.0044964661565565180466392203818152026688275759996262797692607121151468536197695286185579161922491825,
    0.5276748522182627775982398169785018240622069927765272872690939716651513698179646053513344488470663694,
    -0.0730937659487824077927059849844019586924701872022444352762679257083709215323951244856123408661414217,
    -0.0693083846629566898724922462387870464583867526589064031313763853409533070384296783456551622787118718,
    0.9738744366364836528580888371436650653844381000307969676183225535833376702721068385092584971776588470,
    -0.6213401970768536788904170093190959774771115528287265551580123385555719789601158600611335961921737535,
    0.6908236451046371946129368279330540614976576380070116179965839367849868178950932163882624821199530607,
    0.6231698264498069784374510075629731018189834441325025678092859232215521000959280662736772912827331259]

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  167.6416223992704410073915893422896312524693343310424314980087730945531568645011905940392227771479956583

/-! ## The proof

The library `T21` proves the theorem for the configuration `T21.conf l` with the energy `T21.energy`
(`T21.thomson21`), and its module `T21.ShapePolyhedron` proves the statement about the polyhedron.
The library lists the points and the parameters in another order. The lemmas below translate the
definitions of the library into those of this file. -/

/-- The point with the label `i` in this file has the label `label i` in the library. -/
def label : Equiv.Perm (Fin 21) where
  toFun := ![17, 6, 16, 20, 7, 8, 19, 10, 11, 14, 12, 15, 13, 18, 9, 4, 3, 0, 2, 1, 5]
  invFun := ![17, 19, 18, 16, 15, 20, 1, 4, 5, 14, 7, 8, 10, 12, 9, 11, 2, 0, 13, 6, 3]
  left_inv := by decide
  right_inv := by decide

/-- The parameter `p k` of this file is the parameter with the number `param k` in the library. -/
def param : Equiv.Perm (Fin 10) where
  toFun := ![4, 5, 6, 7, 8, 9, 2, 3, 0, 1]
  invFun := ![8, 9, 6, 7, 0, 1, 2, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

/-- The point in the direction `w`, written as in the library. -/
theorem direction_eq (w : Fin 3 → ℝ) : direction (w 0) (w 1) (w 2) =
    WithLp.toLp 2 fun m => w m / √(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  ext m
  fin_cases m <;> simp [direction, div_eq_inv_mul]

/-- The configuration `X p` is the configuration of the library with the same parameters, up to the
order of the points and of the parameters. -/
theorem X_eq (p : Fin 10 → ℝ) : X p = T21.conf (p ∘ param.symm) ∘ label := by
  funext i
  refine Eq.trans ?_ (direction_eq (T21.coords (p ∘ param.symm) (label i)))
  fin_cases i <;> rfl

/-- The energy is the energy of the library. -/
theorem E_eq : E = T21.energy := by
  funext Y
  simp only [E, T21.energy, Finset.sum_filter, one_div]

/-- The energy of `X p` is the energy of the library with the same parameters, because the energy
does not depend on the order of the points. -/
theorem E_X (p : Fin 10 → ℝ) : E (X p) = T21.F (p ∘ param.symm) := by
  rw [E_eq, X_eq, T21.energy_perm, T21.F]

/-- The critical points are the critical points of the library. -/
theorem isCriticalPoint_iff (p : Fin 10 → ℝ) :
    IsCriticalPoint p ↔ T21.Critical (p ∘ param.symm) := by
  have box : ∀ k, p₁ k = (![690824, 623170, 973874, -621340, 976558, 983694, 1004496, 527675,
      -73094, -69308] : Fin 10 → ℝ) (param k) / 10 ^ 6 := by
    intro k; fin_cases k <;> simp [p₁, param] <;> norm_num
  have value : ∀ k, (p ∘ param.symm) (param k) = p k := fun k => by simp
  refine and_congr (param.forall_congr fun k => ?_) (param.forall_congr fun k => ?_)
  · rw [box, value]
  · rw [value]
    simp only [E_X, Function.update_comp_equiv, Equiv.symm_symm]

/-- The ten decimal numbers are those of the library. -/
theorem p₀_eq (k : Fin 10) : p₀ k = T21.p0 (param k) := by
  fin_cases k <;> simp [p₀, T21.p0, param] <;> norm_num

/-- The maps `signChange s t` with `s, t = 1` or `-1` are orthogonal transformations. -/
theorem exists_signChange {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ U : Point ≃ₗᵢ[ℝ] Point, ⇑U = signChange s t := by
  have key : ∀ k : Bool × Bool, ⇑(T21.Ref.symMap k) =
      signChange (T21.Ref.sg k.1) (T21.Ref.sg k.2) := by
    intro k; funext v; ext m
    fin_cases m
    · rfl
    · rfl
    · exact one_mul _
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  exacts [⟨_, key (false, false)⟩, ⟨_, key (false, true)⟩, ⟨_, key (true, false)⟩,
    ⟨_, key (true, true)⟩]

/-- The symmetry group, from the last statement of `T21.thomson21`: the orthogonal transformations
that map the set of the points onto itself are those with the property `T21.Symm4`. -/
theorem hasSymmetryGroupC2v {p : Fin 10 → ℝ} (h : ∀ R : T21.V ≃ₗᵢ[ℝ] T21.V,
    Set.range (R ∘ T21.conf (p ∘ param.symm)) = Set.range (T21.conf (p ∘ param.symm)) ↔
      T21.Symm4 R) :
    HasSymmetryGroupC2v (X p) := by
  have range : Set.range (X p) = Set.range (T21.conf (p ∘ param.symm)) := by
    rw [X_eq, label.surjective.range_comp]
  refine ⟨fun s t hs ht => ?_, fun U hU => ?_⟩
  · obtain ⟨U, hU⟩ := exists_signChange hs ht
    rw [← hU, IsSymmetry, range, ← Set.range_comp, h]
    exact ⟨s, t, hs, ht, fun v => by rw [hU]; exact ⟨rfl, rfl, rfl⟩⟩
  · rw [IsSymmetry, range, ← Set.range_comp, h] at hU
    obtain ⟨s, t, hs, ht, hv⟩ := hU
    refine ⟨s, t, hs, ht, funext fun v => ?_⟩
    ext m
    fin_cases m
    exacts [(hv v).1, (hv v).2.1, (hv v).2.2]

/-- The relation `Congruent` to `X p` is the congruence of the library to its configuration. -/
theorem congruent_iff (Y : Fin 21 → Point) (p : Fin 10 → ℝ) :
    Congruent Y (X p) ↔ T21.Congruent Y (T21.conf (p ∘ param.symm)) := by
  rw [X_eq]
  constructor
  · rintro ⟨U, σ, h⟩
    exact ⟨U, σ.trans label, h⟩
  · rintro ⟨U, σ, h⟩
    exact ⟨U, σ.trans label.symm, fun i => by simp [h i]⟩

/-- The polyhedron, from `T21.Shape.polyhedron`. The module `T21.ShapeDefs` contains the definitions
of this file word for word, so that the two statements are the same. -/
theorem isPolyhedron {p : Fin 10 → ℝ} (h : IsCriticalPoint p) : IsPolyhedron (X p) :=
  T21.Shape.polyhedron fun k => (h.1 k).trans (by norm_num)

/-- **The Thomson problem for 21 points.** There are ten real numbers `p = (p 0, …, p 9)` with the
following properties.

* Each `p k` lies strictly between `p₀ k` and `p₀ k + 10⁻¹⁰⁰`.
* `p` is the only critical point: it is the only point `q` whose coordinates differ by at most
  `10⁻⁶` from the ten numbers `p₁` and at which the ten partial derivatives of the energy `E(X(q))`
  vanish. This determines the ten numbers.
* `X(p)` is a configuration of 21 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X(p)) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X(p)` by an
  orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(p)` is the group `C₂ᵥ` of order four: the maps
  `(x, y, z) ↦ (±x, ±y, z)` map the set of the points of `X(p)` onto itself, and they are the only
  orthogonal transformations with this property.
* The convex hull of `X(p)` is a polyhedron with 21 vertices, 57 edges and 38 triangular faces: a
  plane that has all points of `X(p)` on one side and contains one of them contains exactly one of
  them, or the two points of one of the 57 edges, or the three points of one of the 38 triangles,
  and each of these sets occurs.
* The minimal energy `E(X(p))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the digits of
  `E₀` are its first 100 decimal places.

Every minimizer arises from `X(p)` by an orthogonal transformation and a relabelling of the points,
so that its symmetry group and its convex hull arise from those of `X(p)` by the same orthogonal
transformation. -/
theorem thomson_21_points :
    ∃ p : Fin 10 → ℝ,
      (∀ k, p₀ k < p k ∧ p k < p₀ k + 1 / 10 ^ 100) ∧
      (∀ q, IsCriticalPoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p) ∧
      HasSymmetryGroupC2v (X p) ∧
      IsPolyhedron (X p) ∧
      E₀ < E (X p) ∧ E (X p) < E₀ + 1 / 10 ^ 100 := by
  obtain ⟨l, hcrit, huniq, hp, hE, hE', hX, hmin, hsym⟩ := T21.thomson21
  -- the parameters in the order of this file
  obtain ⟨p, rfl⟩ : ∃ p : Fin 10 → ℝ, l = p ∘ param.symm := ⟨l ∘ param, by funext k; simp⟩
  have eE : E₀ = T21.e0 := by norm_num [E₀, T21.e0]
  have crit : IsCriticalPoint p := (isCriticalPoint_iff p).2 hcrit
  refine ⟨p, fun k => ?_, fun q => ⟨fun hq => ?_, ?_⟩, ⟨⟨?_, ?_⟩, fun Y hY => ?_⟩,
    hasSymmetryGroupC2v hsym, isPolyhedron crit, ?_⟩
  · -- the digits of the parameters
    rw [p₀_eq]
    simpa using hp (param k)
  · -- the critical point is unique
    exact param.symm.surjective.injective_comp_right (huniq _ ((isCriticalPoint_iff q).1 hq))
  · rintro rfl
    exact crit
  · -- the points are distinct points of the unit sphere
    intro i
    rw [X_eq]
    exact hX.2 _
  · rw [X_eq]
    exact hX.1.comp label.injective
  · -- the global minimum and its uniqueness
    rw [congruent_iff, E_X, E_eq]
    exact hmin Y ⟨hY.2, hY.1⟩
  · -- the digits of the energy
    rw [E_X, eE]
    exact ⟨hE, hE'⟩

end Thomson21

/-- info: 'Thomson21.thomson_21_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson21.thomson_21_points
