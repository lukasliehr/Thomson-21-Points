import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation

/-!
# The definitions of the symmetry group and of the polyhedron

The definitions of `Showcase.lean` that describe the shape of the configuration `X(p)`, word for
word: its points, the decimal numbers `p₁`, the four maps of the group `C₂ᵥ`, and the lists of the
57 edges and of the 38 triangles.
-/

noncomputable section

namespace T21.Shape

open Real

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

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

end T21.Shape
