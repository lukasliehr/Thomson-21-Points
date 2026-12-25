import T21.FanEdge
import T21.FanUnique
import T21.TwoSupport

/-! A long edge `i j` of the hull whose two faces do not form a convex quadrilateral at `i`. Then the contacts of `i` lie in a closed
half-plane (S11), and in a suitable orthonormal frame `Y i, e, f` all points satisfy `t + a u + b w ≤ 1` for every pair `a, b`
between the planes of the two faces. No energy is used here. -/

namespace T21
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Long

/-- An orthonormal basis. -/
structure Frame3 (x e f : V) : Prop where
  xx : ‖x‖ = 1
  ee : ‖e‖ = 1
  ff : ‖f‖ = 1
  xe : ⟪x, e⟫ = 0
  xf : ⟪x, f⟫ = 0
  ef : ⟪e, f⟫ = 0

namespace Frame3
variable {x e f : V} (F : Frame3 x e f)
include F

theorem span (v : V) : v = ⟪x, v⟫ • x + ⟪e, v⟫ • e + ⟪f, v⟫ • f := by
  have on : Orthonormal ℝ ![x, e, f] := by
    refine ⟨fun a => ?_, fun a b ab => ?_⟩
    · fin_cases a <;> simp [F.xx, F.ee, F.ff]
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl ab | (simp [F.xe, F.xf, F.ef]; done) | simp [real_inner_comm, F.xe, F.xf, F.ef]
  have c : Fintype.card (Fin 3) = Module.finrank ℝ V := by simp [V]
  let b := (basisOfOrthonormalOfCardEqFinrank on c).toOrthonormalBasis (by simpa using on)
  have hb : ∀ k, b k = ![x, e, f] k := fun k => by simp [b]
  have s := b.sum_repr v
  simp only [Fin.sum_univ_three, b.repr_apply_apply, hb] at s
  simpa using s.symm

theorem inner (v w : V) : ⟪v, w⟫ = ⟪x, v⟫ * ⟪x, w⟫ + ⟪e, v⟫ * ⟪e, w⟫ + ⟪f, v⟫ * ⟪f, w⟫ := by
  conv_lhs => rw [F.span v]
  simp only [inner_add_left, real_inner_smul_left]

theorem unit {v : V} (hv : ‖v‖ = 1) : ⟪x, v⟫ ^ 2 + ⟪e, v⟫ ^ 2 + ⟪f, v⟫ ^ 2 = 1 := by
  have := F.inner v v
  rw [real_inner_self_eq_norm_sq, hv] at this; linarith

theorem flip : Frame3 x e (-f) :=
  ⟨F.xx, F.ee, by rw [norm_neg, F.ff], F.xe, by rw [inner_neg_right, F.xf, neg_zero], by rw [inner_neg_right, F.ef, neg_zero]⟩
end Frame3

/-! ### Real inequalities -/

/-- The plane of a face passes at a certain distance beside the first point. -/
theorem steep {U W d u w d' A B θ : ℝ} (U0 : 0 < U) (u0 : u ≤ 0) (h1 : A * U + B * W = d) (h2 : A * u + B * w = d')
    (w1 : θ * W ≤ d) (w2 : θ * w ≤ d') (s : 0 < U * w - W * u) : θ ≤ B := by
  have e : B * (U * w - W * u) = U * d' - u * d := by linear_combination U * h2 - u * h1
  have a := mul_nonneg U0.le (sub_nonneg.mpr w2)
  have b := mul_nonneg (neg_nonneg.mpr u0) (sub_nonneg.mpr w1)
  have : 0 ≤ (B - θ) * (U * w - W * u) := by linarith
  linarith [nonneg_of_mul_nonneg_left this s]

/-- Every plane between the planes of the two faces is below all points. -/
theorem between {U W d A₁ B₁ A₂ B₂ a b θ : ℝ} (d0 : 0 < d) (U0 : 0 < U) (θ0 : 0 < θ) (h1 : A₁ * U + B₁ * W = d)
    (h2 : A₂ * U + B₂ * W = d) (b1 : θ ≤ B₁) (b2 : B₂ ≤ -θ) (c1 : a * U + b * W ≤ d) (c2 : |b| * d ≤ θ * (a * U + b * W))
    {y₀ y₁ y₂ : ℝ} (y0 : y₀ ≤ 1) (k1 : y₀ + A₁ * y₁ + B₁ * y₂ ≤ 1) (k2 : y₀ + A₂ * y₁ + B₂ * y₂ ≤ 1) : y₀ + a * y₁ + b * y₂ ≤ 1 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = a * U + b * W := ⟨_, rfl⟩
  rw [← hZ] at c1 c2
  have Z0 : 0 ≤ Z := by
    have : 0 ≤ θ * Z := (mul_nonneg (abs_nonneg b) d0.le).trans c2
    exact nonneg_of_mul_nonneg_right this θ0
  have ab := abs_le.mp (le_refl |b|)
  have bd1 := mul_le_mul_of_nonneg_right ab.1 d0.le
  have bd2 := mul_le_mul_of_nonneg_right ab.2 d0.le
  have p1 := mul_le_mul_of_nonneg_right b1 Z0
  have p2 := mul_le_mul_of_nonneg_right b2 Z0
  have L1 : 0 ≤ b * d - B₂ * Z := by linarith
  have L2 : 0 ≤ B₁ * Z - b * d := by linarith
  have G : 0 < B₁ - B₂ := by linarith
  have eb : b * (d * (B₁ - B₂)) = (b * d - B₂ * Z) * B₁ + (B₁ * Z - b * d) * B₂ := by ring
  have ea : a * (d * (B₁ - B₂)) = (b * d - B₂ * Z) * A₁ + (B₁ * Z - b * d) * A₂ := by
    apply mul_right_cancel₀ U0.ne'
    rw [hZ]
    linear_combination (-(b * d - B₂ * (a * U + b * W))) * h1 - (B₁ * (a * U + b * W) - b * d) * h2
  have sm := mul_nonneg (mul_nonneg G.le (sub_nonneg.mpr c1)) (sub_nonneg.mpr y0)
  have q1 := mul_nonneg L1 (sub_nonneg.mpr k1)
  have q2 := mul_nonneg L2 (sub_nonneg.mpr k2)
  have key : 0 ≤ (1 - (y₀ + a * y₁ + b * y₂)) * (d * (B₁ - B₂)) := by
    have : (1 - (y₀ + a * y₁ + b * y₂)) * (d * (B₁ - B₂)) =
        (b * d - B₂ * Z) * (1 - (y₀ + A₁ * y₁ + B₁ * y₂)) + (B₁ * Z - b * d) * (1 - (y₀ + A₂ * y₁ + B₂ * y₂)) +
          (B₁ - B₂) * (d - Z) * (1 - y₀) := by
      linear_combination (-y₁) * ea - y₂ * eb
    rw [this]; linarith
  linarith [nonneg_of_mul_nonneg_left key (mul_pos d0 G)]

/-- `θ` is a lower bound of the tangent of half the angle between two points. -/
theorem half_tan {t w : ℝ} (t1 : t ≤ 0.82) (h : w ^ 2 ≤ 1 - t ^ 2) : 0.31448 * w ≤ 1 - t := by
  by_contra! bad
  have : (1 - t) ^ 2 < (0.31448 * w) ^ 2 := pow_lt_pow_left₀ bad (by linarith) (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr (t1.trans (by norm_num : (0.82 : ℝ) ≤ 1)))]

/-- The position of the second end `(t, u, w)` in the frame: the plane of a face is higher than 0.78. -/
theorem region {U W d A B : ℝ} (d0 : 0 ≤ d) (W0 : W ≤ 0) (h1 : A * U + B * W = d) (b1 : 0.31448 ≤ B)
    (n : (1 + A ^ 2 + B ^ 2) * 0.78 ^ 2 ≤ 1) : (d - 0.31448 * W) ^ 2 ≤ 0.54476 * U ^ 2 := by
  have a : d - 0.31448 * W ≤ A * U := by nlinarith
  have b : (d - 0.31448 * W) ^ 2 ≤ (A * U) ^ 2 := pow_le_pow_left₀ (by nlinarith) a 2
  have c : A ^ 2 ≤ 0.54476 := by nlinarith
  calc _ ≤ _ := b
    _ = A ^ 2 * U ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (sq_nonneg U)

/-! ### The frame of a long edge -/

/-- All that the energy estimate uses about a long edge with a quadrilateral that is not convex at `i`. -/
structure Data (Y : Config) (i j : Label) (e f : V) : Prop where
  fr : Frame3 (Y i) e f
  u0 : 0 < ⟪e, Y j⟫
  w0 : ⟪f, Y j⟫ ≤ 0
  rule : ∀ p, p ≠ i → chord Y i p ≤ con% → ⟪e, Y p⟫ ≤ 0
  reg : (1 - ⟪Y i, Y j⟫ - 0.31448 * ⟪f, Y j⟫) ^ 2 ≤ 0.54476 * ⟪e, Y j⟫ ^ 2
  cap : ∀ a b : ℝ, a * ⟪e, Y j⟫ + b * ⟪f, Y j⟫ ≤ 1 - ⟪Y i, Y j⟫ →
    |b| * (1 - ⟪Y i, Y j⟫) ≤ 0.31448 * (a * ⟪e, Y j⟫ + b * ⟪f, Y j⟫) → ∀ p, ⟪Y i, Y p⟫ + a * ⟪e, Y p⟫ + b * ⟪f, Y p⟫ ≤ 1

/-- A point in the open angle between `j` and `k` at `i` is not joined to `i`. -/
theorem no_edge_inside {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y cap%) {i j k p : Label}
    (t : {i, j, k} ∈ A.tiles) (pj : p ≠ j) (pk : p ≠ k) {α β γ : ℝ} (β0 : 0 < β) (γ0 : 0 ≤ γ)
    (e : Y p = α • Y i + β • Y j + γ • Y k) : ¬ A.Edge i p := by
  intro ed
  have n0 : (0 : ℝ) ≤ cap% := by norm_num
  obtain ⟨ij, ik, jk⟩ := tile_ne A t
  obtain ⟨ip, s, hs, is, ps⟩ := (A.edge ..).mp ed
  obtain ⟨q, iq, pq, rfl⟩ := third_of_tile (A.tile_card hs) ip is ps
  obtain ⟨M, M0, M1⟩ : ∃ M : ℝ, 0 < M ∧ 0 < M + α := ⟨|α| + 1, by positivity, by linarith [neg_abs_le α]⟩
  obtain ⟨w, hw⟩ : ∃ w : V, w = M • Y i + (1 : ℝ) • Y p + (0 : ℝ) • Y q := ⟨_, rfl⟩
  have hw' : w = (M + α) • Y i + β • Y j + γ • Y k := by rw [hw, e]; module
  have p1 : (M + 1 + 0)⁻¹ • w ∈ geomCell Y {i, p, q} := by
    rw [hw]; exact normalized_triple Y i p q M0.le zero_le_one le_rfl (by linarith)
  have p2 : (M + α + β + γ)⁻¹ • w ∈ geomCell Y {i, j, k} := by
    rw [hw']; exact normalized_triple Y i j k M1.le β0.le γ0 (by linarith)
  have eq := boundary_same_ray hy n0 cap (inv_pos.mpr (by linarith : 0 < M + 1 + 0)) (inv_pos.mpr (by linarith : 0 < M + α + β + γ)) w
    (A.tile_boundary hy n0 cap hs p1) (A.tile_boundary hy n0 cap t p2)
  have both : (M + α + β + γ)⁻¹ • w ∈ geomCell Y {i, j, k} ∩ geomCell Y {i, p, q} := ⟨p2, by rw [← eq]; exact p1⟩
  rw [A.tile_intersection hy n0 cap t hs] at both
  have c0 : (M + α + β + γ)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have n1 : sideMap (Y i) (Y k) (Y j) ≠ 0 := A.side_nonzero hy n0 cap (by rw [perm1]; exact t) ik ij jk.symm
  have n2 : sideMap (Y i) (Y j) (Y k) ≠ 0 := A.side_nonzero hy n0 cap t ij ik jk
  have jq : j = q := by
    by_contra bad
    have sub : ({i, j, k} : Finset Label) ∩ {i, p, q} ⊆ {i, k} := by
      intro z hz; simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢; grind
    have zero := span_pair_side Y i k (cell_mono Y sub both)
    change sideMap (Y i) (Y k) _ = 0 at zero
    rw [hw'] at zero
    simp only [map_smul, map_add, side_first, side_second, smul_eq_mul, mul_zero, add_zero, zero_add] at zero
    exact mul_ne_zero c0 (mul_ne_zero β0.ne' n1) zero
  subst jq
  rcases γ0.eq_or_lt with g | g
  · have n3 := A.side_nonzero hy n0 cap hs ip iq pq
    rw [← g, zero_smul, add_zero] at e
    apply n3
    have c := side_cyclic (Y p) (Y j) (Y i)
    rw [← side_cyclic, ← side_cyclic, e]
    have : ∀ a b : V, sideMap b a (α • a + β • b) = 0 := fun a b => by
      rw [map_add, map_smul, map_smul, side_first, side_second]; simp
    exact this _ _
  · have sub : ({i, j, k} : Finset Label) ∩ {i, p, j} ⊆ {i, j} := by
      intro z hz; simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢; grind
    have zero := span_pair_side Y i j (cell_mono Y sub both)
    change sideMap (Y i) (Y j) _ = 0 at zero
    rw [hw'] at zero
    simp only [map_smul, map_add, side_first, side_second, smul_eq_mul, mul_zero, add_zero, zero_add] at zero
    exact mul_ne_zero c0 (mul_ne_zero g.ne' n2) zero

/-- A unit vector orthogonal to `x` and `z` on the side of `y`. -/
theorem normal_toward {x y z : V} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (xz : ⟪x, z⟫ ^ 2 < 1) (h : sideMap x y z ≠ 0) :
    ∃ e : V, ‖e‖ = 1 ∧ ⟪x, e⟫ = 0 ∧ ⟪e, z⟫ = 0 ∧ 0 < ⟪e, y⟫ := by
  have xx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have zz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have zx : ⟪z, x⟫ = ⟪x, z⟫ := real_inner_comm _ _
  have d0 : 1 - ⟪x, z⟫ ^ 2 ≠ 0 := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = (⟪z, y⟫ - ⟪x, z⟫ * ⟪x, y⟫) / (1 - ⟪x, z⟫ ^ 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : V, g = y - (⟪x, y⟫ - β * ⟪x, z⟫) • x - β • z := ⟨_, rfl⟩
  have gx : ⟪x, g⟫ = 0 := by
    rw [hg]; simp only [inner_sub_right, real_inner_smul_right, xx]; ring
  have gz : ⟪z, g⟫ = 0 := by
    rw [hg]; simp only [inner_sub_right, real_inner_smul_right, zz, zx]
    rw [hβ]; field_simp; ring
  have g0 : g ≠ 0 := by
    intro e
    rw [hg, sub_sub, sub_eq_zero] at e
    apply h
    rw [← side_cyclic, ← side_cyclic, e]
    rw [side_cyclic, side_cyclic]
    have : ∀ a b : V, ∀ r s : ℝ, sideMap a (r • a + s • b) b = 0 := fun a b r s => by
      rw [← side_cyclic, ← side_cyclic, map_add, map_smul, map_smul, side_first, side_second]; simp
    exact this _ _ _ _
  have n0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  have gy : ⟪g, y⟫ = ‖g‖ ^ 2 := by
    have a := congrArg (fun v => ⟪g, v⟫) hg
    simp only [inner_sub_right, real_inner_smul_right] at a
    rw [real_inner_comm x g, gx, real_inner_comm z g, gz, real_inner_self_eq_norm_sq] at a
    linarith
  refine ⟨‖g‖⁻¹ • g, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  · rw [real_inner_smul_right, gx, mul_zero]
  · rw [real_inner_smul_left, real_inner_comm z g, gz, mul_zero]
  · rw [real_inner_smul_left, gy]; positivity

/-- The plane of a face at `i` in the frame. -/
theorem plane_coords {Y : Config} (hy : admissible Y) (cap : Cap Y cap%) (A : Faceted Y) {i : Label} {e f : V} (F : Frame3 (Y i) e f)
    {t : Finset Label} (ht : t ∈ A.tiles) (hi : i ∈ t) :
    ∃ a b : ℝ, (∀ p, ⟪Y i, Y p⟫ + a * ⟪e, Y p⟫ + b * ⟪f, Y p⟫ ≤ 1) ∧ (∀ p ∈ t, a * ⟪e, Y p⟫ + b * ⟪f, Y p⟫ = 1 - ⟪Y i, Y p⟫) ∧
      (1 + a ^ 2 + b ^ 2) * 0.78 ^ 2 ≤ 1 := by
  obtain ⟨n, s, hn, hs, on, le⟩ := A.tile_plane cap ht
  have s0 : 0 < s := by linarith
  have ni : ⟪Y i, n⟫ = s := by rw [real_inner_comm]; exact on i hi
  have co (p : Label) : ⟪Y i, Y p⟫ + ⟪e, n⟫ / s * ⟪e, Y p⟫ + ⟪f, n⟫ / s * ⟪f, Y p⟫ = ⟪n, Y p⟫ / s := by
    rw [F.inner n (Y p), ni]; field_simp
  refine ⟨⟪e, n⟫ / s, ⟪f, n⟫ / s, fun p => ?_, fun p hp => ?_, ?_⟩
  · rw [co, div_le_one s0]; exact le p
  · have := co p
    rw [on p hp, div_self s0.ne'] at this; linarith
  · have u := F.unit hn
    rw [ni] at u
    have e1 : 1 + (⟪e, n⟫ / s) ^ 2 + (⟪f, n⟫ / s) ^ 2 = 1 / s ^ 2 := by field_simp; linarith
    rw [e1, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

theorem of_planes {Y : Config} (hy : admissible Y) {i j : Label} {e f : V} (F : Frame3 (Y i) e f) (u0 : 0 < ⟪e, Y j⟫)
    (w0 : ⟪f, Y j⟫ ≤ 0) (c1 : ⟪Y i, Y j⟫ < 1) (rule : ∀ p, p ≠ i → chord Y i p ≤ con% → ⟪e, Y p⟫ ≤ 0) {a b a' b' : ℝ}
    (le : ∀ p, ⟪Y i, Y p⟫ + a * ⟪e, Y p⟫ + b * ⟪f, Y p⟫ ≤ 1) (le' : ∀ p, ⟪Y i, Y p⟫ + a' * ⟪e, Y p⟫ + b' * ⟪f, Y p⟫ ≤ 1)
    (on : a * ⟪e, Y j⟫ + b * ⟪f, Y j⟫ = 1 - ⟪Y i, Y j⟫) (on' : a' * ⟪e, Y j⟫ + b' * ⟪f, Y j⟫ = 1 - ⟪Y i, Y j⟫)
    (n : (1 + a ^ 2 + b ^ 2) * 0.78 ^ 2 ≤ 1) (hb : 0.31448 ≤ b) (hb' : 0.31448 ≤ -b') : Data Y i j e f where
  fr := F
  u0 := u0
  w0 := w0
  rule := rule
  reg := region (by linarith) w0 on hb n
  cap := fun r s h1 h2 p => between (by linarith) u0 (by norm_num) on on' hb (by linarith) h1 h2
    (by have := real_inner_le_norm (Y i) (Y p); rwa [hy.2, hy.2, one_mul] at this) (le p) (le' p)

theorem exists_data {Y : Config} (hy : minimizes Y) (h7 : S07) (h11 : S11) (h19 : S19) (A : Faceted Y) {i j k l : Label} (kl : k ≠ l)
    (t1 : {i, j, k} ∈ A.tiles) (t2 : {i, j, l} ∈ A.tiles) (long : con% < chord Y i j)
    (bad : |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y i) (Y j) (Y k) + |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y i) (Y j) (Y l) ≤ 0) :
    ∃ e f : V, Data Y i j e f := by
  have un := hy.1.2
  have cap := Fan.cap_of_S19 h19 hy
  have n0 : (0 : ℝ) ≤ cap% := by norm_num
  obtain ⟨ij, ik, jk⟩ := tile_ne A t1
  obtain ⟨-, il, jl⟩ := tile_ne A t2
  have hi (a b : Label) (ab : a ≠ b) : ⟪Y a, Y b⟫ < 0.82 := by
    have := chord_sq un a b; have := (h7 Y hy).2 a b ab; nlinarith
  have lo (a b : Label) : -1 ≤ ⟪Y a, Y b⟫ := by
    have := (abs_le.mp (abs_real_inner_le_norm (Y a) (Y b))).1; rwa [un, un, one_mul] at this
  have Sk := A.side_nonzero hy.1 n0 cap t1 ij ik jk
  have Sl := A.side_nonzero hy.1 n0 cap t2 ij il jl
  have opp := A.opposite_sides hy.1 n0 cap t1 t2 ij ik jk il jl kl
  -- the two points `k` and `i` are not opposite: they lie in a plane at a positive height
  have sq {a b c : Label} (t : {a, b, c} ∈ A.tiles) : ⟪Y a, Y c⟫ ^ 2 < 1 := by
    obtain ⟨n, s, hn, hs, on, -⟩ := A.tile_plane cap t
    have ac : a ≠ c := (tile_ne A t).2.1
    have lo := edge_product_of_support hn (un a) (un c) n0 (hs.trans_eq (on a (by simp)).symm) (hs.trans_eq (on c (by simp)).symm)
    have up := hi a c ac
    have lo1 : -1 < ⟪Y a, Y c⟫ := lt_of_le_of_lt (by norm_num) lo
    have up1 : ⟪Y a, Y c⟫ < 1 := lt_of_lt_of_le up (by norm_num)
    nlinarith
  obtain ⟨e, he, xe, ek, ej⟩ := normal_toward (un i) (un k) (sq t1) Sk
  -- the point `l` lies on the other side of `e`
  have xx : ⟪Y i, Y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un]; norm_num
  have yy : ⟪Y j, Y j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un]; norm_num
  have ex : ⟪e, Y i⟫ = 0 := by rw [real_inner_comm]; exact xe
  have xl := basis_expand (Y i) (Y j) (Y k) (Y l) Sk
  obtain ⟨α, hα⟩ : ∃ α, α = sideMap (Y l) (Y j) (Y k) / sideMap (Y i) (Y j) (Y k) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = sideMap (Y i) (Y l) (Y k) / sideMap (Y i) (Y j) (Y k) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = sideMap (Y i) (Y j) (Y l) / sideMap (Y i) (Y j) (Y k) := ⟨_, rfl⟩
  rw [← hα, ← hβ, ← hγ] at xl
  have γ0 : γ < 0 := by
    rw [hγ, div_eq_mul_inv]
    have : sideMap (Y i) (Y j) (Y l) * (sideMap (Y i) (Y j) (Y k))⁻¹ =
      (sideMap (Y i) (Y j) (Y k) * sideMap (Y i) (Y j) (Y l)) * ((sideMap (Y i) (Y j) (Y k))⁻¹) ^ 2 := by field_simp
    rw [this]; exact mul_neg_of_neg_of_pos opp (by positivity)
  have c1 : 0 < 1 - ⟪Y i, Y j⟫ ^ 2 := by
    have := sq (a := i) (b := k) (c := j) (by rw [perm1]; exact t1); linarith
  have β0 : β ≤ 0 := by
    have ang : Unique.ang (Y i) (Y j) (Y l) = β * (1 - ⟪Y i, Y j⟫ ^ 2) + γ * Unique.ang (Y i) (Y j) (Y k) := by
      unfold Unique.ang
      conv_lhs => rw [xl]
      simp only [inner_add_right, real_inner_smul_right, xx, yy, real_inner_comm (Y i) (Y j)]; ring
    have abs : |sideMap (Y i) (Y j) (Y l)| = -γ * |sideMap (Y i) (Y j) (Y k)| := by
      have : sideMap (Y i) (Y j) (Y l) = γ * sideMap (Y i) (Y j) (Y k) := by rw [hγ]; field_simp
      rw [this, abs_mul, abs_of_neg γ0]
    rw [ang, abs] at bad
    have : |sideMap (Y i) (Y j) (Y k)| * (1 - ⟪Y i, Y j⟫ ^ 2) * β ≤ 0 := by linarith
    by_contra! pos
    have := mul_pos (mul_pos (abs_pos.mpr Sk) c1) pos
    linarith
  have el : ⟪e, Y l⟫ ≤ 0 := by
    rw [xl]; simp only [inner_add_right, real_inner_smul_right, ex, ek]
    nlinarith
  -- the frame
  obtain ⟨f, F, fj⟩ : ∃ f : V, Frame3 (Y i) e f ∧ ⟪f, Y j⟫ ≤ 0 := by
    obtain ⟨f, o, fe⟩ := Two.exists_ortho (un i) e
    have F : Frame3 (Y i) e f := ⟨un i, he, o.he, xe, o.hxe, by rw [real_inner_comm]; exact fe⟩
    rcases le_total ⟪f, Y j⟫ 0 with h | h
    · exact ⟨f, F, h⟩
    · exact ⟨-f, F.flip, by rw [inner_neg_left]; linarith⟩
  have ruleC : ∀ p, p ≠ i → chord Y i p ≤ con% → ⟪e, Y p⟫ ≤ 0 := by
    intro p pi le
    by_contra! up
    have ed := h11 Y hy A i p ⟨pi.symm, le⟩
    have pj : p ≠ j := by rintro rfl; linarith
    have pk : p ≠ k := by rintro rfl; linarith
    have pl : p ≠ l := by rintro rfl; linarith
    have x1 := basis_expand (Y i) (Y j) (Y k) (Y p) Sk
    have x2 := basis_expand (Y i) (Y j) (Y l) (Y p) Sl
    have g1 := congrArg (fun v => ⟪e, v⟫) x1
    have g2 := congrArg (fun v => ⟪e, v⟫) x2
    simp only [inner_add_right, real_inner_smul_right, ex, ek, mul_zero, zero_add, add_zero] at g1 g2
    rcases le_or_gt 0 (sideMap (Y i) (Y j) (Y p) / sideMap (Y i) (Y j) (Y k)) with s | s
    · exact no_edge_inside A hy.1 cap t1 pj pk (pos_of_mul_pos_left (g1 ▸ up) ej.le) s x1 ed
    · have s' : 0 ≤ sideMap (Y i) (Y j) (Y p) / sideMap (Y i) (Y j) (Y l) := by
        have : sideMap (Y i) (Y j) (Y p) / sideMap (Y i) (Y j) (Y l) =
            (sideMap (Y i) (Y j) (Y p) / sideMap (Y i) (Y j) (Y k)) / γ := by rw [hγ]; field_simp
        rw [this]; exact (div_pos_of_neg_of_neg s γ0).le
      have := mul_nonpos_of_nonneg_of_nonpos s' el
      exact no_edge_inside A hy.1 cap t2 pj pl (pos_of_mul_pos_left (by linarith) ej.le) s' x2 ed
  -- the planes of the two faces
  obtain ⟨a, b, le, on, n⟩ := plane_coords hy.1 cap A F t1 (by simp)
  obtain ⟨a', b', le', on', n'⟩ := plane_coords hy.1 cap A F t2 (by simp)
  have hj := on j (by simp); have hk := on k (by simp)
  have hj' := on' j (by simp); have hl := on' l (by simp)
  have half (p : Label) (ip : i ≠ p) (s : ℝ) (hs : s ^ 2 = 1) : 0.31448 * (s * ⟪f, Y p⟫) ≤ 1 - ⟪Y i, Y p⟫ :=
    half_tan (hi i p ip).le (by rw [mul_pow, hs, one_mul]; have := F.unit (un p); nlinarith [sq_nonneg ⟪e, Y p⟫])
  have fl : ⟪e, Y j⟫ * ⟪f, Y l⟫ - ⟪f, Y j⟫ * ⟪e, Y l⟫ = γ * (⟪e, Y j⟫ * ⟪f, Y k⟫) := by
    have fx : ⟪f, Y i⟫ = 0 := by rw [real_inner_comm]; exact F.xf
    rw [xl]; simp only [inner_add_right, real_inner_smul_right, ex, ek, fx]; ring
  have fk : ⟪f, Y k⟫ ≠ 0 := by
    intro z
    have := F.unit (un k)
    rw [ek, z] at this
    have := sq t1; linarith
  have lt1 := (hi i j ij).trans (by norm_num : (0.82 : ℝ) < 1)
  rcases lt_or_gt_of_ne fk with s | s
  · have p := mul_pos ej (neg_pos.mpr s)
    refine ⟨e, f, of_planes hy.1 F ej fj lt1 ruleC le' le hj' hj n' ?_ ?_⟩
    · refine steep ej el hj' hl ?_ ?_ ?_
      · have := half j ij 1 (by norm_num); linarith
      · have := half l il 1 (by norm_num); linarith
      · rw [fl]; nlinarith
    · refine steep (A := a) (W := -⟪f, Y j⟫) (w := -⟪f, Y k⟫) (d := 1 - ⟪Y i, Y j⟫) (d' := 1 - ⟪Y i, Y k⟫) ej ek.le (by linarith) (by linarith) ?_ ?_ ?_
      · have := half j ij (-1) (by norm_num); linarith
      · have := half k ik (-1) (by norm_num); linarith
      · rw [ek]; linarith
  · have p := mul_pos ej s
    refine ⟨e, f, of_planes hy.1 F ej fj lt1 ruleC le le' hj hj' n ?_ ?_⟩
    · refine steep ej ek.le hj hk ?_ ?_ ?_
      · have := half j ij 1 (by norm_num); linarith
      · have := half k ik 1 (by norm_num); linarith
      · rw [ek]; linarith
    · refine steep (A := a') (W := -⟪f, Y j⟫) (w := -⟪f, Y l⟫) (d := 1 - ⟪Y i, Y j⟫) (d' := 1 - ⟪Y i, Y l⟫) ej el (by linarith) (by linarith) ?_ ?_ ?_
      · have := half j ij (-1) (by norm_num); linarith
      · have := half l il (-1) (by norm_num); linarith
      · have := mul_neg_of_neg_of_pos γ0 p; linarith


/-- What the energy certificate for the long edge states (`no_data` in `FanLongSound.lean`). -/
def NoData : Prop := ∀ (Y : Config) (i j : Label) (e f : V), minimizes Y → i ≠ j → con% < chord Y i j → ¬ Data Y i j e f

/-- The quadrilateral of the two faces at a long edge `ij` is strictly convex at `i`. -/
theorem convex (nd : NoData) {Y : Config} (hy : minimizes Y) (h7 : S07) (h11 : S11) (h19 : S19) (A : Faceted Y) {i j k l : Label}
    (kl : k ≠ l) (t1 : {i, j, k} ∈ A.tiles) (t2 : {i, j, l} ∈ A.tiles) (long : con% < chord Y i j) :
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y i) (Y j) (Y k) + |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y i) (Y j) (Y l) := by
  by_contra h
  obtain ⟨e, f, d⟩ := exists_data hy h7 h11 h19 A kl t1 t2 long (not_lt.mp h)
  exact nd Y i j e f hy (tile_ne A t1).1 long d

end Long
end
end T21
