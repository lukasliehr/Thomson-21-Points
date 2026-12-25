import Mathlib.Data.Finset.DenselyOrdered
import T21.TwoTab
import T21.Interface

/-! A pair of points that no plane exposes has two points on different sides (`exposed_or`), and the losses
of `TwoWit.lean` have a nonnegative sum for them (`Major`). An exposed pair is an edge of every
triangulation of the hull (`edge_of_exposed`). -/
noncomputable section
namespace T21.Two
open Finset T21.CaseGeometry Zonal
open scoped RealInnerProductSpace

theorem edge_of_exposed {Y : Config} (hy : admissible Y) (A : Faceted Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h)
    {i j : Label} (ij : i ≠ j) {m : V} {d : ℝ} (mi : ⟪m, Y i⟫ = d) (mj : ⟪m, Y j⟫ = d)
    (lt : ∀ z, z ≠ i → z ≠ j → ⟪m, Y z⟫ < d) : A.Edge i j := by
  classical
  have le : ∀ z, ⟪m, Y z⟫ ≤ d := fun z => by
    by_cases zi : z = i
    · rw [zi, mi]
    by_cases zj : z = j
    · rw [zj, mj]
    exact (lt z zi zj).le
  have hull : convexHull ℝ (Set.range Y) ⊆ {p | ⟪m, p⟫ ≤ d} :=
    convexHull_min (by rintro _ ⟨z, rfl⟩; exact le z) (convex_halfSpace_le ((innerSL ℝ m).isLinear) d)
  have pin : edgeMid (Y i) (Y j) ∈ convexHull ℝ (Set.range Y) :=
    convexHull_mono (Set.image_subset_range _ _) (midpoint_mem Y i j)
  have pd : ⟪m, edgeMid (Y i) (Y j)⟫ = d := by
    rw [edgeMid, inner_add_right, inner_smul_right, inner_smul_right, mi, mj]; ring
  have m0 : 0 < ⟪m, m⟫ := by
    rw [real_inner_self_eq_norm_sq]
    refine pow_pos (norm_pos_iff.mpr ?_) 2
    rintro rfl
    obtain ⟨z, hz⟩ : ∃ z, z ∉ ({i, j} : Finset Label) := by
      by_contra no
      push Not at no
      have := card_le_card (fun z _ => no z : (univ : Finset Label) ⊆ {i, j})
      rw [card_univ, Fintype.card_fin] at this
      have := card_le_two (a := i) (b := j)
      omega
    simp only [mem_insert, mem_singleton, not_or] at hz
    have := lt z hz.1 hz.2
    simp only [inner_zero_left] at this mi
    linarith
  have fr : edgeMid (Y i) (Y j) ∈ frontier (convexHull ℝ (Set.range Y)) := by
    refine (mem_frontier_iff_notMem_interior pin).mpr fun inn => ?_
    have c : Filter.Tendsto (fun e : ℝ => edgeMid (Y i) (Y j) + e • m) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (edgeMid (Y i) (Y j))) := by
      have : Continuous fun e : ℝ => edgeMid (Y i) (Y j) + e • m := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have ev := c.eventually (mem_interior_iff_mem_nhds.mp inn)
    obtain ⟨e, he, e0⟩ := (ev.and self_mem_nhdsWithin).exists
    have := hull he
    simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, pd] at this
    have := mul_pos (Set.mem_Ioi.mp e0) m0
    linarith
  rw [A.boundary_tiles hy hh cap] at fr
  simp only [Set.mem_iUnion, exists_prop] at fr
  obtain ⟨t, ht, pt⟩ := fr
  have both : edgeMid (Y i) (Y j) ∈ geomCell Y (onPlane Y t m d) := by
    rw [cutFace Y t m d fun z _ => le z]; exact ⟨pt, pd⟩
  have sub : ∀ z ∈ onPlane Y t m d, z ∈ t ∧ (z = i ∨ z = j) := by
    intro z hz
    obtain ⟨zt, zd⟩ := mem_filter.mp hz
    refine ⟨zt, ?_⟩
    by_contra no
    push Not at no
    exact (lt z no.1 no.2).ne zd
  have dis : Y i ≠ Y j := fun e => ij (hy.1 e)
  have single : ∀ a b : Label, a ≠ b → Y a ≠ Y b → (∀ z ∈ onPlane Y t m d, z = b) → edgeMid (Y a) (Y b) ∉ geomCell Y (onPlane Y t m d) := by
    intro a b _ nab one mem
    have : geomCell Y (onPlane Y t m d) ⊆ {Y b} := by
      refine convexHull_min ?_ (convex_singleton _)
      rintro _ ⟨z, hz, rfl⟩
      rw [one z hz]; rfl
    have e := this mem
    rw [Set.mem_singleton_iff, edgeMid] at e
    apply nab
    have : (1/2 : ℝ) • Y a = (1/2 : ℝ) • Y b := by
      have h2 : Y b = (1/2 : ℝ) • Y b + (1/2 : ℝ) • Y b := by rw [← add_smul]; norm_num
      exact add_right_cancel (e.trans h2)
    exact smul_right_injective V (by norm_num : (1/2 : ℝ) ≠ 0) this
  have hi : i ∈ t := by
    by_contra no
    refine single i j ij dis (fun z hz => ?_) both
    obtain ⟨zt, rfl | e⟩ := sub z hz
    · exact absurd zt no
    · exact e
  have hj : j ∈ t := by
    by_contra no
    have both' : edgeMid (Y j) (Y i) ∈ geomCell Y (onPlane Y t m d) := by
      rw [edgeMid, add_comm]; exact both
    refine single j i ij.symm dis.symm (fun z hz => ?_) both'
    obtain ⟨zt, e | rfl⟩ := sub z hz
    · exact e
    · exact absurd zt no
  exact (A.edge i j).mpr ⟨ij, t, ht, hi, hj⟩

/-- Four vectors of the space have the Gram determinant zero. -/
theorem normal_part {x y n z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1) (hz : ‖z‖ = 1)
    (nx : ⟪n, x⟫ = 0) (ny : ⟪n, y⟫ = 0) :
    (1 - ⟪x, y⟫ ^ 2) * (1 - ⟪n, z⟫ ^ 2) = ⟪x, z⟫ ^ 2 + ⟪y, z⟫ ^ 2 - 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![x 0, x 1, x 2, 0; y 0, y 1, y 2, 0; n 0, n 1, n 2, 0; z 0, z 1, z 2, 0]
  have d0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 3 (by intro i; fin_cases i <;> rfl)
  have G : M * M.transpose = !![1, ⟪x, y⟫, 0, ⟪x, z⟫; ⟪x, y⟫, 1, 0, ⟪y, z⟫; 0, 0, 1, ⟪n, z⟫; ⟪x, z⟫, ⟪y, z⟫, ⟪n, z⟫, 1] := by
    have xx := real_inner_self_eq_norm_sq x
    have yy := real_inner_self_eq_norm_sq y
    have nn := real_inner_self_eq_norm_sq n
    have zz := real_inner_self_eq_norm_sq z
    rw [hx, point_dot] at xx
    rw [hy, point_dot] at yy
    rw [hn, point_dot] at nn
    rw [hz, point_dot] at zz
    rw [point_dot] at nx ny
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, point_dot] <;> linarith
  have := congrArg Matrix.det G
  rw [Matrix.det_mul, d0, zero_mul] at this
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at this
  linarith

/-- The normal component of a point in terms of `x = u + v - 1 - t`, with `q` the square of the chord. -/
theorem normal_sq {t u v w q x : ℝ} (h : (1 - t ^ 2) * (1 - w ^ 2) = u ^ 2 + v ^ 2 - 2 * t * u * v)
    (hq : q = 2 - 2 * t) (hx : x = u + v - 1 - t) (q0 : 0 < q) (q4 : q < 4) :
    w ^ 2 = q / 4 - x - x ^ 2 / (4 - q) - (u - v) ^ 2 / q := by
  have q4' : 4 - q ≠ 0 := by linarith
  have e : (4 - q) * q * (1 - w ^ 2) = 4 * (u ^ 2 + v ^ 2 - 2 * t * u * v) := by rw [← h, hq]; ring
  field_simp
  have t' : t = 1 - q / 2 := by linarith
  subst hx t'
  linear_combination -4 * e

theorem exposed_or {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) :
    ∃ n : V, ‖n‖ = 1 ∧ ⟪n, Y i⟫ = 0 ∧ ⟪n, Y j⟫ = 0 ∧
      ((∃ (m : V) (d : ℝ), ⟪m, Y i⟫ = d ∧ ⟪m, Y j⟫ = d ∧ ∀ z, z ≠ i → z ≠ j → ⟪m, Y z⟫ < d) ∨
      (∃ z, z ≠ i ∧ z ≠ j ∧ ⟪n, Y z⟫ = 0 ∧ 0 ≤ ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫) ∨
      ∃ z z', z ≠ z' ∧ z ≠ i ∧ z ≠ j ∧ z' ≠ i ∧ z' ≠ j ∧ 0 < ⟪n, Y z⟫ ∧ ⟪n, Y z'⟫ < 0 ∧
        0 ≤ (⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫) * |⟪n, Y z'⟫| + (⟪Y i, Y z'⟫ + ⟪Y j, Y z'⟫ - 1 - ⟪Y i, Y j⟫) * |⟪n, Y z⟫|) := by
  classical
  obtain ⟨v, v0, vi, vj⟩ := orthogonal_two (Y i) (Y j)
  have nv := norm_pos_iff.mpr v0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']
  · rw [real_inner_smul_left, vi, mul_zero]
  · rw [real_inner_smul_left, vj, mul_zero]
  have ni : ⟪‖v‖⁻¹ • v, Y i⟫ = 0 := by rw [real_inner_smul_left, vi, mul_zero]
  have nj : ⟪‖v‖⁻¹ • v, Y j⟫ = 0 := by rw [real_inner_smul_left, vj, mul_zero]
  generalize ‖v‖⁻¹ • v = n at ni nj ⊢
  set x : Label → ℝ := fun z => ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫ with hx
  set w : Label → ℝ := fun z => ⟪n, Y z⟫ with hw
  by_contra no
  simp only [not_or, not_exists] at no
  obtain ⟨no1, no2, no3⟩ := no
  let I : Finset Label := {i, j}ᶜ
  have mI : ∀ z, z ∈ I ↔ z ≠ i ∧ z ≠ j := fun z => by simp [I]
  obtain ⟨l, h1, h2⟩ : ∃ l : ℝ, (∀ a ∈ (I.filter fun z => w z < 0).image fun z => x z / |w z|, a < l) ∧
      ∀ b ∈ (I.filter fun z => 0 < w z).image fun z => -(x z / |w z|), l < b := by
    refine Finset.exists_between' _ _ ?_
    intro a ha b hb
    obtain ⟨z', hz', rfl⟩ := mem_image.mp ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    obtain ⟨iz', wz'⟩ := mem_filter.mp hz'
    obtain ⟨iz, wz⟩ := mem_filter.mp hz
    by_contra c
    have zz : z ≠ z' := by rintro rfl; exact lt_asymm wz wz'
    refine no3 z z' ⟨zz, ((mI z).mp iz).1, ((mI z).mp iz).2, ((mI z').mp iz').1, ((mI z').mp iz').2, wz, wz', ?_⟩
    have p := abs_pos.mpr wz.ne'
    have p' := abs_pos.mpr wz'.ne
    have c : 0 ≤ x z / |w z| + x z' / |w z'| := by linarith [not_lt.mp c]
    have e : x z * |w z'| + x z' * |w z| = (x z / |w z| + x z' / |w z'|) * (|w z| * |w z'|) := by field_simp
    change 0 ≤ x z * |w z'| + x z' * |w z|
    rw [e]
    positivity
  refine no1 (Y i + Y j + l • n) (1 + ⟪Y i, Y j⟫) ⟨?_, ?_, ?_⟩
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, ni, real_inner_self_eq_norm_sq, hy, real_inner_comm]; ring
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, nj, real_inner_self_eq_norm_sq, hy]; ring
  · intro z zi zj
    have iz := (mI z).mpr ⟨zi, zj⟩
    suffices x z + l * w z < 0 by
      rw [inner_add_left, inner_add_left, real_inner_smul_left]
      simp only [hx, hw] at this
      linarith
    rcases lt_trichotomy (w z) 0 with c | c | c
    · have := h1 _ (mem_image.mpr ⟨z, mem_filter.mpr ⟨iz, c⟩, rfl⟩)
      rw [div_lt_iff₀ (abs_pos.mpr c.ne), abs_of_neg c] at this
      linarith
    · rw [c, mul_zero, add_zero]
      by_contra k
      exact no2 z ⟨zi, zj, c, not_lt.mp k⟩
    · have := h2 _ (mem_image.mpr ⟨z, mem_filter.mpr ⟨iz, c⟩, rfl⟩)
      have := neg_lt_neg this
      rw [neg_neg, div_lt_iff₀ (abs_pos.mpr c.ne'), abs_of_pos c] at this
      linarith

end T21.Two
