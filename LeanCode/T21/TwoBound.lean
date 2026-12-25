import T21.TwoShift

/-! Lower bounds for the energy of the points of a set `s` with arbitrary shift vectors, and the
bound with two marked points. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

/-- The series `∑_{l ≤ N} p_l P_l`. -/
def hs (N : ℕ) (p : ℕ → ℝ) (t : ℝ) : ℝ := ∑ l ∈ range (N+1), p l * P l t

/-- `c` bounds the cost `‖W‖² / p` of the shift `W`. -/
def Pays {n : ℕ} (p : ℝ) (W : Feat n) (c : ℝ) : Prop := ∀ x : Feat n, 2 * ⟪W, x⟫ - c ≤ p * ‖x‖^2

theorem pays_of {n : ℕ} {p ρ : ℝ} (hp : 0 ≤ p) (h : 1 ≤ p * ρ) (W : Feat n) :
    Pays p W (ρ * ‖W‖^2) := by
  intro x
  have p0 : 0 < p := hp.lt_of_ne fun e => by rw [← e] at h; norm_num at h
  have a : 0 ≤ ‖p • x - W‖^2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_comm] at a
  have b : 0 ≤ (p * ρ - 1) * ‖W‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have c : 0 ≤ p * (p * ‖x‖^2 - (2 * ⟪W, x⟫ - ρ * ‖W‖^2)) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right c p0]

theorem pays_zero {n : ℕ} {p : ℝ} (hp : 0 ≤ p) : Pays p (0 : Feat n) 0 := by
  intro x; simp; positivity

theorem range_split (N : ℕ) : range (N + 1) = insert 0 (Icc 1 N) := by
  ext x; simp only [mem_range, mem_insert, mem_Icc]; omega

theorem hs_split (N : ℕ) (p : ℕ → ℝ) (t : ℝ) : hs N p t = p 0 + ∑ l ∈ Icc 1 N, p l * P l t := by
  rw [hs, range_split, sum_insert (by simp), P_zero, mul_one]

/-- Completion of the squares for all points of `s`. -/
theorem free_series {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (s : Finset Label) (N : ℕ) (p : ℕ → ℝ)
    (W : ∀ l, Feat l) (c : ℕ → ℝ) (h : ∀ l ∈ Icc 1 N, Pays (p l) (W l) (c l)) :
    (s.card : ℝ)^2 * p 0 + 2 * (∑ i ∈ s, ∑ l ∈ Icc 1 N, ⟪W l, feat l (Y i)⟫) - ∑ l ∈ Icc 1 N, c l ≤
      ∑ i ∈ s, ∑ j ∈ s, hs N p ⟪Y i, Y j⟫ := by
  have e : ∑ i ∈ s, ∑ j ∈ s, hs N p ⟪Y i, Y j⟫ = (s.card : ℝ)^2 * p 0 +
      ∑ l ∈ Icc 1 N, p l * ‖∑ i ∈ s, feat l (Y i)‖^2 := by
    simp only [hs_split, sum_add_distrib, sum_const, nsmul_eq_mul]
    congr 1
    · ring
    · rw [show (∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ Icc 1 N, p l * P l ⟪Y i, Y j⟫) =
          ∑ i ∈ s, ∑ l ∈ Icc 1 N, ∑ j ∈ s, p l * P l ⟪Y i, Y j⟫ from
          sum_congr rfl fun i _ => sum_comm, sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← real_inner_self_eq_norm_sq, sum_inner, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_sum, mul_sum]
      exact sum_congr rfl fun j _ => by rw [inner_feat l (hy i) (hy j)]
  have g : 2 * (∑ i ∈ s, ∑ l ∈ Icc 1 N, ⟪W l, feat l (Y i)⟫) - ∑ l ∈ Icc 1 N, c l =
      ∑ l ∈ Icc 1 N, (2 * ⟪W l, ∑ i ∈ s, feat l (Y i)⟫ - c l) := by
    rw [sum_comm, sum_sub_distrib, mul_sum]
    simp only [inner_sum]
  rw [e, add_sub_assoc, g]
  exact add_le_add le_rfl (sum_le_sum fun l hl => h l hl _)

theorem hs_one (N : ℕ) (p : ℕ → ℝ) : hs N p 1 = ∑ l ∈ range (N+1), p l := by simp [hs, P_one]

/-- Twice the energy of the points of `s`; the diagonal terms vanish. `g` is an additional gain. -/
theorem free_energy {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (s : Finset Label) (N : ℕ) (p : ℕ → ℝ)
    (W : ∀ l, Feat l) (c : ℕ → ℝ) (h : ∀ l ∈ Icc 1 N, Pays (p l) (W l) (c l))
    (g : Label → Label → ℝ) (hg : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ + g i j ≤ ‖Y i - Y j‖⁻¹) :
    (s.card : ℝ)^2 * p 0 - s.card * (∑ l ∈ range (N+1), p l) +
      2 * (∑ i ∈ s, ∑ l ∈ Icc 1 N, ⟪W l, feat l (Y i)⟫) - ∑ l ∈ Icc 1 N, c l +
      ∑ i ∈ s, ∑ j ∈ s.erase i, g i j ≤ ∑ i ∈ s, ∑ j ∈ s, ‖Y i - Y j‖⁻¹ := by
  have a := free_series hy s N p W c h
  have b : ∀ i ∈ s, (∑ j ∈ s, hs N p ⟪Y i, Y j⟫) + ∑ j ∈ s.erase i, g i j ≤
      (∑ j ∈ s, ‖Y i - Y j‖⁻¹) + ∑ l ∈ range (N+1), p l := by
    intro i hi
    rw [← add_sum_erase s _ hi, ← add_sum_erase s (fun j => ‖Y i - Y j‖⁻¹) hi,
      real_inner_self_eq_norm_sq, hy i, one_pow, hs_one, sub_self, norm_zero, inv_zero]
    have q := sum_le_sum fun j (hj : j ∈ s.erase i) => hg i j (ne_of_mem_erase hj).symm
    rw [sum_add_distrib] at q
    linarith
  have d := sum_le_sum b
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at d
  linarith

theorem energy_double (Y : Config) : 2 * energy Y = ∑ i, ∑ j, ‖Y i - Y j‖⁻¹ := by
  rw [sum_eq_diag_pairs _ (fun i j => by rw [norm_sub_rev]), energy_eq_pairs]
  simp

/-- Twice the energy, split into the pairs in `s`, the pairs in `m` and the mixed pairs. -/
theorem energy_split (Y : Config) (m : Finset Label) :
    2 * energy Y = (∑ i ∈ mᶜ, ∑ j ∈ mᶜ, ‖Y i - Y j‖⁻¹) + 2 * (∑ j ∈ mᶜ, ∑ i ∈ m, ‖Y i - Y j‖⁻¹) +
      ∑ i ∈ m, ∑ j ∈ m, ‖Y i - Y j‖⁻¹ := by
  rw [energy_double, ← sum_add_sum_compl m]
  simp only [← sum_add_sum_compl m (fun j => ‖Y _ - Y j‖⁻¹), sum_add_distrib]
  have e : ∑ i ∈ mᶜ, ∑ j ∈ m, ‖Y i - Y j‖⁻¹ = ∑ j ∈ mᶜ, ∑ i ∈ m, ‖Y i - Y j‖⁻¹ :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [norm_sub_rev]
  have f : ∑ i ∈ m, ∑ j ∈ mᶜ, ‖Y i - Y j‖⁻¹ = ∑ j ∈ mᶜ, ∑ i ∈ m, ‖Y i - Y j‖⁻¹ := sum_comm
  rw [e, f]; ring

end T21.Two
