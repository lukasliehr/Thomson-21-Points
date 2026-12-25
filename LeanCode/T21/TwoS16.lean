import T21.TwoStep
import T21.TwoS19
import T21.TwoNA0
import T21.TwoNA1
import T21.TwoNA2
import T21.TwoNA3

/-! S16: three points in a supporting plane do not have three distances of at least 1.02. -/
noncomputable section
namespace T21.Two
open Finset
open scoped RealInnerProductSpace

/-- Three points of the sphere in a plane at the height `d`. -/
theorem sides_le {n p q r : V} {d : ℝ} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (np : ⟪n, p⟫ = d) (nq : ⟪n, q⟫ = d) (nr : ⟪n, r⟫ = d) :
    ‖p - q‖^2 + ‖q - r‖^2 + ‖r - p‖^2 ≤ 9 - 9 * d^2 := by
  have h := sq_nonneg ‖p + q + r - (3 * d) • n‖
  rw [norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_smul_right, inner_add_left, inner_add_left,
    norm_smul, hn, hp, hq, hr, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm n p, real_inner_comm n q, real_inner_comm n r,
    np, nq, nr] at h
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hp, hq, hr, real_inner_comm p r]
  linarith

theorem sA1 : stepOK nodeA1 nodeA0 (63/100) (102/100) (2007/125000) (185150118738054 / 2^60) (7130) 1024 1668 (16159) 1024 1668 = true := by
  decide +kernel

theorem sA2 : stepOK nodeA2 nodeA1 (63/100) (102/100) (8549/500000) (213593166362571 / 2^60) (7503) 1024 1702 (7130) 1024 1668 = true := by
  decide +kernel

theorem sA3 : stepOK nodeA3 nodeA2 (63/100) (102/100) (13989/1000000) (143511159105935 / 2^60) (14212) 1024 1740 (7503) 1024 1702 = true := by
  decide +kernel

theorem s16 (h7 : S07) : S16 := by
  intro Y hY n d hn top i j k ij jk ki ni nj nk
  by_contra no
  push Not at no
  obtain ⟨c1, c2, c3⟩ := no
  obtain ⟨hU, sp⟩ := h7 Y hY
  have hy := hY.1.2
  have sep : ∀ i j, i ≠ j → ((63/100 : ℚ) : ℝ) ≤ ‖Y i - Y j‖ := fun i j h => by
    have := (sp i j h).le; rw [chord] at this; push_cast; norm_num at this ⊢; exact this
  obtain ⟨l, hl⟩ := s19 h7 Y hY n hn
  have d0 : 0.78 < d := hl.trans_le (top l)
  have d1 : d ≤ 0.8083 := by
    have h := sides_le hn (hy i) (hy j) (hy k) ni nj nk
    rw [chord] at c1 c2 c3
    have := pow_le_pow_left₀ (by norm_num) c1 2
    have := pow_le_pow_left₀ (by norm_num) c2 2
    have := pow_le_pow_left₀ (by norm_num) c3 2
    nlinarith
  set a : Fin 3 → Label := ![i, j, k] with ha
  have inj : Function.Injective a := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have ht : ∀ x, ⟪n, Y (a x)⟫ = d := fun x => by fin_cases x <;> simp [ha, ni, nj, nk]
  have side : ∀ x, ((102/100 : ℚ) : ℝ) ≤ ‖Y (a x) - Y (a (x+1))‖ := fun x => by
    rw [chord] at c1 c2 c3
    push_cast
    fin_cases x <;> [skip; skip; skip] <;> simp [ha] <;> linarith
  have S := @step Y hY hU.le (63/100) sep n hn a inj d top ht (102/100)
  rcases le_total d (nodeA1.h / nodeA1.N) with u1 | l1
  · refine S side (.of nodeA1_ok) (.of2 nodeA0_fst nodeA0_snd) nodeA1_side nodeA0_side sA1 ?_ u1
    rw [show nodeA0.h = 2555 from rfl, show nodeA0.N = 3277 from rfl]; norm_num at d0 ⊢; linarith
  rcases le_total d (nodeA2.h / nodeA2.N) with u2 | l2
  · exact S side (.of2 nodeA2_fst nodeA2_snd) (.of nodeA1_ok) nodeA2_side nodeA1_side sA2 l1 u2
  refine S side (.of2 nodeA3_fst nodeA3_snd) (.of2 nodeA2_fst nodeA2_snd) nodeA3_side nodeA2_side sA3 l2 (d1.trans ?_)
  rw [show nodeA3.h = 1653 from rfl, show nodeA3.N = 2045 from rfl]; norm_num

end T21.Two
