import T21.TwoMarkShift
import T21.Stationary
import T21.Interface

/-! The energy inequality for two marks `i`, `j` with different constants and an additional shift `W` that is nonnegative at every point. -/
noncomputable section
namespace T21.Long
open Finset Zonal Two
open scoped RealInnerProductSpace

theorem two_energy {Y : Config} (hY : minimizes Y) {i j : Label} (ij : i ≠ j) (p : ℕ → ℝ)
    (hp : ∀ a b, a ≠ b → hs 15 p ⟪Y a, Y b⟫ ≤ ‖Y a - Y b‖⁻¹) (A B W : ∀ l, Feat l) (ρ : ℕ → ℝ)
    (hρ : ∀ l ∈ Icc 1 15, 0 ≤ p l ∧ 1 ≤ p l * ρ l) (g h : V) (hg : ⟪g, Y i⟫ = 0) (hh : ⟪h, Y j⟫ = 0) (μ ν w : ℝ)
    (fi : ∀ z, z ≠ i → μ ≤ ‖Y i - Y z‖⁻¹ + ⟪g, Y z⟫ * ‖Y i - Y z‖⁻¹^3 + ∑ l ∈ Icc 1 15, ⟪A l, feat l (Y z)⟫)
    (fj : ∀ z, z ≠ j → ν ≤ ‖Y j - Y z‖⁻¹ + ⟪h, Y z⟫ * ‖Y j - Y z‖⁻¹^3 + ∑ l ∈ Icc 1 15, ⟪B l, feat l (Y z)⟫)
    (fw : ∀ z, 0 ≤ w + ∑ l ∈ Icc 1 15, ⟪W l, feat l (Y z)⟫) :
    361 * p 0 - 19 * (∑ l ∈ range 16, p l) + 38 * (μ + ν - w) - ∑ l ∈ Icc 1 15, ρ l * ‖A l + B l + W l‖^2 +
      2 * (‖Y i - Y j‖⁻¹ + (⟪g, Y j⟫ + ⟪h, Y i⟫) * ‖Y i - Y j‖⁻¹^3) ≤ 2 * energy Y := by
  classical
  have cc : ((({i, j} : Finset Label)ᶜ).card : ℝ) = 19 := by rw [card_compl, card_pair ij]; norm_num [Label]
  have E := free_energy hY.1.2 ({i, j} : Finset Label)ᶜ 15 p (fun l => A l + B l + W l) (fun l => ρ l * ‖A l + B l + W l‖^2)
    (fun l hl => pays_of (hρ l hl).1 (hρ l hl).2 _) (fun _ _ => 0) (fun a b hab => by simpa using hp a b hab)
  have S := energy_split Y {i, j}
  have st := stationary_of_minimizes hY
  have Fi := stationary_projection st i g
  have Fj := stationary_projection st j h
  rw [hg, ← sum_add_sum_compl {i, j}, sum_pair ij] at Fi
  rw [hh, ← sum_add_sum_compl {i, j}, sum_pair ij] at Fj
  simp only [mul_zero, sub_zero, sub_self, norm_zero, inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at Fi Fj
  have T : ∑ z ∈ ({i, j} : Finset Label)ᶜ, (μ + ν - w) ≤ (∑ z ∈ ({i, j} : Finset Label)ᶜ, ∑ a ∈ ({i, j} : Finset Label), ‖Y a - Y z‖⁻¹) +
      (∑ z ∈ ({i, j} : Finset Label)ᶜ, ‖Y i - Y z‖⁻¹^3 * ⟪g, Y z⟫) + (∑ z ∈ ({i, j} : Finset Label)ᶜ, ‖Y j - Y z‖⁻¹^3 * ⟪h, Y z⟫) +
      ∑ z ∈ ({i, j} : Finset Label)ᶜ, ∑ l ∈ Icc 1 15, ⟪A l + B l + W l, feat l (Y z)⟫ := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hz : z ≠ i ∧ z ≠ j := by simpa using hz
    have a := fi z hz.1
    have b := fj z hz.2
    have c := fw z
    simp only [inner_add_left, sum_add_distrib, sum_pair ij]
    linarith
  simp only [sum_const, nsmul_eq_mul, cc, mul_zero, add_zero] at T E
  simp only [sum_pair ij, sub_self, norm_zero, inv_zero, zero_add, add_zero] at S T
  rw [norm_sub_rev (Y j) (Y i)] at S Fj
  rw [show (19 : ℝ)^2 = 361 by norm_num] at E
  simp only [Nat.reduceAdd] at E
  linarith

/-- As `mshift_inner`, for different coefficients; the second mark has the orders 0 and 1. -/
theorem mshift_inner' (b b' : ℕ → ℕ → ℝ) {X e X' e' : V} (h : Ortho X e) (h' : Ortho X' e') (γ γ' : ℝ) (l : ℕ) (z : b' l 2 = 0) :
    ⟪mshift b X e γ l, mshift b' X' e' γ' l⟫ = b' l 0 * mF (b l) l (γ^2) ⟪X, X'⟫ (γ * ⟪e, X'⟫) +
      b' l 1 * (mFt (b l) l (γ^2) ⟪X, X'⟫ (γ * ⟪e, X'⟫) * (γ' * ⟪X, e'⟫) + mFu (b l) l ⟪X, X'⟫ (γ * ⟪e, X'⟫) * (γ * γ' * ⟪e, e'⟫)) := by
  have t := fun j hj => mshift_tay b h h' γ l j hj
  rw [mshift.eq_def b' X' e' γ' l, z]
  simp only [shift, sum_range_succ, sum_range_zero, zero_add, inner_add_right, real_inner_smul_right, mat,
    t 0 (by norm_num), t 1 (by norm_num), t 2 (by norm_num), Int.cast_zero, zero_mul, add_zero]
  simp only [mchain]
  push_cast
  ring

end T21.Long
