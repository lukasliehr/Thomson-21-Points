import T21.TwoFourEnergy

/-! The energy inequality for a set of marks and one common shift `W` of the free points; the marks may have different
shifts, and `W` may contain shifts that belong to no mark (the planes over the edges of a 3-cycle). -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

theorem shift_energy {Y : Config} (hY : minimizes Y) (m : Finset Label) (N : ℕ) (p : ℕ → ℝ)
    (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹) (W : ∀ l, Feat l) (ρ : ℕ → ℝ)
    (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ W l = 0)) (G : Label → V)
    (hG : ∀ i ∈ m, ⟪G i, Y i⟫ = 0) (κ M : ℝ)
    (hf : ∀ z ∈ mᶜ, M ≤ (∑ i ∈ m, (‖Y i - Y z‖⁻¹ + κ * (⟪G i, Y z⟫ * ‖Y i - Y z‖⁻¹^3))) + ∑ l ∈ Icc 1 N, ⟪W l, feat l (Y z)⟫) :
    ((mᶜ).card : ℝ)^2 * p 0 - (mᶜ).card * (∑ l ∈ range (N+1), p l) + 2 * ((mᶜ).card * M) - ∑ l ∈ Icc 1 N, ρ l * ‖W l‖^2 +
      ∑ i ∈ m, ∑ j ∈ m, (‖Y i - Y j‖⁻¹ + 2 * κ * (⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3)) ≤ 2 * energy Y := by
  classical
  have E := free_energy hY.1.2 mᶜ N p W (fun l => ρ l * ‖W l‖^2)
    (fun l hl => by
      rcases (hρ l hl).2 with a | a
      · exact pays_of (hρ l hl).1 a _
      · beta_reduce
        rw [a]; simpa using pays_zero (n := l) (hρ l hl).1)
    (fun _ _ => 0) (fun a b hab => by simpa using hp a b hab)
  have S := energy_split Y m
  have st := stationary_of_minimizes hY
  have F : ∑ i ∈ m, ((∑ z ∈ mᶜ, ⟪G i, Y z⟫ * ‖Y i - Y z‖⁻¹^3) + ∑ j ∈ m, ⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have f := stationary_projection st i (G i)
    rw [hG i hi, ← sum_add_sum_compl m, add_comm] at f
    rw [← f]
    congr 1 <;> exact sum_congr rfl fun z _ => by ring
  have T : ∑ z ∈ mᶜ, M ≤ (∑ z ∈ mᶜ, ∑ i ∈ m, ‖Y i - Y z‖⁻¹) +
      κ * (∑ i ∈ m, ∑ z ∈ mᶜ, ⟪G i, Y z⟫ * ‖Y i - Y z‖⁻¹^3) + ∑ z ∈ mᶜ, ∑ l ∈ Icc 1 N, ⟪W l, feat l (Y z)⟫ := by
    rw [sum_comm (s := m) (t := mᶜ), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => (hf z hz).trans_eq ?_
    rw [sum_add_distrib, mul_sum]
  simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero] at T E
  rw [sum_add_distrib] at F
  have M : ∑ i ∈ m, ∑ j ∈ m, (‖Y i - Y j‖⁻¹ + 2 * κ * (⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3)) =
      (∑ i ∈ m, ∑ j ∈ m, ‖Y i - Y j‖⁻¹) + 2 * κ * ∑ i ∈ m, ∑ j ∈ m, ⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3 := by
    simp only [sum_add_distrib, mul_sum]
  have F' := congrArg (2 * κ * ·) F
  simp only [mul_zero] at F'
  rw [M]
  linarith

end T21.Two
#print axioms T21.Two.shift_energy
