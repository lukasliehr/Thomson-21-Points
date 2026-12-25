import T21.TwoMarkShift
import T21.Stationary
import T21.Interface

/-! The energy inequality for a set of marks whose velocities are arbitrary tangent vectors, and its form for four marks. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

theorem marks_energy {Y : Config} (hY : minimizes Y) (m : Finset Label) (N : ℕ) (p : ℕ → ℝ)
    (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹) (Q : Label → ∀ l, Feat l) (ρ : ℕ → ℝ)
    (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ i, Q i l = 0)) (G : Label → V)
    (hG : ∀ i ∈ m, ⟪G i, Y i⟫ = 0) (κ μ : ℝ)
    (hf : ∀ z ∈ mᶜ, ∀ i ∈ m, μ ≤ ‖Y i - Y z‖⁻¹ + κ * (⟪G i, Y z⟫ * ‖Y i - Y z‖⁻¹^3) + ∑ l ∈ Icc 1 N, ⟪Q i l, feat l (Y z)⟫) :
    ((mᶜ).card : ℝ)^2 * p 0 - (mᶜ).card * (∑ l ∈ range (N+1), p l) + 2 * ((mᶜ).card * (m.card * μ)) -
      ∑ l ∈ Icc 1 N, ρ l * ‖∑ i ∈ m, Q i l‖^2 +
      ∑ i ∈ m, ∑ j ∈ m, (‖Y i - Y j‖⁻¹ + 2 * κ * (⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3)) ≤ 2 * energy Y := by
  classical
  have E := free_energy hY.1.2 mᶜ N p (fun l => ∑ i ∈ m, Q i l) (fun l => ρ l * ‖∑ i ∈ m, Q i l‖^2)
    (fun l hl => by
      rcases (hρ l hl).2 with a | a
      · exact pays_of (hρ l hl).1 a _
      · beta_reduce
        rw [sum_congr rfl fun i _ => a i]; simpa using pays_zero (n := l) (hρ l hl).1)
    (fun _ _ => 0) (fun a b hab => by simpa using hp a b hab)
  have S := energy_split Y m
  have st := stationary_of_minimizes hY
  have F : ∑ i ∈ m, ((∑ z ∈ mᶜ, ⟪G i, Y z⟫ * ‖Y i - Y z‖⁻¹^3) + ∑ j ∈ m, ⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have f := stationary_projection st i (G i)
    rw [hG i hi, ← sum_add_sum_compl m, add_comm] at f
    rw [← f]
    congr 1 <;> exact sum_congr rfl fun z _ => by ring
  have T : ∑ z ∈ mᶜ, ∑ i ∈ m, μ ≤ (∑ z ∈ mᶜ, ∑ i ∈ m, ‖Y i - Y z‖⁻¹) +
      κ * (∑ i ∈ m, ∑ z ∈ mᶜ, ⟪G i, Y z⟫ * ‖Y i - Y z‖⁻¹^3) +
      ∑ z ∈ mᶜ, ∑ l ∈ Icc 1 N, ⟪∑ i ∈ m, Q i l, feat l (Y z)⟫ := by
    rw [sum_comm (s := m) (t := mᶜ), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => (sum_le_sum fun i hi => hf z hz i hi).trans_eq ?_
    simp only [sum_inner]
    rw [sum_comm (s := Icc 1 N), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero] at T E
  rw [sum_add_distrib] at F
  have M : ∑ i ∈ m, ∑ j ∈ m, (‖Y i - Y j‖⁻¹ + 2 * κ * (⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3)) =
      (∑ i ∈ m, ∑ j ∈ m, ‖Y i - Y j‖⁻¹) + 2 * κ * ∑ i ∈ m, ∑ j ∈ m, ⟪G i, Y j⟫ * ‖Y i - Y j‖⁻¹^3 := by
    simp only [sum_add_distrib, mul_sum]
  have F' := congrArg (2 * κ * ·) F
  simp only [mul_zero] at F'
  rw [M]
  linarith

theorem sum_four {a b c d : Label} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (f : Label → ℝ) : ∑ i ∈ ({a, b, c, d} : Finset Label), f i = f a + (f b + (f c + f d)) := by
  rw [sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]), sum_insert (by simp [cd]), sum_singleton]

/-- The energy inequality for four marks. The costs of the marks are `K i i`, the pairs contribute `w`. -/
theorem four_energy {Y : Config} (hY : minimizes Y) {a b c d : Label} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) (N : ℕ) (p : ℕ → ℝ)
    (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹) (Q : Label → ∀ l, Feat l) (ρ : ℕ → ℝ)
    (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ i, Q i l = 0)) (G : Label → V)
    (hG : ∀ i ∈ ({a, b, c, d} : Finset Label), ⟪G i, Y i⟫ = 0) (κ μ C : ℝ)
    (hf : ∀ z, ∀ i ∈ ({a, b, c, d} : Finset Label), i ≠ z →
      μ ≤ ‖Y i - Y z‖⁻¹ + κ * (⟪G i, Y z⟫ * ‖Y i - Y z‖⁻¹^3) + ∑ l ∈ Icc 1 N, ⟪Q i l, feat l (Y z)⟫)
    (hC : ∀ i ∈ ({a, b, c, d} : Finset Label), ∑ l ∈ Icc 1 N, ρ l * ⟪Q i l, Q i l⟫ ≤ C)
    (w : Label → Label → ℝ)
    (hw : ∀ i j, w i j = ‖Y i - Y j‖⁻¹ + κ * ((⟪G i, Y j⟫ + ⟪G j, Y i⟫) * ‖Y i - Y j‖⁻¹^3) - ∑ l ∈ Icc 1 N, ρ l * ⟪Q i l, Q j l⟫) :
    17 / 2 * (17 * p 0 - ∑ l ∈ range (N+1), p l) + 68 * μ - 2 * C + (w a b + w a c + w b c + w a d + w b d + w c d) ≤ energy Y := by
  classical
  have cm : ({a, b, c, d} : Finset Label).card = 4 := by
    rw [card_insert_of_notMem (by simp [ab, ac, ad]), card_insert_of_notMem (by simp [bc, bd]), card_pair cd]
  have cc : (({a, b, c, d} : Finset Label)ᶜ).card = 17 := by rw [card_compl, cm]; rfl
  have E := marks_energy hY {a, b, c, d} N p hp Q ρ hρ G hG κ μ (fun z hz i hi => hf z i hi (by
    rintro rfl; exact (mem_compl.mp hz) hi))
  rw [cm, cc] at E
  have K : ∑ l ∈ Icc 1 N, ρ l * ‖∑ i ∈ ({a, b, c, d} : Finset Label), Q i l‖^2 =
      ∑ i ∈ ({a, b, c, d} : Finset Label), ∑ j ∈ ({a, b, c, d} : Finset Label), ∑ l ∈ Icc 1 N, ρ l * ⟪Q i l, Q j l⟫ := by
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← real_inner_self_eq_norm_sq, sum_inner, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, mul_sum]
  have sy : ∀ i j, ∑ l ∈ Icc 1 N, ρ l * ⟪Q i l, Q j l⟫ = ∑ l ∈ Icc 1 N, ρ l * ⟪Q j l, Q i l⟫ :=
    fun i j => sum_congr rfl fun l _ => by rw [real_inner_comm]
  have ca := hC a (by simp)
  have cb := hC b (by simp)
  have c' := hC c (by simp)
  have cd' := hC d (by simp)
  have gs : ∀ i, ⟪G i, Y i⟫ * ‖Y i - Y i‖⁻¹^3 = 0 := fun i => by simp
  rw [K] at E
  simp only [sum_four ab ac ad bc bd cd, gs, sub_self, norm_zero, inv_zero] at E
  simp only [hw]
  rw [sy b a, sy c a, sy d a, sy c b, sy d b, sy d c, norm_sub_rev (Y b) (Y a), norm_sub_rev (Y c) (Y a),
    norm_sub_rev (Y d) (Y a), norm_sub_rev (Y c) (Y b), norm_sub_rev (Y d) (Y b), norm_sub_rev (Y d) (Y c)] at E
  push_cast at E
  linarith

end T21.Two
