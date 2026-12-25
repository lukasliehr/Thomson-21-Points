import T21.OneKer
import T21.FaceOuter
import T21.FaceEdge
import T21.FaceLeg

/-! # Legendre polynomials of degree at most 7 as in the kernel tests

The coefficient lists of `T21/OneKer.lean`, and what a passed test of a cell says. -/
noncomputable section
namespace T21.One
open Finset Real T21.Face T21.Face.K T21.One.K

/-! ### Kernel functions -/
theorem allR_sound {f : ℕ → Bool} : ∀ {k a : ℕ}, allR f k a = true → ∀ i, a ≤ i → i < a + 2 ^ k → f i = true := by
  intro k
  induction k with
  | zero => intro a h i h1 h2; rw [show i = a by omega]; exact h
  | succ k ih =>
    intro a h i h1 h2
    have h : allR f k a = true ∧ allR f k (a + 2 ^ k) = true := by
      simpa [allR, Bool.and_eq_true] using h
    rcases lt_or_ge i (a + 2 ^ k) with c | c
    · exact ih h.1 i h1 c
    · exact ih h.2 i c (by rw [pow_succ] at h2; omega)
theorem ones_of {n x : ℕ} (h : 18446744073709551615 * x + 1 = 18446744073709551616 ^ n) : x = pack n fun _ => 1 := by
  have e : ∀ n, 18446744073709551615 * pack n (fun _ => 1) + 1 = 18446744073709551616 ^ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ← ih]; simp only [pack]; ring
  have := e n
  omega

/-! ### Legendre polynomials of degree at most 7 -/
theorem P_poly {l : ℕ} (hl : l < 8) (y : ℕ) :
    (sc l : ℝ) * Zonal.P l (y / 2 ^ 20 - 1) = (hor y (cp l) : ℕ) - (hor y (cn l) : ℕ) := by
  interval_cases l <;>
  · rw [Zonal.P, taylor_one (Nat.zero_le _)]
    simp only [cp, cn, sc, hor, Nat.add_eq, Nat.mul_eq]
    simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
    try ring
theorem D_poly {l : ℕ} (hl : l < 8) (y : ℕ) :
    (sc l : ℝ) * Zonal.D l 2 (y / 2 ^ 20 - 1) = 2 ^ 40 * ((hor y (dp l) : ℕ) - (hor y (dn l) : ℕ)) := by
  rcases lt_or_ge l 2 with h | h
  · rw [Zonal.D_hi h]; interval_cases l <;> simp [dp, dn, hor]
  · interval_cases l <;>
    · rw [taylor_one (by norm_num)]
      simp only [dp, dn, sc, hor, Nat.add_eq, Nat.mul_eq]
      simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
      try ring
theorem D3_le {l : ℕ} (hl : l < 8) {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ 1) : |Zonal.D l 3 t| ≤ k3 l := by
  rcases lt_or_ge l 3 with h | h
  · rw [Zonal.D_hi h]; simp
  · have a2 : t ^ 2 ≤ 1 := by nlinarith
    have b2 : 0 ≤ t ^ 2 := sq_nonneg t
    have a4 : t ^ 4 ≤ 1 := by nlinarith
    have b4 : 0 ≤ t ^ 4 := by positivity
    have a3 : t ^ 3 ≤ 1 := by nlinarith
    have b3 : -1 ≤ t ^ 3 := by nlinarith
    rw [abs_le]
    interval_cases l <;>
    · rw [taylor_one (by norm_num)]
      simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial, k3]
      constructor <;> nlinarith

end T21.One
