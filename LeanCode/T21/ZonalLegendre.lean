import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
C01. An all-degrees alternative to extracting the coefficients of a trivariate polynomial.
The derivatives of the normalized Legendre polynomial are obtained by downward recurrence.
Along a curve representing a varying pole the derivatives of successive orders telescope.
-/
noncomputable section
namespace T21.Zonal
open Finset

def μ (n k : ℕ) : ℝ := (n - (k : ℝ)) * (n + (k : ℝ) + 1)
def coef (n k : ℕ) : ℝ := ∏ j ∈ range k, (μ n j)⁻¹
def top (n k : ℕ) : ℝ := ∏ j ∈ range k, μ n j / (2 * ((j : ℝ) + 1))

theorem μ_pos {n k : ℕ} (h : k < n) : 0 < μ n k :=
  mul_pos (sub_pos.mpr (Nat.cast_lt.mpr h)) (by positivity)

theorem coef_nonneg {n k : ℕ} (h : k ≤ n) : 0 ≤ coef n k :=
  (prod_pos fun _ hj => inv_pos.mpr (μ_pos ((mem_range.mp hj).trans_le h))).le

theorem coef_step {n k : ℕ} (h : k < n) : coef n (k+1) * μ n k = coef n k := by
  simp only [coef, prod_range_succ, mul_assoc, inv_mul_cancel₀ (μ_pos h).ne', mul_one]

/-- Order k derivative, normalized by the choice P_n(1) = 1. -/
def D (n k : ℕ) (x : ℝ) : ℝ :=
  if k < n then (2 * ((k : ℝ)+1) * x * D n (k+1) x - (1-x^2) * D n (k+2) x) / μ n k
  else if k = n then top n n else 0
termination_by n - k

def P (n : ℕ) := D n 0

theorem D_hi {n k : ℕ} (h : n < k) (x : ℝ) : D n k x = 0 := by
  rw [D, if_neg h.not_gt, if_neg h.ne']

theorem D_eq_top (n : ℕ) (x : ℝ) : D n n x = top n n := by
  rw [D, if_neg (lt_irrefl _), if_pos rfl]

theorem D_step {n k : ℕ} (h : k < n) (x : ℝ) :
    D n k x = (2 * ((k : ℝ)+1) * x * D n (k+1) x - (1-x^2) * D n (k+2) x) / μ n k := by
  rw [D, if_pos h]

theorem D_rec {n k : ℕ} (h : k ≤ n) (x : ℝ) :
    μ n k * D n k x = 2 * ((k : ℝ)+1) * x * D n (k+1) x - (1-x^2) * D n (k+2) x :=
  h.eq_or_lt.elim
    (fun e => by simp [e, μ, D_hi (Nat.lt_succ_self n), D_hi (Nat.lt_add_of_pos_right (show 0 < 2 by decide))])
    (fun hh => by rw [D_step hh, mul_div_cancel₀ _ (μ_pos hh).ne'])

theorem D_one {n k : ℕ} (h : k ≤ n) : D n k 1 = top n k :=
  Nat.decreasingInduction (motive := fun k _ => D n k 1 = top n k)
    (fun j hj ih => by
      rw [D_step hj, ih, one_pow, sub_self, zero_mul, sub_zero, mul_one, top,
        prod_range_succ, ← mul_assoc, mul_comm (2 * ((j : ℝ)+1)), mul_assoc, mul_div_cancel₀ _
        (by positivity : (2 * ((j : ℝ)+1)) ≠ 0), mul_div_cancel_right₀ _ (μ_pos hj).ne', top]) (D_eq_top n 1) h

theorem P_one (n : ℕ) : P n 1 = 1 := (D_one (Nat.zero_le n)).trans (prod_range_zero _)

private theorem D_deriv_alg {n k : ℕ} (h : k < n) (x : ℝ) :
    ((2 * ((k:ℝ) + 1) * 1 * D n (k+1) x + 2 * ((k:ℝ) + 1) * x * D n (k+2) x)
    - ((0 - 2 * x^(2-1) * 1) * D n (k+2) x + (1-x^2) * D n (k+3) x)) / μ n k =
    D n (k+1) x :=
  (div_eq_iff (μ_pos h).ne').mpr
    (let hr := D_rec (show k+1 ≤ n from h) x
     show _ = _ from by
       linear_combination (norm := (simp only [μ, Nat.cast_add, Nat.cast_one]; ring)) -hr)

theorem D_deriv {n k : ℕ} (h : k ≤ n) (x : ℝ) :
    HasDerivAt (D n k) (D n (k+1) x) x :=
  (Nat.decreasingInduction (motive := fun j _ =>
    HasDerivAt (D n j) (D n (j+1) x) x ∧ HasDerivAt (D n (j+1)) (D n (j+2) x) x)
    (fun j hj ih =>
      ⟨(funext (D_step hj)).symm ▸
        (D_deriv_alg hj x) ▸
        (((((hasDerivAt_id' x).const_mul (2 * ((j:ℝ)+1))).fun_mul ih.1).sub
          (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).fun_mul
            ih.2)).div_const (μ n j)),
        ih.1⟩)
    ⟨by simpa only [funext (D_eq_top n), D_hi (Nat.lt_succ_self n)] using
        hasDerivAt_const x (top n n),
      by simpa only [funext (D_hi (Nat.lt_succ_self n)),
        D_hi (Nat.lt_add_of_pos_right (show 0 < 2 by decide))] using hasDerivAt_const x (0:ℝ)⟩
    h).1

end T21.Zonal
