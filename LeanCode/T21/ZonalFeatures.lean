import T21.ZonalAddition
import T21.Minimizer
import Mathlib.Analysis.Matrix.Order

/-!
A02. Zonal kernels, including degenerate triples.  The pole is the north pole.
A rotation to any other pole preserves all entries of the kernel.
-/
noncomputable section
namespace T21.Zonal
open Finset Matrix
open scoped ComplexConjugate RealInnerProductSpace

theorem pow_step (z : ℂ) (k : ℕ) :
    z^(k+2) = ((2*z.re:ℝ):ℂ) * z^(k+1) - (z.normSq : ℂ)* z^k := by
  rw [← Complex.add_conj, Complex.normSq_eq_conj_mul_self, pow_add, pow_succ]
  ring

theorem Q_eq_re (z : ℂ) {u v w : ℝ}
    (hr : z.re = w-u*v) (hn : z.normSq = (1-u^2)*(1-v^2)) :
    ∀ k : ℕ, Q k u v w = (z^k).re
  | 0 => by simp [Q]
  | 1 => by simp [Q, hr]
  | k+2 => by
      rw [Q_step, Q_eq_re z hr hn (k+1), Q_eq_re z hr hn k, pow_step,
        Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hr, hn]

theorem gram_det (z : ℂ) {u v w : ℝ}
    (hr : z.re = w-u*v) (hn : z.normSq = (1-u^2)*(1-v^2)) :
    1 + 2*u*v*w - u^2 - v^2 - w^2 = z.im^2 :=
  let h : (w-u*v)*(w-u*v)+z.im*z.im = (1-u^2)*(1-v^2) :=
    (by simpa only [Complex.normSq_apply, hr] using hn)
  by linear_combination -h

def az (x : V) : ℂ := ⟨x 0, x 1⟩

theorem point_dot (x y : V) : ⟪x,y⟫ = y 0*x 0 + (y 1*x 1 + y 2*x 2) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem az_hr (x y : V) :
    (conj (az x) * az y).re = ⟪x,y⟫ - x 2*y 2 := by
  simp only [point_dot, Complex.mul_re, Complex.conj_re, Complex.conj_im, az]
  ring

theorem az_norm {x : V} (hx : ‖x‖ = 1) : (az x).normSq = 1-(x 2)^2 :=
  let h := (point_dot x x).symm.trans ((real_inner_self_eq_norm_sq x).trans (congrArg (·^2) hx))
  by linear_combination (norm := (simp only [az, Complex.normSq_mk]; ring)) h

theorem az_hn {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (conj (az x) * az y).normSq = (1-x 2^2)*(1-y 2^2) := by
  rw [Complex.normSq_mul, Complex.normSq_conj, az_norm hx, az_norm hy]

theorem mem_unit {x : V} (hx : ‖x‖ = 1) : x 2 ∈ Set.Icc (-1 : ℝ) 1 :=
  let hh := (Complex.normSq_nonneg (az x)).trans_eq (az_norm hx)
  ⟨by nlinarith [sq_nonneg (x 2 + 1)], by nlinarith [sq_nonneg (x 2 - 1)]⟩

theorem Q_point (k : ℕ) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Q k (x 2) (y 2) ⟪x,y⟫ =
      (az x ^ k).re * (az y ^ k).re + (az x ^ k).im * (az y ^ k).im := by
  rw [Q_eq_re _ (az_hr x y) (az_hn hx hy), mul_pow, ← map_pow,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

theorem Q_diag (k : ℕ) (u : ℝ) : Q k u u 1 = (1-u^2)^k :=
  (Q_eq_re ((1-u^2:ℝ) : ℂ) (by simp [sq]) (Complex.normSq_ofReal _) k).trans
    (by rw [← Complex.ofReal_pow, Complex.ofReal_re])

theorem det_nonneg {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ 1 + 2*x 2*y 2*⟪x,y⟫ - x 2^2 - y 2^2 - ⟪x,y⟫^2 :=
  (gram_det _ (az_hr x y) (az_hn hx hy)).symm ▸ sq_nonneg _

theorem psd_form {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} (ha : A.PosSemidef) (f : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, A i j * f i * f j := by
  simpa only [dotProduct, mulVec, star_trivial, Pi.star_apply, mul_sum,
    mul_left_comm, mul_assoc, mul_comm] using ha.dotProduct_mulVec_nonneg f

section
variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
  {X : ι → V} (hx : ∀ i, ‖X i‖ = 1)
include ha hx

/-- An arbitrary real feature may multiply each real and imaginary coordinate. -/
theorem Q_nonneg (k : ℕ) (f : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, A i j * f i * f j * Q k (X i 2) (X j 2) ⟪X i, X j⟫ :=
  let hr := psd_form ha (fun i => f i * (az (X i) ^ k).re)
  let hi := psd_form ha (fun i => f i * (az (X i) ^ k).im)
  (add_nonneg hr hi).trans_eq (by
    simp only [← sum_add_distrib, Q_point k (hx _) (hx _), mul_add,
      mul_left_comm, mul_assoc, mul_comm])

theorem S_nonneg (n : ℕ) : ∀ k, k ≤ n →
    0 ≤ ∑ i, ∑ j, A i j * S n k (X i 2) (X j 2) ⟪X i, X j⟫
  | 0, _ => by simpa only [S, mul_assoc] using psd_form ha (fun i => D n 0 (X i 2))
  | k+1, h =>
    let hs := S_nonneg n k (Nat.le_of_succ_le h)
    let hp := Q_nonneg ha hx (k+1) (fun i => D n (k+1) (X i 2))
    let ht := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (coef_nonneg h)) hp
    (add_nonneg hs ht).trans_eq (by
      simp only [S, mul_add, mul_sum, ← sum_add_distrib, mul_left_comm,
        mul_assoc])

/-- The addition formula yields a positive quadratic form without any
strict interior, independence or distinctness assumption. -/
theorem projection (n : ℕ) : 0 ≤ ∑ i, ∑ j, A i j * P n ⟪X i, X j⟫ :=
  (S_nonneg ha hx n n le_rfl).trans_eq
    (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (A i j * ·) (addition n (mem_unit (hx i)) (X j 2) ⟪X i, X j⟫))
end

end T21.Zonal
