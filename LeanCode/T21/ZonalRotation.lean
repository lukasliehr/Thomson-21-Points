import T21.ZonalLegendre

noncomputable section
namespace T21.Zonal
open Finset

def Q : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, u, v, w => w-u*v
  | k+2, u, v, w => 2*(w-u*v)*Q (k+1) u v w - ((1-u^2)*(1-v^2))*Q k u v w

theorem Q_step (k : ℕ) (u v w : ℝ) :
    Q (k+2) u v w = 2*(w-u*v)*Q (k+1) u v w - ((1-u^2)*(1-v^2))*Q k u v w := rfl

theorem Q_back (k : ℕ) (u v w : ℝ) :
    (k:ℝ) * ((1-u^2)*(1-v^2)) * Q (k-1) u v w =
    k * (2*(w-u*v)*Q k u v w - Q (k+1) u v w) :=
  match k with
  | 0 => by simp
  | k+1 => by rw [Nat.add_sub_cancel, Q_step, sub_sub_cancel, mul_assoc]

section
variable {u v : ℝ → ℝ} {x w a : ℝ}
  (hu : HasDerivAt u (a * (1 - u x ^ 2)) x)
  (hv : HasDerivAt v (a * (w - u x * v x)) x)

include hu hv

/-- Derivative along a meridian with fixed third product. -/
theorem Q_deriv : ∀ k : ℕ, HasDerivAt (fun t => Q k (u t) (v t) w)
    (-(k:ℝ) * a * (u x * Q k (u x) (v x) w + v x * (1-u x^2) * Q (k-1) (u x) (v x) w)) x
  | 0 => (hasDerivAt_const x (1:ℝ)).congr_deriv (by simp)
  | 1 => ((hasDerivAt_const x w).sub (hu.fun_mul hv)).congr_deriv
      (by simp only [Q, Nat.cast_one, Nat.sub_self]; ring)
  | k+2 =>
    let hd := (hasDerivAt_const x w).sub (hu.fun_mul hv)
    let he := ((hasDerivAt_const x (1:ℝ)).sub (hu.pow 2)).fun_mul
      ((hasDerivAt_const x (1:ℝ)).sub (hv.pow 2))
    let h1 := Q_deriv (k+1)
    let h0 := Q_deriv k
    ((((hd.const_mul 2).fun_mul h1).sub (he.fun_mul h0))).congr_deriv
      (by
        linear_combination (norm := (simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
          Pi.sub_apply, Pi.pow_apply, Nat.add_sub_cancel, show k+2-1=k+1 from rfl, Q_step k]; ring)) a * v x * (1 - u x^2) * Q_back k (u x) (v x) w)
end

def S (n : ℕ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, u, v, _ => D n 0 u * D n 0 v
  | k+1, u, v, w => S n k u v w +
    2 * coef n (k+1) * D n (k+1) u * D n (k+1) v * Q (k+1) u v w

def flux (n k : ℕ) (u v w : ℝ) : ℝ :=
  coef n k * ((1-u^2) * D n (k+1) u * D n k v * Q k u v w +
    D n k u * D n (k+1) v * Q (k+1) u v w)

section
variable {u v : ℝ → ℝ} {x w a : ℝ}
  (hu : HasDerivAt u (a * (1 - u x ^ 2)) x)
  (hv : HasDerivAt v (a * (w - u x * v x)) x)
include hu hv

set_option maxHeartbeats 1000000 in
theorem S_deriv {n : ℕ} : ∀ k : ℕ, k ≤ n →
    HasDerivAt (fun t => S n k (u t) (v t) w) (a * flux n k (u x) (v x) w) x
  | 0, h => (((D_deriv h (u x)).comp x hu).fun_mul ((D_deriv h (v x)).comp x hv)).congr_deriv
      (by simp only [flux, Function.comp_apply, coef, prod_range_zero, Q]; ring)
  | k+1, h =>
    let a1 := (D_deriv h (u x)).comp x hu
    let a2 := (D_deriv h (v x)).comp x hv
    let p := S_deriv k (Nat.le_of_succ_le h)
    let q := (((a1.const_mul (2 * coef n (k+1))).fun_mul a2).fun_mul (Q_deriv hu hv (k+1)))
    (p.add q).congr_deriv (by
      linear_combination (norm := (simp only [flux, Function.comp_apply, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, ← coef_step (show k < n from h), Q_step k]; ring))
        a * coef n (k+1) * D n (k+1) (v x) * Q (k+1) (u x) (v x) w * D_rec (Nat.le_of_succ_le h) (u x) +
        a * coef n (k+1) * (1-u x^2) * D n (k+1) (u x) * Q k (u x) (v x) w *
          D_rec (Nat.le_of_succ_le h) (v x))
end

end T21.Zonal
