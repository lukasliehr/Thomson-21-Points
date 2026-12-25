import T21.TwoShiftPoly
import T21.TwoFeature

/-! Values and inner products of the shift vectors. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

/-- `X` and `e` are orthonormal. -/
structure Ortho (X e : V) : Prop where
  hx : ‖X‖ = 1
  he : ‖e‖ = 1
  hxe : ⟪X, e⟫ = 0

theorem Ortho.cur {X e : V} (h : Ortho X e) (φ : ℝ) : ‖cur X e φ‖ = 1 := by
  have s : ‖Two.cur X e φ‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Two.cur]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h.hx, h.he, real_inner_comm X e, h.hxe]
    linear_combination Real.cos_sq_add_sin_sq φ
  exact (sq_eq_one_iff_of_side) s
  where sq_eq_one_iff_of_side {a : V} (s : ‖a‖^2 = 1) : ‖a‖ = 1 := by
          have := norm_nonneg a; nlinarith

/-- The derivatives of `P n` along a circle. -/
def chain (n : ℕ) (u w : ℝ) : ℕ → ℝ
  | 0 => D n 0 u
  | 1 => D n 1 u * w
  | 2 => D n 2 u * w^2 - D n 1 u * u
  | 3 => D n 3 u * w^3 - 3 * D n 2 u * u * w - D n 1 u * w
  | _ => 0

theorem chain_deriv (n : ℕ) (u w : ℝ) (j : ℕ) (hj : j < 3) (φ : ℝ) :
    HasDerivAt (fun φ => chain n (Real.cos φ * u + Real.sin φ * w) (-Real.sin φ * u + Real.cos φ * w) j)
      (chain n (Real.cos φ * u + Real.sin φ * w) (-Real.sin φ * u + Real.cos φ * w) (j+1)) φ := by
  have hu : HasDerivAt (fun φ => Real.cos φ * u + Real.sin φ * w)
      (-Real.sin φ * u + Real.cos φ * w) φ :=
    ((Real.hasDerivAt_cos φ).mul_const u).add ((Real.hasDerivAt_sin φ).mul_const w)
  have hw : HasDerivAt (fun φ => -Real.sin φ * u + Real.cos φ * w)
      (-Real.cos φ * u + -Real.sin φ * w) φ :=
    ((Real.hasDerivAt_sin φ).neg.mul_const u).add ((Real.hasDerivAt_cos φ).mul_const w)
  have hd := fun k => (D_deriv_all n k (Real.cos φ * u + Real.sin φ * w)).comp φ hu
  interval_cases j
  · exact hd 0
  · refine HasDerivAt.congr_deriv ((hd 1).mul hw) ?_
    simp only [chain, Function.comp_apply]; ring
  · refine HasDerivAt.congr_deriv (((hd 2).mul (hw.pow 2)).sub ((hd 1).mul hu)) ?_
    simp only [chain, Function.comp_apply, Pi.pow_apply]; push_cast; ring

theorem tay_eval (n : ℕ) {X e y : V} (h : Ortho X e) (hy : ‖y‖ = 1) (j : ℕ) (hj : j ≤ 3) :
    ⟪feat n y, tay n X e j⟫ = chain n ⟪X, y⟫ ⟪e, y⟫ j := by
  have k := inner_path_iter (feat n y)
    (fun j φ => chain n (Real.cos φ * ⟪X, y⟫ + Real.sin φ * ⟪e, y⟫)
      (-Real.sin φ * ⟪X, y⟫ + Real.cos φ * ⟪e, y⟫) j)
    (fun φ => by
      rw [path, inner_feat n hy (h.cur φ), real_inner_comm, Two.cur, inner_add_left,
        real_inner_smul_left, real_inner_smul_left]; rfl)
    3 (fun j hj φ => chain_deriv n _ _ j hj φ) j hj 0
  simpa [tay] using k

theorem D_rec_all (n k : ℕ) (x : ℝ) :
    μ n k * D n k x = 2 * ((k : ℝ)+1) * x * D n (k+1) x - (1-x^2) * D n (k+2) x := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [D_hi h, D_hi (by omega), D_hi (by omega)]; ring
  · exact D_rec h x

/-- The angular factors. -/
def fac : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, w => w
  | 2, u, w => 2*w^2 - (1-u^2)
  | 3, u, w => 4*w^3 - 3*w*(1-u^2)
  | _, _, _ => 0

/-- The shift vector of order `k ≤ 3` at `X` in the direction `e`. -/
def shift (n : ℕ) (X e : V) (k : ℕ) : Feat n := ∑ i ∈ range 4, (mat n k i : ℝ) • tay n X e i

theorem shift_eval (n : ℕ) {X e y : V} (h : Ortho X e) (hy : ‖y‖ = 1) (k : ℕ) (hk : k ≤ 3) :
    ⟪feat n y, shift n X e k⟫ = D n k ⟪X, y⟫ * fac k ⟪X, y⟫ ⟪e, y⟫ := by
  have t := fun j hj => tay_eval n h hy j hj
  simp only [shift, sum_range_succ, sum_range_zero, zero_add, inner_add_right,
    real_inner_smul_right, t 0 (by norm_num), t 1 (by norm_num), t 2 (by norm_num), t 3 le_rfl]
  have r0 := D_rec_all n 0 ⟪X, y⟫
  have r1 := D_rec_all n 1 ⟪X, y⟫
  simp only [μ, Nat.cast_zero, Nat.cast_one, zero_add] at r0 r1
  interval_cases k <;> simp only [mat, chain, fac] <;> push_cast
  · ring
  · ring
  · linear_combination r0
  · linear_combination (3 * ⟪e, y⟫) * r1

/-! ### Functions on the circle -/

def cv (f : Poly × Poly) (φ : ℝ) : ℝ := ev f.1 (Real.cos φ) + Real.sin φ * ev f.2 (Real.cos φ)

theorem cv_deriv (f : Poly × Poly) (φ : ℝ) : HasDerivAt (cv f) (cv (dC f) φ) φ := by
  have h1 := (ev_der f.1 (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
  have h2 := (ev_der f.2 (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
  refine HasDerivAt.congr_deriv (h1.add ((Real.hasDerivAt_sin φ).mul h2)) ?_
  simp only [cv, dC, ev_sub, ev_mul, ev_smul, ev_cons, ev_nil, Function.comp_apply]
  push_cast
  linear_combination (-ev (der f.2) (Real.cos φ)) * Real.sin_sq_add_cos_sq φ

theorem lin4_cv (a b c d : ℤ) (f : Poly × Poly) (φ : ℝ) : cv (lin4 a b c d f) φ =
    a * cv f φ + b * cv (dC f) φ + c * cv (dC (dC f)) φ + d * cv (dC (dC (dC f))) φ := by
  simp only [lin4, cv, ev_add, ev_smul]; ring

/-- `q` is the polynomial `2^21 P n`. -/
def IsLeg (n : ℕ) (q : Poly) : Prop := ∀ x, ev q x = 2097152 * P n x

theorem isLeg_leg (i : ℕ) (hi : i < 22) : IsLeg i (leg.getD i []) := by
  intro x
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [leg_length]; exact hi), Option.getD_some]
  exact leg_eq i hi x

theorem IsLeg.der {n : ℕ} {q : Poly} (h : IsLeg n q) (x : ℝ) :
    ev (der q) x = 2097152 * D n 1 x := by
  have a := ev_der q x
  rw [show ev q = fun x => 2097152 * D n 0 x from funext h] at a
  exact a.unique ((D_deriv_all n 0 x).const_mul _)

theorem IsLeg.der2 {n : ℕ} {q : Poly} (h : IsLeg n q) (x : ℝ) :
    ev (Two.der (Two.der q)) x = 2097152 * D n 2 x := by
  have a := ev_der (Two.der q) x
  rw [show ev (Two.der q) = fun x => 2097152 * D n 1 x from funext h.der] at a
  exact a.unique ((D_deriv_all n 1 x).const_mul _)

theorem IsLeg.der3 {n : ℕ} {q : Poly} (h : IsLeg n q) (x : ℝ) :
    ev (Two.der (Two.der (Two.der q))) x = 2097152 * D n 3 x := by
  have a := ev_der (Two.der (Two.der q)) x
  rw [show ev (Two.der (Two.der q)) = fun x => 2097152 * D n 2 x from funext h.der2] at a
  exact a.unique ((D_deriv_all n 2 x).const_mul _)

/-- On the circle through `X` and `e`. -/
theorem shift_circle (n : ℕ) {q : Poly} (hq : IsLeg n q) {X e : V} (h : Ortho X e) (k : ℕ)
    (hk : k ≤ 3) (φ : ℝ) :
    ⟪shift n X e k, path n X e φ⟫ = cv (psi q k) φ / 2097152 := by
  rw [real_inner_comm, path, shift_eval n h (h.cur φ) k hk]
  have u : ⟪X, cur X e φ⟫ = Real.cos φ := by
    simp [cur, inner_add_right, real_inner_smul_right, h.hx, h.hxe]
  have w : ⟪e, cur X e φ⟫ = Real.sin φ := by
    simp [cur, inner_add_right, real_inner_smul_right, h.he, real_inner_comm X e, h.hxe]
  have s := Real.sin_sq_add_cos_sq φ
  rw [u, w]
  interval_cases k <;> simp only [psi, cv, fac, ev_mul, ev_cons, ev_nil, hq _, hq.der, hq.der2,
    hq.der3, P] <;> push_cast
  · ring
  · ring
  · linear_combination (2 * D n 2 (Real.cos φ)) * s - D n 2 (Real.cos φ) * 0
  · linear_combination (4 * D n 3 (Real.cos φ) * Real.sin φ) * s

theorem shift_circle_iter (n : ℕ) {q : Poly} (hq : IsLeg n q) {X e : V} (h : Ortho X e) (k : ℕ)
    (hk : k ≤ 3) (j : ℕ) (φ : ℝ) :
    ⟪shift n X e k, iteratedDeriv j (path n X e) φ⟫ = cv (dC^[j] (psi q k)) φ / 2097152 :=
  inner_path_iter _ (fun j φ => cv (dC^[j] (psi q k)) φ / 2097152)
    (shift_circle n hq h k hk) j
    (fun j _ φ => by
      simp only [Function.iterate_succ_apply']; exact (cv_deriv _ φ).div_const _) j le_rfl φ

theorem shift_same (n : ℕ) {q : Poly} (hq : IsLeg n q) {X e : V} (h : Ortho X e) (k j : ℕ)
    (hk : k ≤ 3) :
    ⟪shift n X e k, shift n X e j⟫ = ev (sameP n q k j).1 1 / 2097152 := by
  have t := fun i => shift_circle_iter n hq h k hk i 0
  have c : ev (sameP n q k j).1 1 = cv (sameP n q k j) 0 := by simp [cv]
  rw [c, sameP, lin4_cv, shift.eq_def n X e j]
  simp only [inner_add_right, real_inner_smul_right, tay, t, sum_range_succ, sum_range_zero, zero_add,
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  ring

/-- The opposite point of the pair, seen from `X`. -/
theorem tay_opposite (n : ℕ) (X e : V) (θ : ℝ) (j : ℕ) :
    tay n (cur X e θ) (Real.sin θ • X - Real.cos θ • e) j =
      (-1 : ℝ)^j • iteratedDeriv j (path n X e) θ := by
  have p : path n (cur X e θ) (Real.sin θ • X - Real.cos θ • e) = fun β => path n X e (θ - β) := by
    funext β
    have : cur (cur X e θ) (Real.sin θ • X - Real.cos θ • e) β = cur X e (θ - β) := by
      simp only [cur, Real.cos_sub, Real.sin_sub]; module
    rw [path, path, this]
  rw [tay, p, iteratedDeriv_comp_const_sub]
  simp

theorem shift_cross (n : ℕ) {q : Poly} (hq : IsLeg n q) {X e : V} (h : Ortho X e) (θ : ℝ)
    (k j : ℕ) (hk : k ≤ 3) :
    ⟪shift n X e k, shift n (cur X e θ) (Real.sin θ • X - Real.cos θ • e) j⟫ =
      cv (crossP n q k j) θ / 2097152 := by
  have t := fun i => shift_circle_iter n hq h k hk i θ
  rw [crossP, lin4_cv, shift.eq_def n _ _ j]
  simp only [inner_add_right, real_inner_smul_right, tay_opposite, t, sum_range_succ, sum_range_zero,
    zero_add, Function.iterate_succ_apply', Function.iterate_zero_apply]
  push_cast
  ring

end T21.Two
