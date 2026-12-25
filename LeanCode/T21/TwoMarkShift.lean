import T21.TwoBound

/-! The shift vectors of a mark `X` with a velocity `γ e`: values at a point and inner products for two
arbitrary marks. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

def mshift (b : ℕ → ℕ → ℝ) (X e : V) (γ : ℝ) (l : ℕ) : Feat l :=
  b l 0 • shift l X e 0 + (b l 1 * γ) • shift l X e 1 + (b l 2 * γ^2) • shift l X e 2

/-- The value at a point, with `t = ⟪X, y⟫`, `u = ⟪γ e, y⟫`, `n = γ^2`, and its derivatives in `t` and `u`. -/
def mF (b : ℕ → ℝ) (l : ℕ) (n t u : ℝ) : ℝ :=
  b 0 * D l 0 t + b 1 * (u * D l 1 t) + b 2 * ((2*u^2 - n*(1-t^2)) * D l 2 t)
def mFt (b : ℕ → ℝ) (l : ℕ) (n t u : ℝ) : ℝ :=
  b 0 * D l 1 t + b 1 * (u * D l 2 t) + b 2 * (2*n*t * D l 2 t + (2*u^2 - n*(1-t^2)) * D l 3 t)
def mFu (b : ℕ → ℝ) (l : ℕ) (t u : ℝ) : ℝ := b 1 * D l 1 t + b 2 * (4*u * D l 2 t)
def mFtt (b : ℕ → ℝ) (l : ℕ) (n t u : ℝ) : ℝ :=
  b 0 * D l 2 t + b 1 * (u * D l 3 t) +
    b 2 * (2*n * D l 2 t + 4*n*t * D l 3 t + (2*u^2 - n*(1-t^2)) * D l 4 t)
def mFtu (b : ℕ → ℝ) (l : ℕ) (t u : ℝ) : ℝ := b 1 * D l 2 t + b 2 * (4*u * D l 3 t)

/-- The inner product of the shifts of two marks, with `v = ⟪X, γ' e'⟫`, `s = ⟪γ e, γ' e'⟫`. -/
def mK (b : ℕ → ℝ) (l : ℕ) (n n' t u v s : ℝ) : ℝ :=
  b 0 * mF b l n t u + b 1 * (mFt b l n t u * v + mFu b l t u * s) +
    b 2 * (mFtt b l n t u * (2*v^2 - n'*(1-t^2)) + 2 * mFtu b l t u * (2*v*s + n'*t*u) +
      b 2 * (4 * D l 2 t) * (2*s^2 - n'*(n - u^2)))

theorem mshift_eval (b : ℕ → ℕ → ℝ) {X e y : V} (h : Ortho X e) (hy : ‖y‖ = 1) (γ : ℝ) (l : ℕ) :
    ⟪mshift b X e γ l, feat l y⟫ = mF (b l) l (γ^2) ⟪X, y⟫ (γ * ⟪e, y⟫) := by
  rw [real_inner_comm, mshift, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, shift_eval l h hy 0 (by norm_num), shift_eval l h hy 1 (by norm_num),
    shift_eval l h hy 2 (by norm_num)]
  simp only [fac, mF]; ring

/-- The derivatives along the circle through the second mark. -/
def mchain (b : ℕ → ℝ) (l : ℕ) (n t u t1 u1 : ℝ) : ℕ → ℝ
  | 0 => mF b l n t u
  | 1 => mFt b l n t u * t1 + mFu b l t u * u1
  | 2 => mFtt b l n t u * t1^2 + 2 * mFtu b l t u * (t1 * u1) + b 2 * (4 * D l 2 t) * u1^2 -
      mFt b l n t u * t - mFu b l t u * u
  | _ => 0

theorem mchain_deriv (b : ℕ → ℝ) (l : ℕ) (n t u t1 u1 : ℝ) (j : ℕ) (hj : j < 2) (φ : ℝ) :
    HasDerivAt (fun φ => mchain b l n (Real.cos φ * t + Real.sin φ * t1) (Real.cos φ * u + Real.sin φ * u1)
        (-Real.sin φ * t + Real.cos φ * t1) (-Real.sin φ * u + Real.cos φ * u1) j)
      (mchain b l n (Real.cos φ * t + Real.sin φ * t1) (Real.cos φ * u + Real.sin φ * u1)
        (-Real.sin φ * t + Real.cos φ * t1) (-Real.sin φ * u + Real.cos φ * u1) (j+1)) φ := by
  have A : ∀ x y : ℝ, HasDerivAt (fun φ => Real.cos φ * x + Real.sin φ * y) (-Real.sin φ * x + Real.cos φ * y) φ :=
    fun x y => ((Real.hasDerivAt_cos φ).mul_const x).add ((Real.hasDerivAt_sin φ).mul_const y)
  have B : ∀ x y : ℝ, HasDerivAt (fun φ => -Real.sin φ * x + Real.cos φ * y) (-Real.cos φ * x + -Real.sin φ * y) φ :=
    fun x y => ((Real.hasDerivAt_sin φ).neg.mul_const x).add ((Real.hasDerivAt_cos φ).mul_const y)
  have hd := fun k => (D_deriv_all l k (Real.cos φ * t + Real.sin φ * t1)).comp φ (A t t1)
  have hE : HasDerivAt (fun φ => 2*(Real.cos φ * u + Real.sin φ * u1)^2 - n*(1-(Real.cos φ * t + Real.sin φ * t1)^2)) _ φ :=
    (((A u u1).pow 2).const_mul 2).sub ((((A t t1).pow 2).const_sub 1).const_mul n)
  interval_cases j
  · refine HasDerivAt.congr_deriv ((((hd 0).const_mul (b 0)).add (((A u u1).mul (hd 1)).const_mul (b 1))).add
      ((hE.mul (hd 2)).const_mul (b 2))) ?_
    simp only [mchain, mFt, mFu, Function.comp_apply]; push_cast; ring
  · have h1 := (((hd 1).const_mul (b 0)).add (((A u u1).mul (hd 2)).const_mul (b 1))).add
      (((((A t t1).const_mul (2*n)).mul (hd 2)).add (hE.mul (hd 3))).const_mul (b 2))
    have h2 := ((hd 1).const_mul (b 1)).add ((((A u u1).const_mul 4).mul (hd 2)).const_mul (b 2))
    refine HasDerivAt.congr_deriv ((h1.mul (B t t1)).add (h2.mul (B u u1))) ?_
    simp only [mchain, mFt, mFu, mFtt, mFtu, Function.comp_apply, Pi.add_apply, Pi.mul_apply]; push_cast; ring

theorem mshift_tay (b : ℕ → ℕ → ℝ) {X e X' e' : V} (h : Ortho X e) (h' : Ortho X' e') (γ : ℝ) (l j : ℕ) (hj : j ≤ 2) :
    ⟪mshift b X e γ l, tay l X' e' j⟫ =
      mchain (b l) l (γ^2) ⟪X, X'⟫ (γ * ⟪e, X'⟫) ⟪X, e'⟫ (γ * ⟪e, e'⟫) j := by
  have k := inner_path_iter (X := X') (e := e') (mshift b X e γ l)
    (fun j φ => mchain (b l) l (γ^2) (Real.cos φ * ⟪X, X'⟫ + Real.sin φ * ⟪X, e'⟫)
      (Real.cos φ * (γ * ⟪e, X'⟫) + Real.sin φ * (γ * ⟪e, e'⟫)) (-Real.sin φ * ⟪X, X'⟫ + Real.cos φ * ⟪X, e'⟫)
      (-Real.sin φ * (γ * ⟪e, X'⟫) + Real.cos φ * (γ * ⟪e, e'⟫)) j)
    (fun φ => by
      rw [path, mshift_eval b h (h'.cur φ)]
      simp only [mchain, Two.cur, inner_add_right, real_inner_smul_right]
      congr 1; ring)
    2 (fun j hj φ => mchain_deriv _ _ _ _ _ _ _ j hj φ) j hj 0
  simpa [tay] using k

theorem mshift_inner (b : ℕ → ℕ → ℝ) {X e X' e' : V} (h : Ortho X e) (h' : Ortho X' e') (γ γ' : ℝ) (l : ℕ) :
    ⟪mshift b X e γ l, mshift b X' e' γ' l⟫ =
      mK (b l) l (γ^2) (γ'^2) ⟪X, X'⟫ (γ * ⟪e, X'⟫) (γ' * ⟪X, e'⟫) (γ * γ' * ⟪e, e'⟫) := by
  have t := fun j hj => mshift_tay b h h' γ l j hj
  have r0 := D_rec_all l 0 ⟪X, X'⟫
  have r1 := D_rec_all l 1 ⟪X, X'⟫
  have r2 := D_rec_all l 2 ⟪X, X'⟫
  rw [mshift.eq_def b X' e' γ' l]
  simp only [shift, sum_range_succ, sum_range_zero, zero_add, inner_add_right, real_inner_smul_right, mat,
    t 0 (by norm_num), t 1 (by norm_num), t 2 (by norm_num), Int.cast_zero, zero_mul, add_zero]
  simp only [μ, Nat.cast_zero, Nat.cast_one, zero_add, Nat.cast_ofNat] at r0 r1 r2
  simp only [mchain, mK, mF, mFt, mFu, mFtt, mFtu]
  push_cast
  linear_combination (b l 2 * γ'^2 * b l 0) * r0 + (b l 2 * γ'^2 * b l 1 * (γ * ⟪e, X'⟫)) * r1 +
    (b l 2 * γ'^2 * b l 2 * (2 * (γ * ⟪e, X'⟫)^2 - γ^2 * (1 - ⟪X, X'⟫^2))) * r2

end T21.Two
