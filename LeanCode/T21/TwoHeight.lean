import T21.TwoShift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Interpolation in the height: the point terms are nearly concave functions of the polar angle. -/
noncomputable section
namespace T21.Two
open scoped RealInnerProductSpace

/-- An upper bound for the second derivative bounds the distance below the chord. -/
theorem below_chord {f f' f'' : ℝ → ℝ} {α β M : ℝ} (ab : α < β)
    (h1 : ∀ x ∈ Set.Icc α β, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ Set.Icc α β, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x ∈ Set.Icc α β, f'' x ≤ M) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1-t) * f α + t * f β - M / 2 * (t * (1-t)) * (β-α)^2 ≤ f ((1-t) * α + t * β) := by
  have sub : interior (Set.Icc α β) ⊆ Set.Icc α β := interior_subset
  have c : ConvexOn ℝ (Set.Icc α β) fun x => M / 2 * x^2 - f x :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => M * x - f' x) (f'' := fun x => M - f'' x) (convex_Icc _ _)
      (fun x hx => (((hasDerivAt_pow 2 x).const_mul (M/2)).sub (h1 x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((((hasDerivAt_pow 2 x).const_mul (M/2)).sub (h1 x (sub hx))).congr_deriv (by push_cast; ring)).hasDerivWithinAt)
      (fun x hx => ((((hasDerivAt_id x).const_mul M).sub (h2 x (sub hx))).congr_deriv (by simp)).hasDerivWithinAt)
      (fun x hx => by linarith [h3 x (sub hx)])
  have := c.2 (Set.left_mem_Icc.mpr ab.le) (Set.right_mem_Icc.mpr ab.le) (sub_nonneg.mpr t1) t0 (by ring)
  simp only [smul_eq_mul] at this
  linarith

/-- The two terms of a free point, `u` and `z` are its products with the mark and with `n`. -/
def ptTerm (lam H u z r : ℝ) : ℝ := r⁻¹ + lam * ((z - H*u) * r⁻¹^3)

theorem cur_inner {n e : V} (o : Ortho n e) (a b : ℝ) :
    ⟪cur n e a, cur n e b⟫ = Real.cos a * Real.cos b + Real.sin a * Real.sin b := by
  simp only [cur, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, o.hx, o.he, o.hxe, real_inner_comm n e]
  ring

theorem cur_dist {n e : V} (o : Ortho n e) (a b : ℝ) : ‖cur n e a - cur n e b‖ ≤ |a - b| := by
  have h : ‖cur n e a - cur n e b‖^2 ≤ |a-b|^2 := by
    rw [norm_sub_sq_real, o.cur, o.cur, cur_inner o, ← Real.cos_sub, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := a-b)]
  exact (abs_le_of_sq_le_sq' h (abs_nonneg _)).2

theorem abs_le_one_of_sq {a : ℝ} (h : a^2 ≤ 1) : |a| ≤ 1 := (sq_le_one_iff_abs_le_one a).mp h

theorem bessel {n e y : V} (o : Ortho n e) (hy : ‖y‖ = 1) : ⟪n, y⟫^2 + ⟪e, y⟫^2 ≤ 1 := by
  have h := real_inner_self_nonneg (x := y - ⟪n, y⟫ • n - ⟪e, y⟫ • e)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, o.hx, o.he, o.hxe, hy, real_inner_comm n e, real_inner_comm n y, real_inner_comm e y] at h
  nlinarith

/-- The bound of the second derivative, `ρ ≤ r` and `|lam| ≤ L`, for heights `cos x` with `sin x ≤ 16/25`, i.e. from 0.7684 on. -/
def curvM (ρ L : ℝ) : ℝ := 2 / ρ^3 + L * (8 / ρ^3 + 32 / 25 / ρ^2 + 384 / 25 / ρ^4)

theorem force_curv {S C k u w : ℝ} (sa : |S| ≤ 16/25) (ca : |C| ≤ 1) (Qa : |k| ≤ 1) (ua : |u| ≤ 1) (w0 : 0 ≤ w) :
    |-2 * (S * k) * w^2 - 2 * (C * u) * w^3 + 6 * (C * k^2) * w^3 - 9 * (S * k * u) * w^4 + 15 * (S * k^3) * w^4| ≤
      8 * w^3 + 32/25 * w^2 + 384/25 * w^4 := by
  have m : ∀ {a b c : ℝ}, |a| ≤ c → |b| ≤ 1 → |a * b| ≤ c := fun {a b c} h1 h2 => by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have k2 : |k^2| ≤ 1 := by rw [sq]; exact m Qa Qa
  have b1 := m sa Qa
  have b2 := m ca ua
  have b3 := m ca k2
  have b4 := m b1 ua
  have b5 : |S * k^3| ≤ 16/25 := by rw [show S * k^3 = S * (k^2 * k) by ring]; exact m sa (m k2 Qa)
  have w2 : 0 ≤ w^2 := by positivity
  have w3 : 0 ≤ w^3 := by positivity
  have w4 : 0 ≤ w^4 := by positivity
  have sc : ∀ {a c v : ℝ}, |a| ≤ c → 0 ≤ v → |a * v| ≤ c * v := fun {a c v} h hv => by
    rw [abs_mul, abs_of_nonneg hv]; exact mul_le_mul_of_nonneg_right h hv
  have c1 := abs_le.mp (sc b1 w2)
  have c2 := abs_le.mp (sc b2 w3)
  have c3 := abs_le.mp (sc b3 w3)
  have c4 := abs_le.mp (sc b4 w4)
  have c5 := abs_le.mp (sc b5 w4)
  rw [abs_le]
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2]

theorem radial_curv {q u r w : ℝ} (r2 : r^2 = 2 - 2*u) (q2 : q^2 ≤ r^2 * (1 - r^2/4)) (w0 : 0 ≤ w) (rw1 : r * w = 1) :
    (q * w)^2 ≤ 1 ∧ -u * w^3 + 3 * q^2 * w^5 ≤ 2 * w^3 := by
  have e1 : (q * w)^2 ≤ 1 - r^2/4 := by
    calc (q * w)^2 = q^2 * w^2 := by ring
      _ ≤ (r^2 * (1 - r^2/4)) * w^2 := mul_le_mul_of_nonneg_right q2 (sq_nonneg _)
      _ = (r * w)^2 * (1 - r^2/4) := by ring
      _ = _ := by rw [rw1]; ring
  refine ⟨by nlinarith [sq_nonneg r], ?_⟩
  calc _ = (-u + 3 * (q * w)^2) * w^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg r]) (by positivity)

theorem total_curv {S C q u r ρ lam L : ℝ} (sa : |S| ≤ 16/25) (ca : |C| ≤ 1) (r2 : r^2 = 2 - 2*u)
    (uq : u^2 + q^2 ≤ 1) (hρ : 0 < ρ) (rl : ρ ≤ r) (hl : |lam| ≤ L) :
    -u * r⁻¹^3 + 3 * q^2 * r⁻¹^5 - lam * ((-2 * S * q - 2 * C * u) * r⁻¹^3 +
      (6 * C * q^2 - 9 * S * q * u) * r⁻¹^5 + 15 * S * q^3 * r⁻¹^7) ≤ curvM ρ L := by
  have rp : 0 < r := hρ.trans_le rl
  have q2 : q^2 ≤ r^2 * (1 - r^2/4) := by nlinarith
  have w1 : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ rl
  have rw1 : r * r⁻¹ = 1 := mul_inv_cancel₀ rp.ne'
  have fin : curvM ρ L = 2 * ρ⁻¹^3 + L * (8 * ρ⁻¹^3 + 32/25 * ρ⁻¹^2 + 384/25 * ρ⁻¹^4) := by
    rw [curvM]; field_simp
  rw [fin]
  generalize r⁻¹ = w at w1 rw1 ⊢
  have w0 : 0 ≤ w := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨Q, A⟩ := radial_curv r2 q2 w0 rw1
  have ua : |u| ≤ 1 := abs_le_one_of_sq (by nlinarith [sq_nonneg q])
  have B := force_curv sa ca (abs_le_one_of_sq Q) ua w0
  have ex : (-2 * S * q - 2 * C * u) * w^3 + (6 * C * q^2 - 9 * S * q * u) * w^5 + 15 * S * q^3 * w^7 =
      -2 * (S * (q*w)) * w^2 - 2 * (C * u) * w^3 + 6 * (C * (q*w)^2) * w^3 - 9 * (S * (q*w) * u) * w^4 +
        15 * (S * (q*w)^3) * w^4 := by ring
  rw [ex]
  have L0 : 0 ≤ L := (abs_nonneg _).trans hl
  have D := (abs_mul lam _).trans_le (mul_le_mul hl B (abs_nonneg _) L0)
  have p2 := pow_le_pow_left₀ w0 w1 2
  have p3 := pow_le_pow_left₀ w0 w1 3
  have p4 := pow_le_pow_left₀ w0 w1 4
  have G : L * (8 * w^3 + 32/25 * w^2 + 384/25 * w^4) ≤ L * (8 * ρ⁻¹^3 + 32/25 * ρ⁻¹^2 + 384/25 * ρ⁻¹^4) :=
    mul_le_mul_of_nonneg_left (by linarith) L0
  linarith [(abs_le.mp D).1]

theorem height_interp {n e y : V} (o : Ortho n e) (hy : ‖y‖ = 1) {α β ρ lam L : ℝ} (ab : α < β) (hρ : 0 < ρ)
    (hl : |lam| ≤ L) (hs : ∀ x ∈ Set.Icc α β, 0 ≤ Real.sin x ∧ Real.sin x ≤ 16/25) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (low : ρ + (β - α) ≤ ‖cur n e ((1-t) * α + t * β) - y‖) :
    (1-t) * ptTerm lam (Real.cos α) ⟪cur n e α, y⟫ ⟪n, y⟫ ‖cur n e α - y‖ +
      t * ptTerm lam (Real.cos β) ⟪cur n e β, y⟫ ⟪n, y⟫ ‖cur n e β - y‖ -
      curvM ρ L / 2 * (t * (1-t)) * (β-α)^2 ≤
      ptTerm lam (Real.cos ((1-t) * α + t * β)) ⟪cur n e ((1-t) * α + t * β), y⟫ ⟪n, y⟫
        ‖cur n e ((1-t) * α + t * β) - y‖ := by
  set z := ⟪n, y⟫ with hz
  set X := ⟪e, y⟫ with hX
  have bs : z^2 + X^2 ≤ 1 := bessel o hy
  let u : ℝ → ℝ := fun x => Real.cos x * z + Real.sin x * X
  let q : ℝ → ℝ := fun x => -Real.sin x * z + Real.cos x * X
  have iu : ∀ x, ⟪cur n e x, y⟫ = u x := fun x => by
    rw [cur, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  let r : ℝ → ℝ := fun x => ‖cur n e x - y‖
  have r2 : ∀ x, r x^2 = 2 - 2 * u x := fun x => by
    simp only [r]; rw [norm_sub_sq_real, o.cur, hy, iu]; ring
  have uq : ∀ x, u x^2 + q x^2 ≤ 1 := fun x => by
    have : u x^2 + q x^2 = z^2 + X^2 := by
      simp only [u, q]; linear_combination (z^2 + X^2) * Real.sin_sq_add_cos_sq x
    rw [this]; exact bs
  have rl : ∀ x ∈ Set.Icc α β, ρ ≤ r x := by
    intro x hx
    have m0 : α ≤ (1-t) * α + t * β := by nlinarith
    have m1 : (1-t) * α + t * β ≤ β := by nlinarith
    have d := cur_dist o ((1-t) * α + t * β) x
    have a : |(1-t) * α + t * β - x| ≤ β - α := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have tr := norm_sub_le_norm_sub_add_norm_sub (cur n e ((1-t) * α + t * β)) (cur n e x) y
    simp only [r]; linarith
  have du : ∀ x, HasDerivAt u (q x) x := fun x =>
    ((Real.hasDerivAt_cos x).mul_const z).add ((Real.hasDerivAt_sin x).mul_const X)
  have dq : ∀ x, HasDerivAt q (-u x) x := fun x =>
    (((Real.hasDerivAt_sin x).neg.mul_const z).add ((Real.hasDerivAt_cos x).mul_const X)).congr_deriv (by simp only [u]; ring)
  have dr : ∀ x ∈ Set.Icc α β, HasDerivAt (fun x => (r x)⁻¹) (q x * (r x)⁻¹^3) x := by
    intro x hx
    have rp : 0 < r x := hρ.trans_le (rl x hx)
    have e : r = fun x => √(2 - 2 * u x) := funext fun x => by rw [← r2, Real.sqrt_sq (norm_nonneg _)]
    have p : (2 - 2 * u x) ≠ 0 := by rw [← r2]; positivity
    have h := (((du x).const_mul 2).const_sub 2).sqrt p
    rw [← e] at h
    refine (h.inv rp.ne').congr_deriv ?_
    have : √(2 - 2 * u x) = r x := by rw [e]
    rw [this]; field_simp
  have dr3 : ∀ x ∈ Set.Icc α β, HasDerivAt (fun x => (r x)⁻¹^3) (3 * q x * (r x)⁻¹^5) x := fun x hx =>
    ((dr x hx).pow 3).congr_deriv (by push_cast; ring)
  have dr5 : ∀ x ∈ Set.Icc α β, HasDerivAt (fun x => (r x)⁻¹^5) (5 * q x * (r x)⁻¹^7) x := fun x hx =>
    ((dr x hx).pow 5).congr_deriv (by push_cast; ring)
  have cs := fun x => Real.sin_sq_add_cos_sq x
  have form : ∀ x, ptTerm lam (Real.cos x) ⟪cur n e x, y⟫ z ‖cur n e x - y‖ =
      (r x)⁻¹ - lam * (Real.sin x * q x * (r x)⁻¹^3) := by
    intro x
    rw [ptTerm, iu]
    have : z - Real.cos x * u x = -(Real.sin x * q x) := by
      simp only [u, q]; linear_combination (-z) * cs x
    rw [this]; simp only [r]; ring
  rw [form, form, form]
  refine below_chord (f := fun x => (r x)⁻¹ - lam * (Real.sin x * q x * (r x)⁻¹^3))
    (f' := fun x => q x * (r x)⁻¹^3 - lam * ((Real.cos x * q x - Real.sin x * u x) * (r x)⁻¹^3 + 3 * (Real.sin x * q x^2 * (r x)⁻¹^5)))
    (f'' := fun x => -u x * (r x)⁻¹^3 + 3 * q x^2 * (r x)⁻¹^5 - lam * ((-2 * Real.sin x * q x - 2 * Real.cos x * u x) * (r x)⁻¹^3 +
      (6 * Real.cos x * q x^2 - 9 * Real.sin x * q x * u x) * (r x)⁻¹^5 + 15 * Real.sin x * q x^3 * (r x)⁻¹^7))
    ab ?_ ?_ ?_ t0 t1
  · intro x hx
    refine ((dr x hx).sub ((((Real.hasDerivAt_sin x).mul (dq x)).mul (dr3 x hx)).const_mul lam)).congr_deriv ?_
    simp only [Pi.mul_apply]; ring
  · intro x hx
    have a := (dq x).mul (dr3 x hx)
    have b := (((Real.hasDerivAt_cos x).mul (dq x)).sub ((Real.hasDerivAt_sin x).mul (du x))).mul (dr3 x hx)
    have c := (((Real.hasDerivAt_sin x).mul ((dq x).pow 2)).mul (dr5 x hx)).const_mul 3
    refine (a.sub ((b.add c).const_mul lam)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; push_cast; ring
  · intro x hx
    obtain ⟨s0, s1⟩ := hs x hx
    exact total_curv (by rw [abs_of_nonneg s0]; exact s1) (Real.abs_cos_le_one x) (r2 x) (uq x) hρ (rl x hx) hl

/-- The factor of the inverse chords between the marks. -/
theorem pair_interp {α β lam : ℝ} (ab : α < β) (hl : |lam| ≤ 1/10)
    (hs : ∀ x ∈ Set.Icc α β, 1/2 ≤ Real.sin x) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1-t) * ((1 + lam * Real.cos α) / Real.sin α) + t * ((1 + lam * Real.cos β) / Real.sin β) -
      18 / 2 * (t * (1-t)) * (β-α)^2 ≤ (1 + lam * Real.cos ((1-t) * α + t * β)) / Real.sin ((1-t) * α + t * β) := by
  refine below_chord (f := fun x => (1 + lam * Real.cos x) / Real.sin x) (f' := fun x => (-lam - Real.cos x) / Real.sin x^2)
    (f'' := fun x => (Real.sin x^2 + 2 * Real.cos x * (lam + Real.cos x)) / Real.sin x^3) ab ?_ ?_ ?_ t0 t1
  · intro x hx
    have s0 : 0 < Real.sin x := by linarith [hs x hx]
    refine ((((Real.hasDerivAt_cos x).const_mul lam).const_add 1).div (Real.hasDerivAt_sin x) s0.ne').congr_deriv ?_
    field_simp
    linear_combination (-lam) * Real.sin_sq_add_cos_sq x
  · intro x hx
    have s0 : 0 < Real.sin x := by linarith [hs x hx]
    refine (((Real.hasDerivAt_cos x).const_sub (-lam)).div ((Real.hasDerivAt_sin x).pow 2) (pow_ne_zero 2 s0.ne')).congr_deriv ?_
    simp only [Pi.pow_apply]; field_simp; push_cast; ring
  · intro x hx
    have s0 := hs x hx
    have sp : 0 < Real.sin x := by linarith
    have c := Real.sin_sq_add_cos_sq x
    have ca := abs_le.mp (Real.abs_cos_le_one x)
    have la := abs_le.mp hl
    rw [div_le_iff₀ (by positivity)]
    have s3 : 1/8 ≤ Real.sin x^3 := by
      have := pow_le_pow_left₀ (by norm_num) s0 3; norm_num at this ⊢; linarith
    have : Real.cos x * lam ≤ 1/10 := by nlinarith
    nlinarith

end T21.Two
