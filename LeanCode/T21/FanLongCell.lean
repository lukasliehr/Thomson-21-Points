import T21.FanLong
import T21.TwoTab
import T21.TwoLift
import T21.TwoMarkShift

/-! Soundness of the checks of `FanLong.lean` for one cell: linear inequalities, planes, the pair of marks, constants. -/
noncomputable section
namespace T21.Long
open Finset Two

/-! ### Linear inequalities -/

theorem mn3_le {c l x y : ℤ} {X : ℝ} (h0 : (x : ℝ) ≤ X) (h1 : X ≤ y) : (mn3 c l x y : ℝ) ≤ 2 * (100000 * c * X + l * X^2) := by
  have a0 : (mn3 c l x y : ℝ) ≤ 200000 * (c * x) + 2 * (l * (x * x)) := by
    have : mn3 c l x y ≤ 200000 * (c * x) + 2 * (l * (x * x)) := min_le_left _ _
    exact_mod_cast this
  have a1 : (mn3 c l x y : ℝ) ≤ 100000 * (c * (x + y)) + 2 * (l * (x * y)) := by
    have : mn3 c l x y ≤ 100000 * (c * (x + y)) + 2 * (l * (x * y)) := (min_le_right _ _).trans (min_le_left _ _)
    exact_mod_cast this
  have a2 : (mn3 c l x y : ℝ) ≤ 200000 * (c * y) + 2 * (l * (y * y)) := by
    have : mn3 c l x y ≤ 200000 * (c * y) + 2 * (l * (y * y)) := (min_le_right _ _).trans (min_le_right _ _)
    exact_mod_cast this
  rcases (h0.trans h1).eq_or_lt with e | lt
  · have : X = x := le_antisymm (h1.trans e.ge) h0
    rw [this]; linarith
  have p := sub_pos.mpr lt
  have q0 := mul_le_mul_of_nonneg_left a0 (sq_nonneg ((y : ℝ) - X))
  have q1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))
  have q2 := mul_le_mul_of_nonneg_left a2 (sq_nonneg (X - x))
  refine le_of_mul_le_mul_left ?_ (pow_pos p 2)
  linarith

/-- The coordinates of `Y_j` lie in the box. -/
structure Bx.Mem (b : Bx) (t u w : ℝ) : Prop where
  one : t^2 + u^2 + w^2 = 1
  t0 : (b.t0 : ℝ) ≤ 100000 * t
  t1 : 100000 * t ≤ b.t1
  u0 : (b.u0 : ℝ) ≤ 100000 * u
  u1 : 100000 * u ≤ b.u1
  w0 : (b.w0 : ℝ) ≤ 100000 * w
  w1 : 100000 * w ≤ b.w1

theorem linOk_sound {b : Bx} {c0 c1 c2 c3 : ℤ} (h : linOk b c0 c1 c2 c3 = true) {t u w : ℝ} (m : b.Mem t u w) :
    0 ≤ c0 + c1 * t + c2 * u + c3 * w := by
  simp only [linOk, decide_eq_true_eq] at h
  generalize -(c2 * 100000) / (b.u0 + b.u1) = l at h
  have h : (0 : ℝ) ≤ (linAt b c0 c1 c2 c3 l : ℤ) := by exact_mod_cast h
  simp only [linAt] at h
  push_cast at h
  have a := mn3_le (c := c1) (l := l) m.t0 m.t1
  have b' := mn3_le (c := c2) (l := l) m.u0 m.u1
  have c := mn3_le (c := c3) (l := l) m.w0 m.w1
  have o : 20000000000 * (l : ℝ) * (t^2 + u^2 + w^2) = 20000000000 * l * 1 := by rw [m.one]
  linarith

/-! ### Rational points -/

theorem pw_eq (m : ℤ) (n : ℕ) : (pw m n : ℝ) = (m : ℝ)^n := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [pw, Int.cast_mul, ih, pow_succ, mul_comm]

theorem evh_eq (s : ℤ) {m : ℤ} (m0 : (m : ℝ) ≠ 0) (L : Poly) : (evh s m L : ℝ) = (m : ℝ)^L.length * ev L (s / m) := by
  induction L with
  | nil => simp [evh]
  | cons c l ih =>
    simp only [evh, List.length_cons, ev_cons]
    push_cast
    rw [pw_eq, ih]
    field_simp
    ring

theorem flr_le (c : ℤ) (L : Poly) (s : ℤ) {m d : ℤ} (m0 : (0 : ℝ) < m) (d0 : (0 : ℝ) < d) :
    (flr c L s m d : ℝ) ≤ 1000000000 * (c * ev L (s / m) / d) := by
  have p : (0 : ℝ) < (d * pw m L.length : ℤ) := by push_cast; rw [pw_eq]; positivity
  have h : (flr c L s m d : ℝ) * (d * pw m L.length : ℤ) ≤ (1000000000 * (c * evh s m L) : ℤ) := by
    exact_mod_cast Int.ediv_mul_le (1000000000 * (c * evh s m L)) (by exact_mod_cast p.ne')
  rw [← le_div_iff₀ p] at h
  refine h.trans_eq ?_
  push_cast
  rw [pw_eq, evh_eq s m0.ne']
  field_simp

theorem ev_lin1 (c : List ℤ) (h : c.length ≤ 22) (x : ℝ) : ev (der (lin c leg)) x = 2097152 * serD 1 c x := by
  have a := ev_der (lin c leg) x
  have e : ev (lin c leg) = fun x => 2097152 * serD 0 c x := funext fun x => by rw [ev_lin c h, ser_eq]
  rw [e] at a
  refine a.unique ?_
  simp only [serD, mul_sum]
  exact HasDerivAt.fun_sum fun l _ => ((D_deriv_all l 0 x).const_mul _).const_mul _

theorem ev_lin2 (c : List ℤ) (h : c.length ≤ 22) (x : ℝ) : ev (der (der (lin c leg))) x = 2097152 * serD 2 c x := by
  have a := ev_der (der (lin c leg)) x
  have e : ev (der (lin c leg)) = fun x => 2097152 * serD 1 c x := funext (ev_lin1 c h)
  rw [e] at a
  refine a.unique ?_
  simp only [serD, mul_sum]
  exact HasDerivAt.fun_sum fun l _ => ((D_deriv_all l 1 x).const_mul _).const_mul _

theorem serD_tab0 (k : ℕ) (f : ℕ → ℤ) (h : f 0 = 0) (t : ℝ) : serD k (tab 16 f) t = ∑ l ∈ Icc 1 15, (f l : ℝ) * Zonal.D l k t := by
  rw [serD, tab_length, sum_range_succ', sum_Icc_shift, tab_getD (by norm_num), h]
  simp only [Int.cast_zero, zero_mul, add_zero]
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]

/-! ### Real forms -/

variable (D : Da)

def Da.r (l : ℕ) : ℝ := (D.rho.getD l 0 : ℝ) / D.R
def Da.c (b : List ℤ) (l : ℕ) : ℝ := (b.getD l 0 : ℝ) / D.S
def Da.bI (l : ℕ) : ℕ → ℝ
  | 0 => D.c D.I.b0 l
  | 1 => D.c D.I.b1 l
  | 2 => D.c D.I.b2 l
  | _ => 0
def Da.bJ (l : ℕ) : ℕ → ℝ
  | 0 => D.c D.J.b0 l
  | 1 => D.c D.J.b1 l
  | _ => 0
/-- The coefficients of the shift of a plane. -/
def Da.g (p : Pl) (l : ℕ) : ℝ := (gI D p l : ℝ) / (p.M * D.S)

/-- The product of a plane with the mark `J`. -/
def Da.hJ (p : Pl) (q t : ℝ) : ℝ :=
  -∑ l ∈ Icc 1 15, D.r l * (D.g p l * (D.bJ l 0 * Zonal.D l 0 q + D.bJ l 1 * (p.S / p.M - t * q) * Zonal.D l 1 q))
def Da.hI (p : Pl) : ℝ := -∑ l ∈ Icc 1 15, D.r l * (D.g p l * mF (D.bI l) l 1 (p.S / p.M) (p.A / p.M))
def Da.hP (p p' : Pl) : ℝ :=
  -∑ l ∈ Icc 1 15, D.r l * (D.g p l * D.g p' l * Zonal.P l ((p.S * p'.S + p.A * p'.A + p.B * p'.B) / (p.M * p'.M)))
def Da.pair (t u : ℝ) : ℝ :=
  ∑ l ∈ Icc 1 15, D.r l * (D.bJ l 0 * mF (D.bI l) l 1 t u + D.bJ l 1 * (mFt (D.bI l) l 1 t u * (1-t^2) + mFu (D.bI l) l t u * (-(t*u))))
def Da.jj : ℝ := ∑ l ∈ Icc 1 15, D.r l * ((D.bJ l 1)^2 * Zonal.D l 1 1)

structure Da.Ok : Prop where
  X : D.X = 2 * D.H
  R : (0 : ℝ) < D.R
  S : (0 : ℝ) < D.S
  r0 : D.rho.getD 0 0 = 0

variable {D}

theorem Da.Ok.D0 (o : D.Ok) : (0 : ℝ) < D.D₀ := by
  have := o.R; have := o.S; simp only [Da.D₀]; push_cast; positivity

theorem serD_cf (o : D.Ok) (p : Pl) (b : List ℤ) (k : ℕ) (t : ℝ) :
    serD k (cfI D p b) t = ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * b.getD l 0) : ℝ) * Zonal.D l k t := by
  rw [cfI, serD_tab0 k _ (by rw [o.r0, zero_mul])]
  exact sum_congr rfl fun l _ => by push_cast; rfl

theorem cf_length (p : Pl) (b : List ℤ) : (cfI D p b).length ≤ 22 := by rw [cfI, tab_length]; norm_num

/-! ### Planes -/

theorem plane_at (o : D.Ok) {p : Pl} (M0 : (0 : ℝ) < p.M) (τ : ℤ) {x q t : ℝ} (hq : q = 1 - x^2/2) (ht : (τ : ℝ) = 100000 * t) :
    planeO (at' x) D p τ = 879609302220800000000000000000000 * (D.D₀ * p.M^2) *
      (D.hJ p q t - (p.α + p.β * (p.M * q) / 1000000 + p.γ * t) / 1000000000) := by
  have R0 := o.R; have S0 := o.S
  have e : planeO (at' x) D p τ = ((-1000000000000000 : ℤ) : ℝ) * (((200000 * p.M : ℤ) : ℝ) * linO (at' x) (cfI D p D.J.b0) (rads 0) +
      ev [200000 * p.S - 2 * (p.M * τ), 0, p.M * τ] x * linO (at' x) (cfI D p D.J.b1) (rads 1)) +
      ((-(4398046511104 * (D.D₀ * (p.M * p.M))) : ℤ) : ℝ) *
        ev [200000000000 * p.α + 2000000 * (p.γ * τ) + 200000 * (p.β * p.M), 0, -(100000 * (p.β * p.M))] x := rfl
  rw [e, lin_rad 0 (by norm_num) _ (cf_length _ _), lin_rad 1 (by norm_num) _ (cf_length _ _), ← hq, serD_cf o, serD_cf o]
  have j : D.hJ p q t = -((∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * D.J.b0.getD l 0) : ℝ) * Zonal.D l 0 q) +
      (p.S / p.M - t * q) * ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * D.J.b1.getD l 0) : ℝ) * Zonal.D l 1 q) / (D.D₀ * p.M) := by
    rw [Da.hJ, mul_sum, ← sum_add_distrib, neg_div, sum_div]
    refine congrArg _ (sum_congr rfl fun l _ => ?_)
    simp only [Da.r, Da.g, Da.bJ, Da.c, Da.D₀]; push_cast; field_simp
  rw [j]
  generalize ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * D.J.b0.getD l 0) : ℝ) * Zonal.D l 0 q = Z0
  generalize ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (gI D p l * D.J.b1.getD l 0) : ℝ) * Zonal.D l 1 q = Z1
  have xx : x^2 = 2 - 2 * q := by rw [hq]; ring
  have D0 := o.D0
  simp only [ev_cons, ev_nil]
  push_cast
  rw [ht]
  have e2 : ∀ a b c : ℝ, a + x * (b + x * (c + x * 0)) = a + x * b + c * x^2 := fun a b c => by ring
  simp only [e2, xx]
  field_simp
  ring

theorem affine_pos {a b x y z : ℝ} (h0 : 0 < a + b * x) (h1 : 0 < a + b * y) (h2 : x ≤ z) (h3 : z ≤ y) : 0 < a + b * z := by
  rcases le_total 0 b with h | h
  · have := mul_le_mul_of_nonneg_left h2 h; linarith
  · have := mul_le_mul_of_nonpos_left h3 h; linarith

theorem plane_sound (o : D.Ok) {b : Bx} {p : Pl} (h : plOk D b p = true) (M0 : (0 : ℝ) < p.M) {x q t : ℝ} (hq : q = 1 - x^2/2)
    (x0 : (p.x0 : ℝ) ≤ 1000 * x) (x1 : 1000 * x ≤ p.x1) (t0 : (b.t0 : ℝ) ≤ 100000 * t) (t1 : 100000 * t ≤ b.t1) :
    (p.α + p.β * (p.M * q) / 1000000 + p.γ * t) / 1000000000 < D.hJ p q t := by
  simp only [plOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, ⟨a, ea⟩, c, ec⟩ := h
  have rel : ∀ τ, Rel D.X (planeO (pk D.X) D p τ) fun x => planeO (at' x) D p τ := fun τ =>
    (((((Rel.lin D.X _ _).smul _).add ((Rel.of D.X _).mul (Rel.lin D.X _ _))).smul _).add ((Rel.of D.X _).smul _))
  have A := (rel _).posOn o.X (by norm_num) a (x := x) (by push_cast; linarith) (by rw [ea]; push_cast; linarith)
  have C := (rel _).posOn o.X (by norm_num) c (x := x) (by push_cast; linarith) (by rw [ec]; push_cast; linarith)
  rw [plane_at o M0 _ hq (t := b.t0 / 100000) (by ring)] at A
  rw [plane_at o M0 _ hq (t := b.t1 / 100000) (by ring)] at C
  have pos : 0 < 879609302220800000000000000000000 * ((D.D₀ : ℝ) * p.M^2) := by have := o.D0; positivity
  have A := pos_of_mul_pos_right A pos.le
  have C := pos_of_mul_pos_right C pos.le
  obtain ⟨u, v, uv⟩ : ∃ u v : ℝ, ∀ t, D.hJ p q t - (p.α + p.β * (p.M * q) / 1000000 + p.γ * t) / 1000000000 = u + v * t := by
    refine ⟨-(∑ l ∈ Icc 1 15, D.r l * (D.g p l * (D.bJ l 0 * Zonal.D l 0 q + D.bJ l 1 * (p.S / p.M) * Zonal.D l 1 q))) -
        (p.α + p.β * (p.M * q) / 1000000) / 1000000000,
      (∑ l ∈ Icc 1 15, D.r l * (D.g p l * (D.bJ l 1 * q * Zonal.D l 1 q))) - p.γ / 1000000000, fun t => ?_⟩
    have : D.hJ p q t = -(∑ l ∈ Icc 1 15, D.r l * (D.g p l * (D.bJ l 0 * Zonal.D l 0 q + D.bJ l 1 * (p.S / p.M) * Zonal.D l 1 q))) +
        (∑ l ∈ Icc 1 15, D.r l * (D.g p l * (D.bJ l 1 * q * Zonal.D l 1 q))) * t := by
      rw [Da.hJ, sum_mul, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [this]; ring
  rw [uv] at A C
  have := affine_pos A C (z := t) (by linarith) (by linarith)
  rw [← uv] at this
  linarith

end T21.Long
