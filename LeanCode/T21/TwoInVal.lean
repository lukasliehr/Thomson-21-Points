import T21.TwoInEx

/-! The values of the expressions of `TwoIn.lean`. -/
noncomputable section
namespace T21.Two
open Finset Zonal

namespace Ex
variable {A' B' r : ℝ}
theorem val_of (p : Poly) : (of p).val A' B' r = ev p r := rfl
theorem val_plus (x y : Ex) : (plus x y).val A' B' r = x.val A' B' r + y.val A' B' r := rfl
theorem val_times (x y : Ex) : (times x y).val A' B' r = x.val A' B' r * y.val A' B' r := rfl
theorem val_scal (c : ℤ) (x : Ex) : (scal c x).val A' B' r = c * x.val A' B' r := rfl
theorem val_A : A.val A' B' r = A' := rfl
theorem val_B : B.val A' B' r = B' := rfl
theorem val_eR : eR.val A' B' r = 2 * (1 - r^2/2) := by simp only [eR, val_of, ev_cons, ev_nil]; push_cast; ring
theorem val_sR : sR.val A' B' r = 1000 * (1 - r^2/2) := by simp only [sR, val_of, ev_cons, ev_nil]; push_cast; ring
end Ex

/-- The basic facts about the data. -/
structure Inn.Ok (E : Inn) : Prop where
  r0 : E.D.rho.getD 0 0 = 0
  T0 : (0 : ℝ) < E.T
  R0 : (0 : ℝ) < E.D.R
  P0 : (0 : ℝ) < E.D.P
  ST : (E.D.S : ℝ) = 1000 * E.T
  qP : (E.qP : ℝ) * E.D.P = E.D.D₀
  q6 : (E.q6 : ℝ) * 1000000 = E.D.D₀
  len : E.D.m.length = 16

variable {E : Inn} (o : E.Ok) {a b η : Ex} {A B r s t h : ℝ}
include o

theorem Inn.Ok.S0 : (0 : ℝ) < E.D.S := by rw [o.ST]; linarith [o.T0]
theorem Inn.Ok.D0 : (E.D.D₀ : ℝ) = E.D.R * (1000 * E.T * (1000 * E.T)) := by rw [Four.D₀]; push_cast; rw [o.ST]
theorem Inn.Ok.K0 : (0 : ℝ) < E.K := by
  rw [Inn.K]; push_cast; rw [o.D0]; have := o.T0; have := o.R0; positivity
theorem Inn.Ok.Ke : (E.K : ℝ) = 4398046511104 * (E.D.R * (1000 * E.T * (1000 * E.T))) := by rw [Inn.K]; push_cast; rw [o.D0]

theorem ser_fcof {k : ℕ} (hk : k ≤ 2) (f g : List ℤ) :
    (Ex.ser k (fcof E.D f g)).val A B r =
      ∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (f.getD n 0 * g.getD n 0) : ℝ) * Zonal.D n k (1 - r^2/2)) := by
  rw [Ex.val_ser hk (fcof_length _ _ _), serD_fcof E.D k f g o.r0, mul_sum]

theorem nPE_val (ha : a.val A B r = 1000 * s) (hb : b.val A B r = 1000 * t) (hη : η.val A B r = 2 * h) (hh : h = 1 - r^2/2) :
    (nPE E a b η).val A B r = E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t h s) := by
  have T0 := o.T0
  have R0 := o.R0
  simp only [nPE, linE, Ex.k4, Ex.n6, Ex.val_plus, Ex.val_minus, Ex.val_times, Ex.val_scal, Ex.val_of, ha, hb, hη,
    ser_fcof o (k := 0) (by norm_num), ser_fcof o (k := 1) (by norm_num), ser_fcof o (k := 2) (by norm_num), ← hh, ev_cons, ev_nil]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [rhoR, Inn.u, Inn.cp, mF, bR, Inn.V, Inn.W, o.Ke, o.ST]
  push_cast
  field_simp
  ring

theorem npE_val {m₁ m₂ : ℤ} (hh : h = 1 - r^2/2) :
    (npE E m₁ m₂ Ex.A Ex.B).val (1000 * s) (1000 * t) r = -(E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t h s)) -
      ev E.psi (1000 * s) - ev E.psi' (1000 * t) - m₁ * (1000000000000 * ((1 - s^2) * (1 - t^2) - (s * t - h)^2)) -
      m₂ * (10000000000000000 * ((s * t - h)^2 - 0.8649 * ((1 - s^2) * (1 - t^2)))) := by
  have e := nPE_val o (a := Ex.A) (b := Ex.B) (η := Ex.eR) (A := 1000 * s) (B := 1000 * t) (r := r) (s := s) (t := t) (h := h) rfl rfl
    (by rw [Ex.val_eR, hh]) hh
  simp only [npE, Ex.n6, Ex.val_plus, Ex.val_minus, Ex.val_opp, Ex.val_times, Ex.val_scal, Ex.val_of, Ex.val_pol, Ex.val_A, Ex.val_B,
    Ex.val_eR, e, ← hh, ev_cons, ev_nil]
  push_cast
  ring

theorem nnE_val {m₁ : ℤ} {s' k μ : ℝ} (hk : k = 1 - r^2/2) (hμ : (s * s' - μ * k)^2 = (μ - s^2) * (μ - s'^2)) (μ0 : 0 < μ) :
    (nnE E m₁ Ex.A Ex.B).val (1000 * s) (1000 * s') r = 500 * (1 - k^2) *
      (-(E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.u n s' * P n k)) - (ev E.chi0 (1000 * s) + 2000 * μ * ev E.chi1 (1000 * s)) -
        (ev E.chi0 (1000 * s') + 2000 * μ * ev E.chi1 (1000 * s'))) - m₁ * (4000000 * ((1 - k^2) * (0.91 - μ))) := by
  have T0 := o.T0
  have R0 := o.R0
  have w : s^2 + s'^2 - 2 * (s * s') * k = μ * (1 - k^2) := by
    have : μ * (s^2 + s'^2 - 2 * (s * s') * k) = μ * (μ * (1 - k^2)) := by linarith
    exact mul_left_cancel₀ μ0.ne' this
  have we : (wE Ex.A Ex.B).val (1000 * s) (1000 * s') r = 1000000 * (μ * (1 - k^2)) := by
    simp only [wE, Ex.val_plus, Ex.val_minus, Ex.val_times, Ex.val_A, Ex.val_B, Ex.val_eR, ← hk, ← w]; ring
  have N : 1000 * s * (1000 * s') * ∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.f.getD n 0 * E.f.getD n 0) : ℝ) * Zonal.D n 0 k) +
      (1000000 * ∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.g.getD n 0 * E.g.getD n 0) : ℝ) * Zonal.D n 0 k) -
      1000 * ((1000 * s + 1000 * s') * ∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.f.getD n 0 * E.g.getD n 0) : ℝ) * Zonal.D n 0 k))) =
      E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.u n s' * P n k) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [rhoR, Inn.u, o.Ke, P]
    field_simp
    ring
  simp only [nnE, Ex.k4, Ex.val_plus, Ex.val_minus, Ex.val_opp, Ex.val_times, Ex.val_scal, Ex.val_of, Ex.val_pol, we, Ex.val_A, Ex.val_B,
    Ex.val_eR, ser_fcof o (k := 0) (by norm_num), ← hk, ev_cons, ev_nil]
  push_cast
  rw [N]
  ring

theorem hsum_val {k : ℕ} (hk : k ≤ 2) (g : List ℤ) :
    (hsum E k g : ℝ) = ∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (g.getD n 0 * g.getD n 0) : ℝ) * Zonal.D n k 1) := by
  rw [hsum, sumI_tab, o.r0, Ex.radT_eq k hk]
  simp only [zero_mul, Int.cast_zero, zero_add]
  refine sum_congr rfl fun n hn => ?_
  have := rad_one k (by omega) n (by have := (mem_Icc.mp hn).2; omega)
  push_cast
  rw [← this]; ring

theorem sumI_fcof (f g : List ℤ) : (sumI (fcof E.D f g) : ℝ) = ∑ n ∈ Icc 1 15, (E.D.rho.getD n 0 * (f.getD n 0 * g.getD n 0) : ℝ) := by
  rw [fcof, sumI_tab, o.r0]
  simp

theorem tlE_val (hr : r ≠ 0) (ht : t = 1 - r^2/2) :
    (tlE E Ex.sR).val A B r = 4 * E.K * r * ((r⁻¹ + E.κ * (E.V * (1 - t^2) * r⁻¹^3) -
        ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n t t 1)) / 2 - (∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n t) / 4 -
      ev E.tau (1000 * t) / E.K) := by
  have T0 := o.T0
  have R0 := o.R0
  have K0 := o.K0
  have hq : 4 * r^2 - r^4 = 4 * (1 - t^2) := by rw [ht]; ring
  have S1 : (∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.l0.getD n 0 * E.D.b0.getD n 0) : ℝ) * Zonal.D n 0 t)) +
      E.V * (1 - t^2) * ((∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.l0.getD n 0 * E.D.b1.getD n 0) : ℝ) * Zonal.D n 1 t)) +
        E.V * (1 - t^2) * ∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.l0.getD n 0 * E.D.b2.getD n 0) : ℝ) * Zonal.D n 2 t)) =
      E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n t t 1) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [rhoR, Inn.el, Inn.cp, mF, bR, o.Ke, o.ST]
    field_simp
    ring
  have S2 : (hsum E 0 E.D.b0 : ℝ) + E.V^2 * (1 - t^2) * hsum E 1 E.D.b1 + 4 * (E.V^2 * (1 - t^2))^2 * hsum E 2 E.D.b2 =
      E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n t := by
    rw [hsum_val o (by norm_num), hsum_val o (by norm_num), hsum_val o (by norm_num)]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [rhoR, Inn.cost, mK, mF, mFt, mFu, mFtt, mFtu, bR, o.Ke, o.ST]
    field_simp
    ring
  have v : (E.v4 : ℝ) = E.V / 4 := by rw [Inn.v4, Inn.V]; push_cast; ring
  have kd : E.κ * E.K = 4398046511104 * E.D.c := by
    have D0 : (0 : ℝ) < E.D.D₀ := by rw [o.D0]; positivity
    rw [Inn.κ, Inn.K]; push_cast; field_simp
  simp only [tlE, Ex.val_plus, Ex.val_times, Ex.val_scal, Ex.val_of, Ex.val_pol, Ex.val_sR, ← ht,
    ser_fcof o (k := 0) (by norm_num), ser_fcof o (k := 1) (by norm_num), ser_fcof o (k := 2) (by norm_num), ev_cons, ev_nil]
  push_cast
  rw [v]
  have e1 : (0 : ℝ) + r * (0 + r * (4 * (E.V / 4) + r * (0 + r * (-(E.V / 4) + r * 0)))) = E.V * (1 - t^2) := by
    linear_combination (E.V / 4) * hq
  have e2 : (0 : ℝ) + r * (0 + r * (4 + r * (0 + r * (-1 + r * 0)))) = 4 * (1 - t^2) := by linear_combination hq
  rw [e1, e2, S1]
  have e3 : (hsum E 0 E.D.b0 : ℝ) + r * 0 + (4 * (E.V / 4 * (E.V / 4)) * hsum E 1 E.D.b1 * (4 * (1 - t^2)) +
      (64 * (E.V / 4 * (E.V / 4)) * (E.V / 4 * (E.V / 4)) * hsum E 2 E.D.b2 * (4 * (1 - t^2) * (4 * (1 - t^2))) + 4 * ev E.tau (1000 * t))) =
      E.K * (∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n t) + 4 * ev E.tau (1000 * t) := by rw [← S2]; ring
  rw [e3]
  generalize ∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n t = C
  generalize ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n t t 1) = C'
  generalize ev E.tau (1000 * t) = τ
  have e4 : 4 * (E.K : ℝ) * r * ((r⁻¹ + E.κ * (E.V * (1 - t^2) * r⁻¹^3) - C') / 2 - C / 4 - τ / E.K) =
      2 * E.K + 2 * (E.κ * E.K) * E.V * ((1 - t^2) / r^2) - r * (2 * (E.K * C') + E.K * C + 4 * τ) := by field_simp; ring
  have e5 : (1 - t^2) / r^2 = (4 - r^2) / 4 := by rw [div_eq_iff (pow_ne_zero 2 hr)]; linear_combination (-1/4 : ℝ) * hq
  rw [e4, e5, kd]
  ring

theorem base_val : (base12 E : ℝ) ≤ 2 * E.K * E.baseR := by
  have T0 := o.T0
  have R0 := o.R0
  have P0 := o.P0
  have s : ∑ l ∈ range (15+1), coefs E.D.P E.D.m l = (sumI E.D.m : ℝ) / E.D.P := by rw [sumI_16 o.len, sum_div]; rfl
  have L : (sumI (fcof E.D E.l0 E.l0) : ℝ) = E.D.D₀ * ∑ n ∈ Icc 1 15, rhoR E.D n * E.el n^2 := by
    rw [sumI_fcof o, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [rhoR, Inn.el, o.D0, o.ST]
    field_simp
  have D0 : (0 : ℝ) < E.D.D₀ := by rw [o.D0]; positivity
  have K : (E.K : ℝ) = 4398046511104 * E.D.D₀ := by rw [Inn.K]; push_cast; ring
  have a1 : (E.qP : ℝ) = E.D.D₀ / E.D.P := by rw [eq_div_iff P0.ne']; exact o.qP
  have a2 : (E.q6 : ℝ) = E.D.D₀ / 1000000 := by rw [eq_div_iff (by norm_num)]; exact o.q6
  have a3 : (E.D.R : ℝ) * E.D.S * E.zL = E.D.D₀ * E.zLr := by
    rw [Inn.zLr, o.D0, o.ST]; field_simp
  have a4 : (E.D.mu : ℝ) = E.D.D₀ * E.zCr := by rw [Inn.zCr]; field_simp
  rw [base12, Inn.baseR, s, K, coefs, U]
  push_cast
  rw [a1, a2, a3, a4, L]
  have : (0 : ℝ) ≤ E.D.D₀ * (335283245 / 1000000 - 2 * 167.6416224) := mul_nonneg D0.le (by norm_num)
  generalize ∑ n ∈ Icc 1 15, rhoR E.D n * E.el n^2 = C
  have e : 2 * (4398046511104 * (E.D.D₀ : ℝ)) * (289 / 2 * ((E.D.m.getD 0 0 : ℝ) / E.D.P) - 17 / 2 * ((sumI E.D.m : ℝ) / E.D.P) + 17 * E.zLr +
      51 * E.zCr - C / 2 - 167.6416224) - 4398046511104 * (E.D.D₀ / E.D.P * (289 * (E.D.m.getD 0 0 : ℝ) - 17 * (sumI E.D.m : ℝ)) -
        335283245 * (E.D.D₀ / 1000000) + 34 * (E.D.D₀ * E.zLr) + 102 * (E.D.D₀ * E.zCr) - E.D.D₀ * C) =
      4398046511104 * (E.D.D₀ * (335283245 / 1000000 - 2 * 167.6416224)) := by ring
  linarith

theorem gE_val {s t : ℝ} (hs : s = 1 - r^2/2) :
    (gE E Ex.sR Ex.A).val (1000 * t) B r ≤ 12 * E.K * (E.baseR / 6 + E.phiR + E.chiR s t + E.psiR s / 2 + E.oppR t / 2 + E.tauR t +
        Ex.ev2 E.y (1000 * s) (1000 * t) / E.K - E.cR -
      ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t s s) - 17 / 2 * E.u 0 s - (∑ n ∈ Icc 1 15, rhoR E.D n * E.u n s^2) / 4 -
      (∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n s * P n s)) / 2) := by
  have T0 := o.T0
  have R0 := o.R0
  have K0 := o.K0
  have e := nPE_val o (a := Ex.sR) (b := Ex.A) (η := Ex.eR) (A := 1000 * t) (B := B) (r := r) (s := s) (t := t) (h := s)
    (by rw [Ex.val_sR, hs]) rfl (by rw [Ex.val_eR, hs]) hs
  have S1 : 1000 * s * (∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.l0.getD n 0 * E.f.getD n 0) : ℝ) * Zonal.D n 0 s)) -
      1000 * (∑ n ∈ Icc 1 15, 4398046511104 * ((E.D.rho.getD n 0 * (E.l0.getD n 0 * E.g.getD n 0) : ℝ) * Zonal.D n 0 s)) =
      E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n s * P n s) := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [rhoR, Inn.el, Inn.u, o.Ke, o.ST, P]
    field_simp
  have S2 : 4398046511104 * ((sumI (fcof E.D E.f E.f) : ℝ) * (1000 * s * (1000 * s)) - (2000 * (sumI (fcof E.D E.f E.g) : ℝ) * (1000 * s) -
      1000000 * (sumI (fcof E.D E.g E.g) : ℝ))) = E.K * ∑ n ∈ Icc 1 15, rhoR E.D n * E.u n s^2 := by
    simp only [sumI_fcof o, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [rhoR, Inn.u, o.Ke]
    field_simp
    ring
  have S3 : 4398046511104 * ((E.D.R : ℝ) * E.D.S) * ((E.f.getD 0 0 : ℝ) * (1000 * s) - 1000 * (E.g.getD 0 0 : ℝ)) = E.K * E.u 0 s := by
    rw [Inn.u, o.Ke, o.ST]; field_simp
  have b := base_val o
  simp only [gE, Ex.val_plus, Ex.val_minus, Ex.val_times, Ex.val_scal, Ex.val_of, Ex.val_pol, Ex.val_pol2, Ex.val_A, Ex.val_sR, ← hs,
    e, ser_fcof o (k := 0) (by norm_num), ev_cons, ev_nil]
  push_cast
  have f1 : (E.phi : ℝ) = E.K * E.phiR := by rw [Inn.phiR]; field_simp
  have f2 : (E.c : ℝ) = E.K * E.cR := by rw [Inn.cR]; field_simp
  have f3 : ev E.chi0 (1000 * s) + (1000 + 1000 * t) * ev E.chi1 (1000 * s) = E.K * E.chiR s t := by rw [Inn.chiR]; field_simp
  have f4 : ev E.psi (1000 * s) = E.K * E.psiR s := by rw [Inn.psiR]; field_simp
  have f5 : ev E.psi' (1000 * t) = E.K * E.oppR t := by rw [Inn.oppR]; field_simp
  have f6 : ev E.tau (1000 * t) = E.K * E.tauR t := by rw [Inn.tauR]; field_simp
  obtain ⟨Y, f7⟩ : ∃ Y, Ex.ev2 E.y (1000 * s) (1000 * t) = E.K * Y := ⟨Ex.ev2 E.y (1000 * s) (1000 * t) / E.K, by field_simp⟩
  rw [f7, f4, f5, f6, mul_div_cancel_left₀ _ K0.ne']
  simp only [mul_zero, add_zero]
  rw [f1, f2, f3, S1]
  generalize ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n s * P n s) = C1 at *
  generalize ∑ n ∈ Icc 1 15, rhoR E.D n * E.u n s^2 = C2 at *
  generalize ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t s s) = C3 at *
  linear_combination b + (-102 : ℝ) * S3 + (-3 : ℝ) * S2

omit o in
theorem yE_val {s t : ℝ} (hs : s = 1 - r^2/2) :
    (yE E Ex.sR Ex.A).val (1000 * t) B r = 1000000000 * (4 * (E.c : ℝ)^2 * (s^2 * (1 - t)) -
      Ex.ev2 E.y (1000 * s) (1000 * t)^2 * ((1 - s^2) * (1 + t))) := by
  simp only [yE, Ex.n6, Ex.val_plus, Ex.val_minus, Ex.val_times, Ex.val_scal, Ex.val_of, Ex.val_pol2, Ex.val_A, Ex.val_sR, ← hs, ev_cons, ev_nil]
  push_cast
  ring

end T21.Two
