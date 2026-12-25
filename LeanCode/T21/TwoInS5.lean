import T21.TwoInVal

/-! The soundness of `Inn.gOk`: an incidence of a plane and a corner. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

variable {E : Inn}

theorem one_ok (g : E.D.Good) (o : E.Ok) (cp : 0 < E.c) {a a' b b' : ℤ} {c : InCell} (h : E.gOk a a' b b' c = true) {s t : ℝ}
    (x0 : 0 ≤ c.x₀) (hs : 0.78 ≤ s) (s1 : s < 0.916) (t0 : (a : ℝ) ≤ 1000 * t) (t1 : 1000 * t < a') (h0 : 0.5 ≤ t) (h1 : t < 0.82) (e1 : 2 * s^2 ≤ 1 + t) :
    0 ≤ E.baseR / 6 + E.phiR + E.chiR s t + E.psiR s / 2 + E.oppR t / 2 + E.tauR t + E.cR * (2 * xinc s t - 1) -
      ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t s s) - 17 / 2 * E.u 0 s - (∑ n ∈ Icc 1 15, rhoR E.D n * E.u n s^2) / 4 -
      (∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n s * P n s)) / 2 := by
  simp only [Inn.gOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨w0, w1⟩, l1, l2⟩, G, Y⟩ := h
  have x0 : (0 : ℝ) ≤ c.x₀ := by exact_mod_cast x0
  have w0 : (0 : ℝ) ≤ 2000000 - c.x₀ * c.x₀ := by exact_mod_cast w0
  have hi : (c.x₀ : ℝ) * c.x₀ ≤ 2000000 - 2000000 * s := by
    rcases w1 with q | q
    · have q : (1832000 : ℝ) ≤ 2000000 - c.x₀ * c.x₀ := by exact_mod_cast q
      linarith
    · have q : (2000000000 * (1000 + a') : ℝ) ≤ (2000000 - c.x₀ * c.x₀) * (2000000 - c.x₀ * c.x₀) := by exact_mod_cast q
      have : 2000000 * s ≤ 2000000 - c.x₀ * c.x₀ := le_of_sq_le_sq (by nlinarith only [q, t1, e1]) w0
      linarith
  obtain ⟨r, hr, r0, r1⟩ := chord_of (x := s) (x₁ := 664) x0 (by norm_num) hi (by push_cast; linarith)
  have G := (box_sound g.hX G t0 t1 (B := 0) (by norm_num) (by norm_num) r0 (by rw [l1]; exact r1)).trans_le (gE_val o hr)
  have Y := box_sound g.hX2 Y t0 t1 (B := 0) (by norm_num) (by norm_num) r0 (by rw [l2]; exact r1)
  rw [yE_val hr] at Y
  have K0 := o.K0
  have G := pos_of_mul_pos_right G (by positivity)
  have cp : (0 : ℝ) < E.c := by exact_mod_cast cp
  have ps : 0 < 1 - s^2 := by nlinarith only [hs, s1]
  have pt : 0 < 1 - t^2 := by nlinarith only [h0, h1]
  have q : 0 < √(1 - s^2) * √(1 - t^2) := mul_pos (Real.sqrt_pos.mpr ps) (Real.sqrt_pos.mpr pt)
  have q2 : (√(1 - s^2) * √(1 - t^2))^2 = (1 - s^2) * (1 - t^2) := by rw [mul_pow, Real.sq_sqrt ps.le, Real.sq_sqrt pt.le]
  generalize Ex.ev2 E.y (1000 * s) (1000 * t) = y at *
  have y1 : y * (√(1 - s^2) * √(1 - t^2)) ≤ 2 * E.c * (s * (1 - t)) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
    rw [mul_pow, q2]
    have := mul_pos Y (by linarith : 0 < 1 - t)
    linarith
  have y2 : y / E.K ≤ E.cR * (2 * xinc s t) := by
    rw [Inn.cR, xinc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right K0]
    rw [show (E.c : ℝ) * (2 * (s * (1 - t) / (√(1 - s^2) * √(1 - t^2)))) = 2 * E.c * (s * (1 - t)) / (√(1 - s^2) * √(1 - t^2)) by ring,
      le_div_iff₀ q]
    exact y1
  linarith

end T21.Two
