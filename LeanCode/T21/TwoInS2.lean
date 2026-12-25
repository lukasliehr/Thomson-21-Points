import T21.TwoInVal

/-! The soundness of `Inn.lOk` (inner point and corner) and `Inn.cOk` (two corners). -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

variable {E : Inn}

theorem inner_ok (g : E.D.Good) (o : E.Ok) (h : E.lOk = true) (r t : ℝ) (r0 : 0 < r) (ht : t = 1 - r^2/2) (t0 : 0.5 ≤ t) (t1 : t < 0.82) :
    E.tauR t ≤ (r⁻¹ + E.κ * (E.V * (1 - t^2) * r⁻¹^3) - ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n t t 1)) / 2 -
      (∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n t) / 4 := by
  simp only [Inn.lOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : (1000 : ℝ) ≤ last 600 E.cutsT := by exact_mod_cast h.2
  have a := box_sound g.hX h.1 (A := 0) (B := 0) (r := r) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; nlinarith) (by nlinarith)
  rw [tlE_val o r0.ne' ht] at a
  have K0 := o.K0
  have := pos_of_mul_pos_right a (by positivity)
  rw [Inn.tauR]; linarith

theorem corners_ok (g : E.D.Good) (o : E.Ok) (h : E.cOk = true) {Y : Config} (hY : admissible Y) {l a b : Label} (ab : a ≠ b)
    (a0 : 0.5 ≤ ⟪Y l, Y a⟫) (a1 : ⟪Y l, Y a⟫ < 0.82) (b0 : 0.5 ≤ ⟪Y l, Y b⟫) (b1 : ⟪Y l, Y b⟫ < 0.82) (c0 : 0.6 ≤ ‖Y a - Y b‖)
    (c1 : ‖Y a - Y b‖ ≤ 1.252) : 2 * E.phiR ≤ mW E.D Y (Y l) (fun _ => E.D.ph) a b := by
  simp only [Inn.cOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := h
  have h1 : (1252 : ℝ) ≤ last 600 E.D.pair.cuts := by exact_mod_cast h1
  have L := pair_low (p := fun _ => E.D.ph) g (hY.2 l) hY ab (by nlinarith) (by nlinarith) h (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by linarith)
  refine le_trans ?_ L.le
  have D0 : (0 : ℝ) < E.D.D₀ := by rw [o.D0]; have := o.T0; have := o.R0; positivity
  have h5 : (2 * E.phi : ℝ) ≤ 4398046511104 * E.D.pair.α := by exact_mod_cast h5
  rw [lowR, h2, h3, h4, Inn.phiR, Inn.K, le_div_iff₀ D0]
  push_cast
  have : 2 * ((E.phi : ℝ) / (4398046511104 * E.D.D₀)) * E.D.D₀ = 2 * E.phi / 4398046511104 := by field_simp
  rw [this]
  linarith

end T21.Two
