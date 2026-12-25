import T21.TwoInVal

/-! The soundness of `Inn.dataOk`. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

variable {E : Inn}

theorem ok_of (g : E.D.Good) (h : E.dataOk = true) : E.Ok := by
  simp only [Inn.dataOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2, h3, h4, _⟩, _⟩, _⟩ := h
  exact ⟨g.r0, by exact_mod_cast h1, g.R0, g.P0, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4, g.len⟩

theorem data_pay (g : E.D.Good) (h : E.dataOk = true) : ∀ n ∈ Icc 1 15, 0 ≤ coefs E.D.P E.D.m n ∧ 1 ≤ coefs E.D.P E.D.m n * rhoR E.D n := by
  intro n hn
  simp only [Inn.dataOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hn := mem_Icc.mp hn
  obtain ⟨a, b⟩ := (h.2.1 n (by omega)).resolve_left (by omega)
  have a : (0 : ℝ) < E.D.m.getD n 0 := by exact_mod_cast a
  have b : (E.D.P * E.D.R : ℝ) ≤ E.D.m.getD n 0 * E.D.rho.getD n 0 := by exact_mod_cast b
  refine ⟨div_nonneg a.le g.P0.le, ?_⟩
  rw [coefs, rhoR, div_mul_div_comm, le_div_iff₀ (mul_pos g.P0 g.R0), one_mul]
  exact b

theorem data_vel (h : E.dataOk = true) (t : ℝ) (t0 : 0.5 ≤ t) (t1 : t < 1) :
    0 ≤ E.V^2 * (1 - t^2) ∧ E.V^2 * (1 - t^2) ≤ 40000000000000000 := by
  simp only [Inn.dataOk, Bool.and_eq_true] at h
  refine ⟨mul_nonneg (sq_nonneg _) (by nlinarith), ?_⟩
  exact vel_bound h.1.2 (by push_cast; linarith)

theorem data_free (g : E.D.Good) (o : E.Ok) (h : E.dataOk = true) (r t : ℝ) (r0 : 0.6 ≤ r) (r2 : r ≤ 2) (ht : t = 1 - r^2/2) :
    E.zLr ≤ r⁻¹ + ∑ n ∈ Icc 1 15, E.el n * P n t := by
  simp only [Inn.dataOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, _, _, _, ⟨h1, h2⟩, _⟩ := h
  have s := resid_sound g.hX (by exact_mod_cast o.S0) (by rw [Inn.restI, tab_length]; norm_num) (by norm_num) h1 (r := r) (by linarith)
    (by push_cast; linarith) (by rw [h2]; push_cast; linarith)
  have e : serD 0 E.restI (1 - r^2/2) / E.D.S = E.zLr - ∑ n ∈ Icc 1 15, E.el n * P n t := by
    rw [Inn.restI, serD_tab, ← ht, add_div, sum_div, sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg₂ _ (by simp [Inn.zLr]) (sum_congr rfl fun n hn => ?_)
    have : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp only [this, if_false, Inn.el]; push_cast; ring
  rw [e] at s; linarith

theorem data_plane (g : E.D.Good) (o : E.Ok) (h : E.dataOk = true) (s y : ℝ) (y0 : -1 ≤ y) (ys : y ≤ s) (s1 : s ≤ 0.916) :
    -E.u 0 s ≤ ∑ n ∈ Icc 1 15, E.u n s * P n y := by
  simp only [Inn.dataOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, _, ⟨_, lf, lg⟩, _, _, ⟨h1, h2⟩, h3⟩ := h
  have a := (Rel.lin E.D.X E.f leg).posOn g.hX (by norm_num) h1 (x := y) (by push_cast; linarith) (by rw [h2]; push_cast; linarith)
  rw [lin_leg _ (by rw [lf]; norm_num)] at a
  have b := ev_zero h3 y
  rw [ev_sub, ev_mul, ev_lin _ (by rw [lf]; norm_num), ev_lin _ (by rw [lg]; norm_num), ser_eq, ser_eq] at b
  have c : y * serD 0 E.f y = serD 0 E.g y := by
    simp only [ev_cons, ev_nil] at b; push_cast at b; linarith
  have q : 0 ≤ (s - y) * serD 0 E.f y := mul_nonneg (by linarith) (by linarith)
  have T0 := o.T0
  have e : ∑ n ∈ Icc 1 15, E.u n s * P n y = (s - y) * serD 0 E.f y / E.T - E.u 0 s := by
    have : (s - y) * serD 0 E.f y = s * serD 0 E.f y - serD 0 E.g y := by rw [← c]; ring
    rw [this, serD_16 lf, serD_16 lg, Inn.u]
    simp only [mul_add, mul_sum]
    have : ∑ n ∈ Icc 1 15, E.u n s * P n y = (∑ n ∈ Icc 1 15, s * ((E.f.getD n 0 : ℝ) * P n y) - ∑ n ∈ Icc 1 15, (E.g.getD n 0 : ℝ) * P n y) / E.T := by
      rw [← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun n _ => ?_
      rw [Inn.u]; ring
    rw [this]; ring
  rw [e]
  have := div_nonneg q T0.le
  linarith

end T21.Two
