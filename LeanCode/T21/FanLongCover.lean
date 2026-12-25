import T21.FanLongCell

/-! The cells of the certificate cover all positions of `Y_j`. -/
noncomputable section
namespace T21.Long
open Finset Two

variable {D : Da}

theorem box_mem {r0 r1 : ℤ} {b : Bx} (h : boxOk r0 r1 b = true) {t u w : ℝ} (one : t^2 + u^2 + w^2 = 1) (u0 : 0 < u)
    (t0 : (b.t0 : ℝ) ≤ 100000 * t) (t1 : 100000 * t ≤ b.t1) (w0 : (b.w0 : ℝ) ≤ 100000 * w) (w1 : 100000 * w ≤ b.w1) :
    b.Mem t u w ∧ 100000 * u < b.u1 := by
  simp only [boxOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a0, _, a2, a3, _, a5⟩, _, c0, c1⟩ := h
  have a0 : (0 : ℝ) ≤ b.t0 := by exact_mod_cast a0
  have a2 : (0 : ℝ) < b.u0 := by exact_mod_cast a2
  have a3 : (b.u0 : ℝ) < b.u1 := by exact_mod_cast a3
  have a5 : (b.w1 : ℝ) ≤ 0 := by exact_mod_cast a5
  have c0 : (b.u0 * b.u0 + b.t1 * b.t1 + b.w0 * b.w0 : ℝ) ≤ 10000000000 := by exact_mod_cast c0
  have c1 : (10000000000 : ℝ) < b.u1 * b.u1 + b.t0 * b.t0 + b.w1 * b.w1 := by exact_mod_cast c1
  have T0 : (b.t0 : ℝ)^2 ≤ (100000 * t)^2 := pow_le_pow_left₀ a0 t0 2
  have T1 : (100000 * t)^2 ≤ (b.t1 : ℝ)^2 := pow_le_pow_left₀ (a0.trans t0) t1 2
  have W0 : (-(100000 * w))^2 ≤ (-(b.w0 : ℝ))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have W1 : (-(b.w1 : ℝ))^2 ≤ (-(100000 * w))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have l : (b.u0 : ℝ) ≤ 100000 * u := le_of_sq_le_sq (by nlinarith only [T1, W0, c0, one]) (by positivity)
  have g : 100000 * u < b.u1 := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith only [T0, W1, c1, one])
  exact ⟨⟨one, t0, t1, l, g.le, w0, w1⟩, g⟩

/-- The position lies in a cell that is checked. -/
def Hit (D : Da) (r t u w : ℝ) : Prop := ∃ (r0 r1 : ℤ) (b : Bx) (c : Ce), ceOk D r0 r1 b c = true ∧ (r0 : ℝ) ≤ 1000 * r ∧ 1000 * r ≤ r1 ∧
  b.Mem t u w ∧ 100000 * u < b.u1

theorem end_false {t0 t1 w₁ : ℤ} (h : endOk t0 t1 w₁ = true) (h0 : 0 ≤ t0) (h1 : t1 ≤ 100000) (w0 : w₁ ≤ 0) {t u w : ℝ} (one : t^2 + u^2 + w^2 = 1)
    (a0 : (t0 : ℝ) ≤ 100000 * t) (a1 : 100000 * t ≤ t1) (hw : 100000 * w ≤ w₁)
    (reg : (1 - t - 0.31448 * w)^2 ≤ 0.54476 * u^2) : False := by
  simp only [endOk, decide_eq_true_eq] at h
  have h : (5447600000 * (10000000000 - t0 * t0 - w₁ * w₁) : ℝ) < (100000 * (100000 - t1) - 31448 * w₁) * (100000 * (100000 - t1) - 31448 * w₁) := by
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ t0 := by exact_mod_cast h0
  have h1 : (t1 : ℝ) ≤ 100000 := by exact_mod_cast h1
  have w0 : (w₁ : ℝ) ≤ 0 := by exact_mod_cast w0
  have T0 : (t0 : ℝ)^2 ≤ (100000 * t)^2 := pow_le_pow_left₀ h0 a0 2
  have W : (-(w₁ : ℝ))^2 ≤ (-(100000 * w))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have L : (100000 * (100000 - t1) - 31448 * w₁ : ℝ)^2 ≤ (10000000000 * (1 - t - 0.31448 * w))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith only [T0, W, L, h, one, reg]

theorem ces_sound {r0 r1 t0 t1 : ℤ} (h0 : 0 ≤ t0) (h1 : t1 ≤ 100000) {r t u w : ℝ} (one : t^2 + u^2 + w^2 = 1) (u0 : 0 < u)
    (e0 : (r0 : ℝ) ≤ 1000 * r) (e1 : 1000 * r ≤ r1) (a0 : (t0 : ℝ) ≤ 100000 * t) (a1 : 100000 * t ≤ t1)
    (reg : (1 - t - 0.31448 * w)^2 ≤ 0.54476 * u^2) :
    ∀ (l : List Ce) (w₁ : ℤ), cesOk D r0 r1 t0 t1 w₁ l = true → w₁ ≤ 0 → 100000 * w ≤ w₁ → Hit D r t u w := by
  intro l
  induction l with
  | nil => intro w₁ h w0 hw; exact (end_false h h0 h1 w0 one a0 a1 hw reg).elim
  | cons c l ih =>
    intro w₁ h w0 hw
    simp only [cesOk, Bool.and_eq_true] at h
    have hb := h.1
    simp only [ceOk, Bool.and_eq_true] at hb
    have hb := hb.1
    rcases le_or_gt (c.w : ℝ) (100000 * w) with g | g
    · have := box_mem hb one u0 a0 a1 g hw
      exact ⟨r0, r1, _, c, h.1, e0, e1, this.1, this.2⟩
    · refine ih c.w h.2 ?_ g.le
      simp only [boxOk, Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb.1.2.2.2.2.1.trans hb.1.2.2.2.2.2

theorem sls_sound {r t u w : ℝ} (one : t^2 + u^2 + w^2 = 1) (u0 : 0 < u) (w0 : w ≤ 0) (rp : 0 < r) (ht : t = 1 - r^2/2)
    (reg : (1 - t - 0.31448 * w)^2 ≤ 0.54476 * u^2) :
    ∀ (l : List Sl) (r0 : ℤ), 0 ≤ r0 → slsOk D r0 l = true → (r0 : ℝ) ≤ 1000 * r → Hit D r t u w := by
  intro l
  induction l with
  | nil =>
    intro r0 _ h e0
    simp only [slsOk, decide_eq_true_eq] at h
    have h : (1188 : ℝ) ≤ r0 := by exact_mod_cast h
    exfalso
    have a : t ≤ 0.294328 := by rw [ht]; nlinarith only [h, e0]
    have b : (1 - t)^2 ≤ (1 - t - 0.31448 * w)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith only [a, b, reg, one, sq_nonneg w]
  | cons s l ih =>
    intro r0 p0 h e0
    simp only [slsOk, slOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨p1, h0, h1, h2, h3⟩, hc⟩, hl⟩ := h
    rcases le_or_gt (1000 * r) s.r with g | g
    · have h2 : (2000000 * s.t0 : ℝ) ≤ 100000 * (2000000 - s.r * s.r) := by exact_mod_cast h2
      have h3 : (100000 * (2000000 - r0 * r0) : ℝ) ≤ 2000000 * s.t1 := by exact_mod_cast h3
      have p0 : (0 : ℝ) ≤ r0 := by exact_mod_cast p0
      have q0 : (r0 : ℝ)^2 ≤ (1000 * r)^2 := pow_le_pow_left₀ p0 e0 2
      have q1 : (1000 * r)^2 ≤ (s.r : ℝ)^2 := pow_le_pow_left₀ (by positivity) g 2
      exact ces_sound h0 h1 one u0 e0 g (by rw [ht]; linarith) (by rw [ht]; linarith) reg s.ce 0 hc le_rfl (by push_cast; linarith)
    · exact ih s.r p1 hl g.le

end T21.Long
