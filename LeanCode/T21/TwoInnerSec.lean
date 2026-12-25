import T21.TwoInnerNum

/-! Two points cannot lie inside the same 3-cycle. -/

namespace T21.Fan
open scoped RealInnerProductSpace
noncomputable section

/-- One plane and one of its corners, seen from `l`. -/
theorem inc_vec {l a n : V} (hl : ‖l‖ = 1) (ha : ‖a‖ = 1) (hn : ‖n‖ = 1) {s : ℝ} (s0 : 0.78 ≤ s) (s1 : s < 1) (na : ⟪n, a⟫ = s)
    (nl : ⟪l, n⟫ ≤ s) (t0 : 0.2168 ≤ ⟪l, a⟫) (t1 : ⟪l, a⟫ ≤ 0.82) :
    ⟪l, a⟫ ^ 2 < 1 ∧ ⟪l, n⟫ ^ 2 < 1 ∧ 0.391 ≤ ⟪hat l n, hat l a⟫ ∧ (⟪l, a⟫ ≤ 0.42 → 0.7205 ≤ ⟪hat l n, hat l a⟫) ∧
      (0.42 ≤ ⟪l, a⟫ → inc ⟪l, a⟫ ≤ ⟪hat l n, hat l a⟫) ∧
      (0.42 ≤ ⟪l, a⟫ → ⟪l, n⟫ ≤ 0.589 * s → 0.0566 + 0.82 * ⟪l, a⟫ ≤ ⟪hat l n, hat l a⟫) := by
  have cs : (s - ⟪l, n⟫ * ⟪l, a⟫) ^ 2 ≤ (1 - ⟪l, n⟫ ^ 2) * (1 - ⟪l, a⟫ ^ 2) := by
    have h1 := real_inner_mul_inner_self_le (perp l n) (perp l a)
    rw [perp_inner hl, perp_inner hl, perp_inner hl, na, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, ha] at h1
    calc _ = (s - ⟪l, n⟫ * ⟪l, a⟫) * (s - ⟪l, n⟫ * ⟪l, a⟫) := sq _
      _ ≤ _ := h1
      _ = _ := by ring
  have key := hat_inner hl hn ha (l := l)
  rw [na] at key
  generalize ⟪hat l n, hat l a⟫ = k at key ⊢
  generalize ⟪l, n⟫ = m at *
  generalize ⟪l, a⟫ = t at *
  clear hl ha hn na
  have tt : t ^ 2 < 1 := by nlinarith only [t0, t1]
  have gap : 0 < s - m * t := by nlinarith only [mul_le_mul_of_nonneg_right nl (by linarith only [t0] : (0 : ℝ) ≤ t), t1, s0]
  have mm : m ^ 2 < 1 := by
    by_contra! bad
    have : 0 < (s - m * t) ^ 2 := by positivity
    nlinarith only [this, cs, mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr tt.le)]
  replace key := key mm tt
  have S0 : 0 < Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr mm)) (Real.sqrt_pos.mpr (sub_pos.mpr tt))
  have use : ∀ {c : ℝ}, c * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t → c ≤ k := fun h =>
    le_of_mul_le_mul_right (h.trans_eq key.symm) S0
  have b2 : t ≤ 0.42 → 0.7205 ≤ k := fun h => use (inc_far s0 nl mm (by linarith only [t0]) h)
  have b3 : 0.42 ≤ t → inc t ≤ k := fun h => use (inc_low s0 s1 nl mm h t1)
  refine ⟨tt, mm, ?_, b2, b3, fun h g => use (inc_high s0 s1 g mm h t1)⟩
  rcases le_total t 0.42 with h | h
  · linarith only [b2 h]
  · have := b3 h; rw [inc] at this; linarith only [this, t1]

theorem sector_num {x y z s m ta tb : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (sum : 1 / 0.82 ≤ x + y + z)
    (low : x * m + (y + z) * s ≤ s) (dot : x + y * ta + z * tb ≤ 0.82) (a0 : 0.42 ≤ ta) (b0 : 0.42 ≤ tb) (s0 : 0.78 ≤ s) :
    m ≤ 0.589 * s := by
  have x1 : x ≤ 0.5308 := by nlinarith [mul_le_mul_of_nonneg_left a0 y0, mul_le_mul_of_nonneg_left b0 z0]
  by_contra! bad
  have h1 : 0.2195 * s ≤ x * (s - m) := by nlinarith
  nlinarith [mul_nonneg x0 (by linarith : (0 : ℝ) ≤ m - 0.589 * s), mul_nonneg (sub_nonneg.mpr x1) (by linarith : (0 : ℝ) ≤ s)]

/-- `l'` lies in the sector of `l, a, b`. -/
theorem sector_false {l l' a b c p q r : V} (hl : ‖l‖ = 1) (hl' : ‖l'‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {sp sq sr : ℝ} (p0 : 0.78 ≤ sp) (q0 : 0.78 ≤ sq) (r0 : 0.78 ≤ sr)
    (p1 : sp < 1) (q1 : sq < 1) (r1 : sr < 1) (pa : ⟪p, a⟫ = sp) (pb : ⟪p, b⟫ = sp) (qb : ⟪q, b⟫ = sq) (qc : ⟪q, c⟫ = sq)
    (rc : ⟪r, c⟫ = sr) (ra : ⟪r, a⟫ = sr) (pl : ⟪l, p⟫ ≤ sp) (ql : ⟪l, q⟫ ≤ sq) (rl : ⟪l, r⟫ ≤ sr) (pl' : ⟪l', p⟫ ≤ sp)
    (ta : 0.2168 ≤ ⟪l, a⟫) (tb : 0.2168 ≤ ⟪l, b⟫) (tc : 0.2168 ≤ ⟪l, c⟫) (ta1 : ⟪l, a⟫ ≤ 0.82) (tb1 : ⟪l, b⟫ ≤ 0.82) (tc1 : ⟪l, c⟫ ≤ 0.82)
    (ta' : ⟪l', a⟫ ≤ 0.82) (tb' : ⟪l', b⟫ ≤ 0.82) (ll : ⟪l', l⟫ ≤ 0.82) {u v w : ℝ} (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (e : l = u • a + v • b + w • c) {x y z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (e' : l' = x • l + y • a + z • b) : False := by
  have Ipa := inc_vec hl ha hp p0 p1 pa pl ta ta1
  have Ipb := inc_vec hl hb hp p0 p1 pb pl tb tb1
  have Iqb := inc_vec hl hb hq q0 q1 qb ql tb tb1
  have Iqc := inc_vec hl hc hq q0 q1 qc ql tc tc1
  have Irc := inc_vec hl hc hr r0 r1 rc rl tc tc1
  have Ira := inc_vec hl ha hr r0 r1 ra rl ta ta1
  have dep := hat_dependent hl ha hb hc Ipa.1 Ipb.1 Iqc.1 e
  have six := six_le (hat_norm hl ha Ipa.1) (hat_norm hl hb Ipb.1) (hat_norm hl hc Iqc.1) (hat_norm hl hp Ipa.2.1)
    (hat_norm hl hq Iqb.2.1) (hat_norm hl hr Irc.2.1) (mul_pos u0 (perp_pos hl ha Ipa.1)) (mul_pos v0 (perp_pos hl hb Ipb.1))
    (mul_pos w0 (perp_pos hl hc Iqc.1)) dep
  have s1 := Ipa.2.2.1; have s2 := Ipb.2.2.1; have s3 := Iqb.2.2.1
  have s4 := Iqc.2.2.1; have s5 := Irc.2.2.1; have s6 := Ira.2.2.1
  have a0 : 0.42 ≤ ⟪l, a⟫ := by
    by_contra! h
    linarith [Ipa.2.2.2.1 h.le, Ira.2.2.2.1 h.le]
  have b0 : 0.42 ≤ ⟪l, b⟫ := by
    by_contra! h
    linarith [Ipb.2.2.2.1 h.le, Iqb.2.2.2.1 h.le]
  have one : ⟪l', l'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl']; norm_num
  have sum : 1 / 0.82 ≤ x + y + z := by
    have h := one
    nth_rw 2 [e'] at h
    simp only [inner_add_right, real_inner_smul_right] at h
    rw [div_le_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left ll x0, mul_le_mul_of_nonneg_left ta' y0, mul_le_mul_of_nonneg_left tb' z0]
  have low : x * ⟪l, p⟫ + (y + z) * sp ≤ sp := by
    have h := pl'
    rw [e'] at h
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [real_inner_comm p a, real_inner_comm p b, pa, pb] at h
    linarith
  have dot : x + y * ⟪l, a⟫ + z * ⟪l, b⟫ ≤ 0.82 := by
    have h := ll
    rw [e'] at h
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hl] at h
    rw [real_inner_comm l a, real_inner_comm l b] at h
    linarith
  have m := sector_num x0 y0 z0 sum low dot a0 b0 p0
  have h1 := Ipa.2.2.2.2.2 a0 m
  have h2 := Ipb.2.2.2.2.2 b0 m
  have h3 := Iqb.2.2.2.2.1 b0
  have h4 := Ira.2.2.2.2.1 a0
  rw [inc] at h3 h4
  linarith

end
end T21.Fan
