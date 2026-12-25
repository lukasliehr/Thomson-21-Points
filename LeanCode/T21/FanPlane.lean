import T21.Interface

/-! Vectors at a point inside a spherical triangle. The three directions to the corners are positively
dependent, so the three sums of two of them have total length at most 3. No angle occurs. -/

namespace T21.Fan
open scoped RealInnerProductSpace
noncomputable section

theorem three_le {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (e : p ^ 2 + q ^ 2 + r ^ 2 + p * q * r = 4) : p + q + r ≤ 3 := by
  have pq := mul_nonneg hp hq
  have r2 : r ≤ 2 := by nlinarith [mul_nonneg pq hr, sq_nonneg p, sq_nonneg q]
  have h1 : p * q ≤ 2 - r := by
    have : p * q * (2 + r) ≤ (2 - r) * (2 + r) := by nlinarith [sq_nonneg (p - q)]
    exact le_of_mul_le_mul_right this (by linarith)
  have h2 : (p + q) ^ 2 ≤ (3 - r) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr r2), sq_nonneg (r - 1)]
  have h3 := abs_le_abs_of_sq_le_sq h2
  rw [abs_of_nonneg (add_nonneg hp hq), abs_of_nonneg (by linarith)] at h3
  linarith
where
  abs_le_abs_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : |x| ≤ |y| := sq_le_sq.mp h

theorem pair_sums {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {x y z : ℝ}
    (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0) :
    ‖a + b‖ + ‖b + c‖ + ‖c + a‖ ≤ 3 := by
  set A := ⟪b, c⟫ with hA
  set B := ⟪c, a⟫ with hB
  set C := ⟪a, b⟫ with hC
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have cc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have e1 : x + y * C + z * B = 0 := by
    have h := congrArg (fun v => ⟪a, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, aa] at h
    rw [real_inner_comm c a] at h; linarith
  have e2 : x * C + y + z * A = 0 := by
    have h := congrArg (fun v => ⟪b, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, bb] at h
    rw [real_inner_comm a b] at h; linarith
  have e3 : x * B + y * A + z = 0 := by
    have h := congrArg (fun v => ⟪c, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, cc] at h
    rw [real_inner_comm b c] at h; linarith
  have gram : 1 + 2 * A * B * C - A ^ 2 - B ^ 2 - C ^ 2 = 0 := by
    have h : x * (1 + 2 * A * B * C - A ^ 2 - B ^ 2 - C ^ 2) = 0 := by
      linear_combination (1 - A ^ 2) * e1 - C * (e2 - A * e3) - B * (e3 - A * e2)
    exact (mul_eq_zero.mp h).resolve_left x0.ne'
  have bound (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ ⟪u, v⟫ := by
    have := (abs_le.mp (abs_real_inner_le_norm u v)).1
    rw [hu, hv] at this; linarith
  have A1 := bound b c hb hc
  have B1 := bound c a hc ha
  have C1 := bound a b ha hb
  have tri : x - y - z ≤ 0 := by nlinarith
  have S0 : 1 + (A + B + C) ≤ 0 := by
    have h : x * (1 + (A + B + C)) = (x - y - z) * (1 + A) := by linear_combination e2 + e3
    have h' : x * (1 + (A + B + C)) ≤ 0 := h ▸ mul_nonpos_of_nonpos_of_nonneg tri (by linarith)
    exact nonpos_of_mul_nonpos_right h' x0
  have p2 : ‖a + b‖ ^ 2 = 2 + 2 * C := by rw [norm_add_sq_real, ha, hb]; ring
  have q2 : ‖b + c‖ ^ 2 = 2 + 2 * A := by rw [norm_add_sq_real, hb, hc]; ring
  have r2 : ‖c + a‖ ^ 2 = 2 + 2 * B := by rw [norm_add_sq_real, hc, ha]; ring
  apply three_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have prod : ‖a + b‖ * ‖b + c‖ * ‖c + a‖ = -(2 + 2 * (A + B + C)) := by
    have sq : (‖a + b‖ * ‖b + c‖ * ‖c + a‖) ^ 2 = (-(2 + 2 * (A + B + C))) ^ 2 := by
      rw [mul_pow, mul_pow, p2, q2, r2]
      linear_combination 4 * gram
    exact (pow_left_inj₀ (by positivity) (by linarith) two_ne_zero).mp sq
  rw [p2, q2, r2, prod]; ring

/-- Component orthogonal to `l`. -/
def perp (l v : V) : V := v - ⟪l, v⟫ • l
/-- Direction of `v` seen from `l`. -/
def hat (l v : V) : V := ‖perp l v‖⁻¹ • perp l v

variable {l : V} (hl : ‖l‖ = 1)
include hl

theorem perp_inner (v w : V) : ⟪perp l v, perp l w⟫ = ⟪v, w⟫ - ⟪l, v⟫ * ⟪l, w⟫ := by
  have ll : ⟪l, l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl]; norm_num
  simp only [perp, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ll,
    real_inner_comm l v]
  ring

theorem perp_sq {v : V} (hv : ‖v‖ = 1) : ‖perp l v‖ ^ 2 = 1 - ⟪l, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, perp_inner hl, real_inner_self_eq_norm_sq, hv]; ring

theorem perp_norm {v : V} (hv : ‖v‖ = 1) : ‖perp l v‖ = Real.sqrt (1 - ⟪l, v⟫ ^ 2) := by
  rw [← perp_sq hl hv, Real.sqrt_sq (norm_nonneg _)]

theorem perp_pos {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) : 0 < ‖perp l v‖ := by
  rw [perp_norm hl hv]; exact Real.sqrt_pos.mpr (by linarith)

theorem hat_norm {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) : ‖hat l v‖ = 1 := by
  have p := perp_pos hl hv h
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']

theorem hat_inner {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) (k : ⟪l, w⟫ ^ 2 < 1) :
    ⟪hat l v, hat l w⟫ * (Real.sqrt (1 - ⟪l, v⟫ ^ 2) * Real.sqrt (1 - ⟪l, w⟫ ^ 2)) =
      ⟪v, w⟫ - ⟪l, v⟫ * ⟪l, w⟫ := by
  rw [← perp_norm hl hv, ← perp_norm hl hw, ← perp_inner hl]
  simp only [hat, real_inner_smul_left, real_inner_smul_right]
  field_simp [(perp_pos hl hv h).ne', (perp_pos hl hw k).ne']

theorem hat_dependent {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ua : ⟪l, a⟫ ^ 2 < 1) (ub : ⟪l, b⟫ ^ 2 < 1) (uc : ⟪l, c⟫ ^ 2 < 1) {x y z : ℝ}
    (e : l = x • a + y • b + z • c) :
    (x * ‖perp l a‖) • hat l a + (y * ‖perp l b‖) • hat l b + (z * ‖perp l c‖) • hat l c = 0 := by
  have back {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) (t : ℝ) :
      (t * ‖perp l v‖) • hat l v = t • perp l v := by
    rw [hat, smul_smul, mul_assoc, mul_inv_cancel₀ (perp_pos hl hv h).ne', mul_one]
  rw [back ha ua, back hb ub, back hc uc]
  have ll : ⟪l, l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl]; norm_num
  have s : x * ⟪l, a⟫ + y * ⟪l, b⟫ + z * ⟪l, c⟫ = 1 := by
    have h := congrArg (fun v => ⟪l, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, ll] at h
    linarith
  calc x • perp l a + y • perp l b + z • perp l c
      = (x • a + y • b + z • c) - (x * ⟪l, a⟫ + y * ⟪l, b⟫ + z * ⟪l, c⟫) • l := by
        simp only [perp]; module
    _ = 0 := by rw [s, ← e, one_smul, sub_self]
omit hl

/-- Six incidences: the three normals see the corners under cosines of sum at most 3. -/
theorem six_le {a b c p q r : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {x y z : ℝ}
    (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0) :
    (⟪p, a⟫ + ⟪p, b⟫) + (⟪q, b⟫ + ⟪q, c⟫) + (⟪r, c⟫ + ⟪r, a⟫) ≤ 3 := by
  have cs {u v w : V} (hu : ‖u‖ = 1) : ⟪u, v⟫ + ⟪u, w⟫ ≤ ‖v + w‖ := by
    rw [← inner_add_right]
    exact (real_inner_le_norm _ _).trans (by rw [hu, one_mul])
  linarith [pair_sums ha hb hc x0 y0 z0 e, cs (v := a) (w := b) hp, cs (v := b) (w := c) hq, cs (v := c) (w := a) hr]

/-- Two of the normals point in different directions. -/
theorem apart {a b c p q : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    {x y z k : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0) (k0 : 0 ≤ k)
    (pa : k ≤ ⟪p, a⟫) (pb : k ≤ ⟪p, b⟫) (qc : k ≤ ⟪q, c⟫) : ⟪p, q⟫ ≤ 1 - 2 * k ^ 2 := by
  have zl : z ≤ x + y := by
    have h : z • c = -(x • a + y • b) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
    have n := congrArg norm h
    rw [norm_neg, norm_smul, hc, mul_one, Real.norm_of_nonneg z0.le] at n
    refine n.le.trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul, norm_smul, ha, hb, mul_one, mul_one, Real.norm_of_nonneg x0.le, Real.norm_of_nonneg y0.le]
  have pc : ⟪p, c⟫ ≤ -k := by
    have h := congrArg (fun v => ⟪p, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
    have : z * ⟪p, c⟫ ≤ z * -k := by nlinarith [mul_le_mul_of_nonneg_left pa x0.le, mul_le_mul_of_nonneg_left pb y0.le, mul_le_mul_of_nonneg_right zl k0]
    exact le_of_mul_le_mul_left this z0
  have d : 2 * k ≤ ‖q - p‖ := by
    have := real_inner_le_norm (q - p) c
    rw [hc, mul_one, inner_sub_left] at this
    linarith
  have n := norm_sub_sq_real q p
  rw [hp, hq, real_inner_comm] at n
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 * k) d]

/-- A supporting plane of height `s ≥ w` through `a` whose side contains `l` is seen from `l` under a cosine
of at least `t`, when `l` is near `a`. -/
theorem cos_near {s m u w t : ℝ} (w0 : 0 < w) (ws : w ≤ s) (s1 : s < 1) (ms : m ≤ s) (m1 : m ^ 2 < 1)
    (u1 : u < 1) (wu : w ^ 2 ≤ u) (ht : t ^ 2 * (1 - w ^ 2) * (1 + u) ≤ w ^ 2 * (1 - u)) :
    t * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - u ^ 2)) ≤ s - m * u := by
  have s0 : 0 < s := w0.trans_le ws
  have u0 : 0 ≤ u := (sq_nonneg w).trans wu
  have ps : 0 < 1 - s ^ 2 := by nlinarith
  have pw : 0 < 1 - w ^ 2 := by nlinarith
  have ww : w ^ 2 ≤ s ^ 2 := by nlinarith
  have gap : 0 ≤ s - m * u := by nlinarith [mul_le_mul_of_nonneg_right ms u0]
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pu : 0 ≤ 1 - u ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pu]
  have t1 : t ^ 2 * (1 - u ^ 2) * (1 - w ^ 2) ≤ w ^ 2 * (1 - u) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr u1.le)]
  have goal : w ^ 2 * (1 - u) ^ 2 * (1 - m ^ 2) ≤ (1 - w ^ 2) * (s - m * u) ^ 2 := by
    rcases le_total (s ^ 2) u with h | h
    · have f : s ^ 2 * (1 - u) ^ 2 * (1 - m ^ 2) ≤ (1 - s ^ 2) * (s - m * u) ^ 2 := by
        set K := u ^ 2 * (1 - s ^ 2) + s ^ 2 * (1 - u) ^ 2 with hK
        have K0 : 0 ≤ K := by positivity
        have e1 : (1 - s ^ 2) * (s - m * u) ^ 2 - s ^ 2 * (1 - u) ^ 2 * (1 - m ^ 2) =
          (s - m) * (2 * s * ((1 - u) * (u - s ^ 2)) + K * (s - m)) := by rw [hK]; ring
        have : 0 ≤ (s - m) * (2 * s * ((1 - u) * (u - s ^ 2)) + K * (s - m)) := by
          have a1 : 0 ≤ (1 - u) * (u - s ^ 2) := mul_nonneg (by linarith) (by linarith)
          have a2 : 0 ≤ s - m := by linarith
          positivity
        linarith
      have g : w ^ 2 * (1 - s ^ 2) ≤ s ^ 2 * (1 - w ^ 2) := by nlinarith
      have q0 : 0 ≤ (1 - u) ^ 2 * (1 - m ^ 2) := mul_nonneg (sq_nonneg _) pm
      have : (1 - s ^ 2) * (w ^ 2 * (1 - u) ^ 2 * (1 - m ^ 2)) ≤ (1 - s ^ 2) * ((1 - w ^ 2) * (s - m * u) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right g q0, mul_le_mul_of_nonneg_left f pw.le]
      exact le_of_mul_le_mul_left this ps
    · have a : (s ^ 2 - u ^ 2) * (1 - m ^ 2) ≤ (s - m * u) ^ 2 := by nlinarith [sq_nonneg (u - s * m)]
      have b : w ^ 2 * (1 - u) ^ 2 ≤ (1 - w ^ 2) * (s ^ 2 - u ^ 2) := by
        have : w ^ 2 * (1 - u) ≤ (1 - w ^ 2) * u := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.mpr u1.le), mul_le_mul_of_nonneg_left h pw.le]
      nlinarith [mul_le_mul_of_nonneg_right b pm, mul_le_mul_of_nonneg_left a pw.le]
  have : (1 - w ^ 2) * (t ^ 2 * ((1 - m ^ 2) * (1 - u ^ 2))) ≤ (1 - w ^ 2) * (s - m * u) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right t1 pm]
  exact le_of_mul_le_mul_left this pw

/-- The same bound when `l` is far from `a`. -/
theorem cos_far {s m u w t : ℝ} (w0 : 0 < w) (ws : w ≤ s) (ms : m ≤ s) (m1 : m ^ 2 < 1)
    (u0 : 0 ≤ u) (uw : u ≤ w ^ 2) (w1 : w < 1) (ht : t ^ 2 * (1 + w ^ 2) ≤ w ^ 2) :
    t * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - u ^ 2)) ≤ s - m * u := by
  have s0 : 0 < s := w0.trans_le ws
  have w2 : w ^ 2 < 1 := by nlinarith
  have u1 : u < 1 := by linarith
  have gap : 0 ≤ s - m * u := by nlinarith [mul_le_mul_of_nonneg_right ms u0]
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pu : 0 ≤ 1 - u ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pu]
  have a : (s ^ 2 - u ^ 2) * (1 - m ^ 2) ≤ (s - m * u) ^ 2 := by nlinarith [sq_nonneg (u - s * m)]
  have ww : w ^ 2 ≤ s ^ 2 := by nlinarith
  have b : t ^ 2 * (1 - u ^ 2) ≤ w ^ 2 - u ^ 2 := by
    have uu : u ^ 2 ≤ w ^ 4 := by nlinarith
    have : (1 + w ^ 2) * (t ^ 2 * (1 - u ^ 2)) ≤ (1 + w ^ 2) * (w ^ 2 - u ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right ht pu]
    exact le_of_mul_le_mul_left this (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right b pm]

end
end T21.Fan
