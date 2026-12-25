import T21.TwoInnerOne
import T21.FanFrame

/-! # The three planes at the inner point of a 3-cycle

Geometry for S15: a 3-cycle `i j k` that is not a face contains one point `l`, and `ijl`, `jkl`, `kil` are faces with the normals `p, q, r`
(`Two.Three`). Seen from `Y l` the six incidences of the normals with the corners have cosines of sum at most 3, each at least .3919. This bounds
the products and the heights. No angle occurs. -/

namespace T21.Two
open Finset CaseGeometry Fan
open scoped RealInnerProductSpace
noncomputable section

/-- The cosine, seen from `l`, between the normal of a plane of height `s` through `l` and a point of the plane whose product with `l` is `t`. -/
def xinc (s t : ℝ) : ℝ := s * (1 - t) / (√(1 - s ^ 2) * √(1 - t ^ 2))

theorem xinc_mul {s t : ℝ} (s0 : 0 < s) (s1 : s < 1) (t0 : 0 ≤ t) (t1 : t < 1) : √(1 - s ^ 2) * xinc s t * √(1 - t ^ 2) = s * (1 - t) := by
  have ps := Real.sqrt_pos.mpr (show 0 < 1 - s ^ 2 by nlinarith)
  have pt := Real.sqrt_pos.mpr (show 0 < 1 - t ^ 2 by nlinarith)
  unfold xinc; field_simp

theorem xinc_ge {s t k : ℝ} (s0 : 0 < s) (s1 : s < 1) (t0 : 0 ≤ t) (t1 : t < 1) (h : k ^ 2 * (1 - s ^ 2) * (1 + t) ≤ s ^ 2 * (1 - t)) : k ≤ xinc s t := by
  have ps : 0 < 1 - s ^ 2 := by nlinarith
  have pt : 0 < 1 - t ^ 2 := by nlinarith
  unfold xinc
  rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr ps) (Real.sqrt_pos.mpr pt))]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg s0.le (by linarith))).2
  rw [mul_pow, mul_pow, Real.sq_sqrt ps.le, Real.sq_sqrt pt.le]
  have := mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ 1 - t)
  linarith

/-- The unit vectors orthogonal to `l` in the directions of the corners `a, b, c` and of the normals `u, v, w`. -/
structure Star (l a b c u v w : V) (sp sq sr ta tb tc : ℝ) : Prop where
  hl : ‖l‖ = 1
  ha : ‖a‖ = 1
  hb : ‖b‖ = 1
  hc : ‖c‖ = 1
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  hw : ‖w‖ = 1
  la : ⟪l, a⟫ = 0
  lb : ⟪l, b⟫ = 0
  lc : ⟪l, c⟫ = 0
  lu : ⟪l, u⟫ = 0
  lv : ⟪l, v⟫ = 0
  lw : ⟪l, w⟫ = 0
  ua : ⟪u, a⟫ = xinc sp ta
  ub : ⟪u, b⟫ = xinc sp tb
  vb : ⟪v, b⟫ = xinc sq tb
  vc : ⟪v, c⟫ = xinc sq tc
  wc : ⟪w, c⟫ = xinc sr tc
  wa : ⟪w, a⟫ = xinc sr ta
  p0 : 0.78 ≤ sp
  q0 : 0.78 ≤ sq
  r0 : 0.78 ≤ sr
  p1 : sp < 1
  q1 : sq < 1
  r1 : sr < 1
  a0 : 0.2168 ≤ ta
  b0 : 0.2168 ≤ tb
  c0 : 0.2168 ≤ tc
  a1 : ta < 0.82
  b1 : tb < 0.82
  c1 : tc < 0.82
  dep : ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x • a + y • b + z • c = 0

theorem xinc_low {s t : ℝ} (s0 : 0.78 ≤ s) (s1 : s < 1) (t0 : 0.2168 ≤ t) (t1 : t < 0.82) : 0.3919 ≤ xinc s t := by
  refine xinc_ge (by linarith) s1 (by linarith) (by linarith) ?_
  have h : 0.6084 ≤ s ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ (1 - t) + 0.3919 ^ 2 * (1 + t))]

namespace Star
variable {l a b c u v w : V} {sp sq sr ta tb tc : ℝ} (S : Star l a b c u v w sp sq sr ta tb tc)
include S

theorem rot : Star l b c a v w u sq sr sp tb tc ta := by
  obtain ⟨x, y, z, x0, y0, z0, e⟩ := S.dep
  exact ⟨S.hl, S.hb, S.hc, S.ha, S.hv, S.hw, S.hu, S.lb, S.lc, S.la, S.lv, S.lw, S.lu, S.vb, S.vc, S.wc, S.wa, S.ua, S.ub, S.q0, S.r0, S.p0,
    S.q1, S.r1, S.p1, S.b0, S.c0, S.a0, S.b1, S.c1, S.a1, y, z, x, y0, z0, x0, by rw [← e]; abel⟩

theorem ua' : 0.3919 ≤ ⟪u, a⟫ := S.ua ▸ xinc_low S.p0 S.p1 S.a0 S.a1
theorem ub' : 0.3919 ≤ ⟪u, b⟫ := S.ub ▸ xinc_low S.p0 S.p1 S.b0 S.b1

theorem six : ⟪u, a⟫ + ⟪u, b⟫ + (⟪v, b⟫ + ⟪v, c⟫) + (⟪w, c⟫ + ⟪w, a⟫) ≤ 3 := by
  obtain ⟨x, y, z, x0, y0, z0, e⟩ := S.dep
  exact six_le S.ha S.hb S.hc S.hu S.hv S.hw x0 y0 z0 e

theorem corner : 0.5 ≤ tb := by
  by_contra! h
  have k {s : ℝ} (s0 : 0.78 ≤ s) (s1 : s < 1) : 0.7196 ≤ xinc s tb := by
    refine xinc_ge (by linarith) s1 (by linarith [S.b0]) (by linarith) ?_
    have h' : 0.6084 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (by linarith [S.b0] : (0 : ℝ) ≤ (1 - tb) + 0.7196 ^ 2 * (1 + tb))]
  have := S.six; have := S.ua'; have := S.rot.ub'; have := S.rot.rot.ua'; have := S.rot.rot.ub'
  have := S.ub ▸ k S.p0 S.p1; have := S.vb ▸ k S.q0 S.q1
  linarith

theorem height : sp < 0.916 := by
  by_contra! h
  have k {t : ℝ} (t0 : 0.2168 ≤ t) (t1 : t < 0.82) : 0.7180 ≤ xinc sp t := by
    refine xinc_ge (by linarith) S.p1 (by linarith) (by linarith) ?_
    have h' : 0.839056 ≤ sp ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (by linarith : (0 : ℝ) ≤ (1 - t) + 0.7180 ^ 2 * (1 + t))]
  have := S.six; have := S.rot.ua'; have := S.rot.ub'; have := S.rot.rot.ua'; have := S.rot.rot.ub'
  have := S.ua ▸ k S.a0 S.a1; have := S.ub ▸ k S.b0 S.b1
  linarith

theorem far : -0.6929 ≤ ⟪a, b⟫ := by
  have h := real_inner_le_norm u (a + b)
  rw [S.hu, one_mul, inner_add_right] at h
  have n := norm_add_sq_real a b
  rw [S.ha, S.hb] at n
  nlinarith [S.ua', S.ub', norm_nonneg (a + b)]

/-- Two corners are seen under an obtuse angle. -/
theorem obtuse : ⟪a, b⟫ < 0 := by
  obtain ⟨x, y, z, x0, y0, z0, e⟩ := S.dep
  have A := S.rot.far; have B := S.rot.rot.far
  by_contra! C
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.ha]; norm_num
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.hb]; norm_num
  have cc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.hc]; norm_num
  have e1 : x + y * ⟪a, b⟫ + z * ⟪c, a⟫ = 0 := by
    have h := congrArg (fun v => ⟪a, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, aa] at h
    rw [real_inner_comm c a] at h; linarith
  have e2 : x * ⟪a, b⟫ + y + z * ⟪b, c⟫ = 0 := by
    have h := congrArg (fun v => ⟪b, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, bb] at h
    rw [real_inner_comm a b] at h; linarith
  have e3 : x * ⟪c, a⟫ + y * ⟪b, c⟫ + z = 0 := by
    have h := congrArg (fun v => ⟪c, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, cc] at h
    rw [real_inner_comm b c] at h; linarith
  have h1 : x ≤ 0.6929 * z := by nlinarith [mul_nonneg y0.le C, mul_le_mul_of_nonneg_left B z0.le]
  have h2 : y ≤ 0.6929 * z := by nlinarith [mul_nonneg x0.le C, mul_le_mul_of_nonneg_left A z0.le]
  nlinarith [mul_le_mul_of_nonneg_left B x0.le, mul_le_mul_of_nonneg_left A y0.le]
end Star

/-! ### The two planes at a corner -/

theorem two_real {s s' t k ρ ρ' τ U₁ U₂ V₁ V₂ : ℝ} (hρ : ρ ^ 2 = 1 - s ^ 2) (hρ' : ρ' ^ 2 = 1 - s' ^ 2) (hτ : τ ^ 2 = 1 - t ^ 2) (ρ0 : 0 < ρ)
    (ρ0' : 0 < ρ') (t0 : 0 ≤ t) (t1 : t < 1) (hU : ρ * U₁ * τ = s * (1 - t)) (hV : ρ' * V₁ * τ = s' * (1 - t)) (uu : U₁ ^ 2 + U₂ ^ 2 = 1)
    (vv : V₁ ^ 2 + V₂ ^ 2 = 1) (neg : U₂ * V₂ < 0) (hk : (U₁ * V₁ + U₂ * V₂) * (ρ * ρ') = k - s * s') :
    0 ≤ s * s' - (1 + t) / 2 * k ∧ (s * s' - (1 + t) / 2 * k) ^ 2 = ((1 + t) / 2 - s ^ 2) * ((1 + t) / 2 - s' ^ 2) := by
  have n1 : 1 - t ≠ 0 := by linarith
  have h1 : ρ ^ 2 * U₁ ^ 2 * (1 + t) = s ^ 2 * (1 - t) := by
    apply mul_left_cancel₀ n1
    linear_combination (ρ * U₁ * τ + s * (1 - t)) * hU - ρ ^ 2 * U₁ ^ 2 * hτ
  have h1' : ρ' ^ 2 * V₁ ^ 2 * (1 + t) = s' ^ 2 * (1 - t) := by
    apply mul_left_cancel₀ n1
    linear_combination (ρ' * V₁ * τ + s' * (1 - t)) * hV - ρ' ^ 2 * V₁ ^ 2 * hτ
  have h2 : ρ * ρ' * (U₁ * V₁) * (1 + t) = s * s' * (1 - t) := by
    apply mul_left_cancel₀ n1
    linear_combination (ρ' * V₁ * τ) * hU + s * (1 - t) * hV - ρ * ρ' * (U₁ * V₁) * hτ
  have X : s * s' - (1 + t) / 2 * k = (1 + t) / 2 * (ρ * ρ') * -(U₂ * V₂) := by linear_combination (1 + t) / 2 * hk - 1 / 2 * h2
  have e1 : (1 + t) / 2 * ρ ^ 2 * U₂ ^ 2 = (1 + t) / 2 - s ^ 2 := by linear_combination (1 + t) / 2 * ρ ^ 2 * uu + (1 + t) / 2 * hρ - 1 / 2 * h1
  have e2 : (1 + t) / 2 * ρ' ^ 2 * V₂ ^ 2 = (1 + t) / 2 - s' ^ 2 := by linear_combination (1 + t) / 2 * ρ' ^ 2 * vv + (1 + t) / 2 * hρ' - 1 / 2 * h1'
  refine ⟨?_, by rw [X, ← e1, ← e2]; ring⟩
  rw [X]
  exact mul_nonneg (mul_nonneg (by linarith) (mul_pos ρ0 ρ0').le) (by linarith)

theorem two_low {s s' k ρ ρ' U₁ U₂ V₁ V₂ : ℝ} (s0 : 0 ≤ s) (s0' : 0 ≤ s') (s1 : s < 0.916) (s1' : s' < 0.916) (hρ : ρ ^ 2 = 1 - s ^ 2) (hρ' : ρ' ^ 2 = 1 - s' ^ 2)
    (ρ0 : 0 < ρ) (ρ0' : 0 < ρ') (uu : U₁ ^ 2 + U₂ ^ 2 = 1) (vv : V₁ ^ 2 + V₂ ^ 2 = 1) (neg : U₂ * V₂ < 0) (U0 : 0 < U₁) (V0 : 0 < V₁) (sum : U₁ + V₁ ≤ 1.4324)
    (hk : (U₁ * V₁ + U₂ * V₂) * (ρ * ρ') = k - s * s') : k ≤ 0.92 := by
  obtain ⟨g, hg⟩ : ∃ g, g = U₁ * V₁ + U₂ * V₂ := ⟨_, rfl⟩
  have g1 : -1 ≤ g := by rw [hg]; nlinarith [sq_nonneg (U₁ + V₁), sq_nonneg (U₂ + V₂)]
  have e : (U₁ + V₁) ^ 2 = 1 - g ^ 2 + 2 * (U₁ * V₁) * (1 + g) := by
    have : (g - U₁ * V₁) ^ 2 = (1 - U₁ ^ 2) * (1 - V₁ ^ 2) := by
      rw [hg, show 1 - U₁ ^ 2 = U₂ ^ 2 by linarith, show 1 - V₁ ^ 2 = V₂ ^ 2 by linarith]; ring
    linear_combination this
  have h : (1 + g) ^ 2 ≤ (U₁ + V₁) ^ 2 := by
    rw [e]
    have : g ≤ U₁ * V₁ := by rw [hg]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ 1 + g)]
  have g2 : g ≤ 0.4324 := by have := (abs_le_of_sq_le_sq' h (by linarith)).2; linarith
  rw [← hg] at hk
  have r : ρ * ρ' ≤ 1 - s * s' := by nlinarith [sq_nonneg (ρ - ρ'), sq_nonneg (s - s')]
  have ss : s * s' ≤ 0.839056 := by nlinarith
  have r0 := mul_pos ρ0 ρ0'
  nlinarith [mul_le_mul_of_nonneg_right g2 r0.le]

/-- The normals of the planes at the corner `b` are on different sides of `b`. -/
theorem Star.sides {l a b c u v w : V} {sp sq sr ta tb tc : ℝ} (S : Star l a b c u v w sp sq sr ta tb tc) {f : V} (F : Long.Frame3 l b f) :
    ⟪f, u⟫ * ⟪f, v⟫ < 0 := by
  obtain ⟨x, y, z, x0, y0, z0, e⟩ := S.dep
  have h1 := F.inner u a; have h2 := F.inner v c
  rw [S.lu, zero_mul, zero_add] at h1; rw [S.lv, zero_mul, zero_add] at h2
  have o1 := S.obtuse; have o2 := S.rot.obtuse
  rw [real_inner_comm] at o1
  have k1 := S.ua'; have k2 := S.rot.ub'
  have b1 := S.ub'; have b2 := S.rot.ua'
  rw [real_inner_comm] at b1 b2
  have p1 : 0 < ⟪f, u⟫ * ⟪f, a⟫ := by nlinarith
  have p2 : 0 < ⟪f, v⟫ * ⟪f, c⟫ := by nlinarith
  have d : x * ⟪f, a⟫ + z * ⟪f, c⟫ = 0 := by
    have h := congrArg (fun v => ⟪f, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
    rw [real_inner_comm b f, F.ef] at h; linarith
  have q : z * (⟪f, a⟫ * ⟪f, c⟫) = -(x * ⟪f, a⟫ ^ 2) := by linear_combination ⟪f, a⟫ * d
  have a2 : ⟪f, a⟫ ≠ 0 := fun h => by rw [h, mul_zero] at p1; exact lt_irrefl _ p1
  have n : ⟪f, a⟫ * ⟪f, c⟫ < 0 := by
    have : 0 < x * ⟪f, a⟫ ^ 2 := by positivity
    by_contra! k
    have := mul_nonneg z0.le k
    linarith
  have m := mul_pos p1 p2
  by_contra! k
  have : ⟪f, u⟫ * ⟪f, a⟫ * (⟪f, v⟫ * ⟪f, c⟫) = ⟪f, u⟫ * ⟪f, v⟫ * (⟪f, a⟫ * ⟪f, c⟫) := by ring
  rw [this] at m
  exact absurd m (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos k n.le))

/-! ### A plane and the opposite corner -/

theorem opp_half {a₁ a₂ b₁ b₂ d e x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (h1 : x * a₁ + y * b₁ = z * d) (h2 : x * a₂ + y * b₂ = z * e)
    (na : a₁ ^ 2 + a₂ ^ 2 = 1) (nc : d ^ 2 + e ^ 2 = 1) (ka : 0.3919 ≤ a₁) (kb : 0.3919 ≤ b₁) (a0 : 0 < a₂) (b0 : b₂ < 0) (e0 : 0 ≤ e)
    (ac : a₁ * d + a₂ * e ≤ 0.6929) : 0.93 ≤ d := by
  have d0 : 0 < d := by
    have : 0 < z * d := by rw [← h1]; positivity
    exact pos_of_mul_pos_right this z0.le
  have cr : a₁ * e < a₂ * d := by
    have : z * (a₁ * e - a₂ * d) = y * (a₁ * b₂ - a₂ * b₁) := by linear_combination a₂ * h1 - a₁ * h2
    have n : y * (a₁ * b₂ - a₂ * b₁) < 0 := mul_neg_of_pos_of_neg y0 (by nlinarith)
    rw [← this] at n
    have := neg_of_mul_neg_right n z0.le
    linarith
  have ad : a₁ ≤ d := by
    by_contra! h
    have : a₂ < e := by
      by_contra! k
      nlinarith
    nlinarith
  by_contra! h
  have ae : e ≤ a₂ := by
    by_contra! k
    nlinarith
  have a3 : a₂ ≤ 0.92003 := by by_contra! k; nlinarith
  have e3 : 0.36755 ≤ e := by by_contra! k; nlinarith
  have f1 : (d - a₁) ^ 2 ≤ 0.5381 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have f2 : (a₂ - e) ^ 2 ≤ 0.55248 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

theorem opp_real {a₁ a₂ b₁ b₂ d e x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (h1 : x * a₁ + y * b₁ = z * d) (h2 : x * a₂ + y * b₂ = z * e)
    (na : a₁ ^ 2 + a₂ ^ 2 = 1) (nb : b₁ ^ 2 + b₂ ^ 2 = 1) (nc : d ^ 2 + e ^ 2 = 1) (ka : 0.3919 ≤ a₁) (kb : 0.3919 ≤ b₁) (ab : a₁ * b₁ + a₂ * b₂ < 0)
    (ac : a₁ * d + a₂ * e ≤ 0.6929) (bc : b₁ * d + b₂ * e ≤ 0.6929) : 0.93 ≤ d := by
  have n : a₂ * b₂ < 0 := by nlinarith
  rcases mul_neg_iff.mp n with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases le_total 0 e with e0 | e0
  · exact opp_half x0 y0 z0 h1 h2 na nc ka kb p q e0 ac
  · exact opp_half (a₂ := -b₂) (b₂ := -a₂) (e := -e) y0 x0 z0 (by linarith) (by linarith) (by linarith [neg_sq b₂]) (by linarith [neg_sq e]) kb ka (by linarith) (by linarith) (by linarith)
      (by linarith)
  · exact opp_half (a₂ := b₂) (b₂ := a₂) y0 x0 z0 (by linarith) (by linarith) nb nc kb ka q p e0 bc
  · exact opp_half (a₂ := -a₂) (b₂ := -b₂) (e := -e) x0 y0 z0 h1 (by linarith) (by linarith [neg_sq a₂]) (by linarith [neg_sq e]) ka kb (by linarith) (by linarith) (by linarith)
      (by linarith)

/-- The corner opposite to the plane `u`. -/
theorem Star.opposite {l a b c u v w : V} {sp sq sr ta tb tc : ℝ} (S : Star l a b c u v w sp sq sr ta tb tc) : ⟪u, c⟫ ≤ -0.93 := by
  obtain ⟨f, o, fe⟩ := exists_ortho S.hl u
  have F : Long.Frame3 l u f := ⟨S.hl, S.hu, o.he, S.lu, o.hxe, by rw [real_inner_comm]; exact fe⟩
  obtain ⟨x, y, z, x0, y0, z0, e⟩ := S.dep
  have g1 := congrArg (fun v => ⟪u, v⟫) e
  have g2 := congrArg (fun v => ⟪f, v⟫) e
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at g1 g2
  have un {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ = 0) : ⟪u, v⟫ ^ 2 + ⟪f, v⟫ ^ 2 = 1 := by have := F.unit hv; rw [h] at this; linarith
  have ab := S.obtuse; have bc := S.rot.far; have ca := S.rot.rot.far
  rw [F.inner, S.la] at ab; rw [F.inner, S.lb] at bc; rw [F.inner, S.lc] at ca
  have := opp_real (d := -⟪u, c⟫) (e := -⟪f, c⟫) x0 y0 z0 (by linarith) (by linarith) (un S.ha S.la) (un S.hb S.lb) (by linarith [un S.hc S.lc, neg_sq ⟪u, c⟫, neg_sq ⟪f, c⟫])
    S.ua' S.ub' (by linarith) (by linarith) (by linarith)
  linarith

/-! ### From the 3-cycle -/

theorem hat_ortho {l : V} (hl : ‖l‖ = 1) (v : V) : ⟪l, hat l v⟫ = 0 := by
  rw [hat, real_inner_smul_right, perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hl]; ring

variable {Y : Config} {l i j k : Label} {p q r : V} {sp sq sr : ℝ}

/-- The same three faces, beginning with the next edge. -/
theorem Three.rot (T : Three Y l i j k p q r sp sq sr) : Three Y l j k i q r p sq sr sp := by
  obtain ⟨x, y, z, x0, y0, z0, e⟩ := T.inside
  exact ⟨T.lj, T.lk, T.li, T.jk, T.ki, T.ij, T.ring.rot, T.ql, T.rl, T.pl, T.qs, T.rs, T.ps, y, z, x, y0, z0, x0, by rw [e]; abel⟩

theorem Three.star (T : Three Y l i j k p q r sp sq sr) (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) :
    Star (Y l) (hat (Y l) (Y i)) (hat (Y l) (Y j)) (hat (Y l) (Y k)) (hat (Y l) p) (hat (Y l) q) (hat (Y l) r) sp sq sr
      ⟪Y l, Y i⟫ ⟪Y l, Y j⟫ ⟪Y l, Y k⟫ := by
  have un := hy.2
  have R := T.ring
  obtain ⟨x, y, z, x0, y0, z0, e⟩ := T.inside
  obtain ⟨ti, tj, tk⟩ := inner_low (un i) (un j) (un k) (un l) R.ab R.bc R.ca x0 y0 z0 e
  have up {m : Label} (h : l ≠ m) : ⟪Y l, Y m⟫ < 0.82 := by
    have d := sep l m h
    have g := norm_sub_sq_real (Y l) (Y m)
    rw [un, un] at g; rw [chord] at d
    nlinarith only [d, g]
  have ui := up T.li; have uj := up T.lj; have uk := up T.lk
  have pl : ⟪Y l, p⟫ = sp := by rw [real_inner_comm]; exact T.pl
  have ql : ⟪Y l, q⟫ = sq := by rw [real_inner_comm]; exact T.ql
  have rl : ⟪Y l, r⟫ = sr := by rw [real_inner_comm]; exact T.rl
  have sq1 {t : ℝ} (h : 0.2168 ≤ t) (h' : t < 1) : t ^ 2 < 1 := by nlinarith
  have i2 := sq1 ti (ui.trans (by norm_num)); have j2 := sq1 tj (uj.trans (by norm_num)); have k2 := sq1 tk (uk.trans (by norm_num))
  have p2 : ⟪Y l, p⟫ ^ 2 < 1 := pl ▸ sq1 (by linarith [R.p0]) R.p1
  have q2 : ⟪Y l, q⟫ ^ 2 < 1 := ql ▸ sq1 (by linarith [R.q0]) R.q1
  have r2 : ⟪Y l, r⟫ ^ 2 < 1 := rl ▸ sq1 (by linarith [R.r0]) R.r1
  have inc {n : V} {m : Label} {s : ℝ} (hn : ‖n‖ = 1) (nl : ⟪Y l, n⟫ = s) (n2 : ⟪Y l, n⟫ ^ 2 < 1) (m2 : ⟪Y l, Y m⟫ ^ 2 < 1) (nm : ⟪n, Y m⟫ = s) :
      ⟪hat (Y l) n, hat (Y l) (Y m)⟫ = xinc s ⟪Y l, Y m⟫ := by
    have h := hat_inner (un l) hn (un m) n2 m2
    rw [nl] at n2
    rw [nl, nm] at h
    rw [xinc, eq_div_iff (mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))).ne', h]; ring
  have o := hat_ortho (un l)
  exact ⟨un l, hat_norm (un l) (un i) i2, hat_norm (un l) (un j) j2, hat_norm (un l) (un k) k2, hat_norm (un l) R.hp p2, hat_norm (un l) R.hq q2,
    hat_norm (un l) R.hr r2, o _, o _, o _, o _, o _, o _, inc R.hp pl p2 i2 R.pa, inc R.hp pl p2 j2 R.pb, inc R.hq ql q2 j2 R.qb, inc R.hq ql q2 k2 R.qc,
    inc R.hr rl r2 k2 R.rc, inc R.hr rl r2 i2 R.ra, R.p0, R.q0, R.r0, R.p1, R.q1, R.r1, ti, tj, tk, ui, uj, uk,
    _, _, _, mul_pos x0 (perp_pos (un l) (un i) i2), mul_pos y0 (perp_pos (un l) (un j) j2), mul_pos z0 (perp_pos (un l) (un k) k2),
    hat_dependent (un l) (un i) (un j) (un k) i2 j2 k2 e⟩

/-- The product of the inner point and a corner. -/
theorem Three.corner (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) (T : Three Y l i j k p q r sp sq sr) :
    0.5 ≤ ⟪Y l, Y j⟫ ∧ ⟪Y l, Y j⟫ < 0.82 := ⟨(T.star hy sep).corner, (T.star hy sep).b1⟩

/-- The height of a plane. -/
theorem Three.height (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) (T : Three Y l i j k p q r sp sq sr) :
    sp < 0.916 ∧ 2 * sp ^ 2 ≤ 1 + ⟪Y l, Y i⟫ ∧ 2 * sp ^ 2 ≤ 1 + ⟪Y l, Y j⟫ := by
  have h {m : Label} (pm : ⟪p, Y m⟫ = sp) : 2 * sp ^ 2 ≤ 1 + ⟪Y l, Y m⟫ := by
    have h := real_inner_le_norm p (Y l + Y m)
    rw [T.ring.hp, one_mul, inner_add_right, T.pl, pm] at h
    have g := norm_add_sq_real (Y l) (Y m)
    rw [hy.2, hy.2] at g
    nlinarith [T.ring.p0, norm_nonneg (Y l + Y m)]
  exact ⟨(T.star hy sep).height, h T.ring.pa, h T.ring.pb⟩

/-- **Two planes at a common corner.** -/
theorem Three.two (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) (T : Three Y l i j k p q r sp sq sr) :
    ⟪p, q⟫ ≤ 0.92 ∧ 0 ≤ sp * sq - (1 + ⟪Y l, Y j⟫) / 2 * ⟪p, q⟫ ∧
      (sp * sq - (1 + ⟪Y l, Y j⟫) / 2 * ⟪p, q⟫) ^ 2 = ((1 + ⟪Y l, Y j⟫) / 2 - sp ^ 2) * ((1 + ⟪Y l, Y j⟫) / 2 - sq ^ 2) := by
  have S := T.star hy sep
  have R := T.ring
  obtain ⟨f, o, fe⟩ := exists_ortho S.hl (hat (Y l) (Y j))
  have F : Long.Frame3 (Y l) (hat (Y l) (Y j)) f := ⟨S.hl, S.hb, o.he, S.lb, o.hxe, by rw [real_inner_comm]; exact fe⟩
  have neg := S.sides F
  have uu := F.unit S.hu; have vv := F.unit S.hv
  rw [S.lu] at uu; rw [S.lv] at vv
  have p2 : 0 < 1 - sp ^ 2 := by nlinarith [R.p0, R.p1]
  have q2 : 0 < 1 - sq ^ 2 := by nlinarith [R.q0, R.q1]
  have pl : ⟪Y l, p⟫ = sp := by rw [real_inner_comm]; exact T.pl
  have ql : ⟪Y l, q⟫ = sq := by rw [real_inner_comm]; exact T.ql
  have hk := hat_inner (hy.2 l) R.hp R.hq (by rw [pl]; linarith) (by rw [ql]; linarith)
  rw [pl, ql, F.inner, S.lu, zero_mul, zero_add] at hk
  have t0 := S.b0; have t1 := S.b1
  have hU := xinc_mul (by linarith [R.p0]) R.p1 (by linarith : 0 ≤ ⟪Y l, Y j⟫) (by linarith)
  have hV := xinc_mul (by linarith [R.q0]) R.q1 (by linarith : 0 ≤ ⟪Y l, Y j⟫) (by linarith)
  rw [← S.ub, real_inner_comm] at hU; rw [← S.vb, real_inner_comm] at hV
  have b1 := S.ub'; have b2 := S.rot.ua'
  have six := S.six
  have k1 := S.ua'; have k2 := S.rot.ub'; have k3 := S.rot.rot.ua'; have k4 := S.rot.rot.ub'
  rw [real_inner_comm] at b1 b2
  rw [real_inner_comm (hat (Y l) (Y j)) (hat (Y l) p), real_inner_comm (hat (Y l) (Y j)) (hat (Y l) q)] at six
  have hρ := Real.sq_sqrt p2.le; have hρ' := Real.sq_sqrt q2.le
  refine ⟨two_low (by linarith [R.p0]) (by linarith [R.q0]) S.height S.rot.height hρ hρ' (Real.sqrt_pos.mpr p2) (Real.sqrt_pos.mpr q2) (by linarith) (by linarith) neg
    (by linarith) (by linarith) (by linarith) hk, ?_⟩
  exact two_real hρ hρ' (Real.sq_sqrt (by nlinarith)) (Real.sqrt_pos.mpr p2) (Real.sqrt_pos.mpr q2) (by linarith) (by linarith) hU hV (by linarith) (by linarith) neg hk

/-- **A plane and the opposite corner.** -/
theorem Three.opp (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) (T : Three Y l i j k p q r sp sq sr) :
    0 ≤ sp * ⟪Y l, Y k⟫ - ⟪p, Y k⟫ ∧ 0.8649 * ((1 - sp ^ 2) * (1 - ⟪Y l, Y k⟫ ^ 2)) ≤ (sp * ⟪Y l, Y k⟫ - ⟪p, Y k⟫) ^ 2 := by
  have S := T.star hy sep
  have R := T.ring
  have pl : ⟪Y l, p⟫ = sp := by rw [real_inner_comm]; exact T.pl
  have p2 : 0 < 1 - sp ^ 2 := by nlinarith [R.p0, R.p1]
  have t2 : 0 < 1 - ⟪Y l, Y k⟫ ^ 2 := by nlinarith [S.c0, S.c1]
  have h := hat_inner (hy.2 l) R.hp (hy.2 k) (by rw [pl]; linarith) (by linarith)
  rw [pl] at h
  have o := S.opposite
  obtain ⟨d, hd⟩ : ∃ d, d = -⟪hat (Y l) p, hat (Y l) (Y k)⟫ := ⟨_, rfl⟩
  have d0 : 0.93 ≤ d := by linarith
  have ρ0 := mul_pos (Real.sqrt_pos.mpr p2) (Real.sqrt_pos.mpr t2)
  have e : sp * ⟪Y l, Y k⟫ - ⟪p, Y k⟫ = d * (√(1 - sp ^ 2) * √(1 - ⟪Y l, Y k⟫ ^ 2)) := by rw [hd, neg_mul, h]; ring
  rw [e]
  refine ⟨mul_nonneg (by linarith) ρ0.le, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt p2.le, Real.sq_sqrt t2.le]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_pos p2 t2).le

/-- **The six incidences.** -/
theorem Three.six (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) (T : Three Y l i j k p q r sp sq sr) :
    xinc sp ⟪Y l, Y i⟫ + xinc sp ⟪Y l, Y j⟫ + xinc sq ⟪Y l, Y j⟫ + xinc sq ⟪Y l, Y k⟫ + xinc sr ⟪Y l, Y k⟫ + xinc sr ⟪Y l, Y i⟫ ≤ 3 := by
  have S := T.star hy sep
  have := S.six
  rw [S.ua, S.ub, S.vb, S.vc, S.wc, S.wa] at this
  linarith

end
end T21.Two
#print axioms T21.Two.Three.corner
#print axioms T21.Two.Three.height
#print axioms T21.Two.Three.two
#print axioms T21.Two.Three.opp
#print axioms T21.Two.Three.six
