import T21.TwoInFun
import T21.TwoInEnergy

/-! S15 from the certificate `Inn.Sound`: the energy of a minimizer with a point `l` inside a 3-cycle `i j k` is at least `U`.
The marks are `l, i, j, k`, the shift of the 17 free points contains in addition the series of the three planes. The square of the shift is
expanded; every product belongs to one of the five checks. -/
noncomputable section
namespace T21.Two
open Finset Zonal CaseGeometry
open scoped RealInnerProductSpace

theorem norm_seven {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x a b c p q r : F) :
    ‖x + a + b + c + p + q + r‖^2 = ⟪x, x⟫ + (⟪a, a⟫ + ⟪b, b⟫ + ⟪c, c⟫) + (⟪p, p⟫ + ⟪q, q⟫ + ⟪r, r⟫) +
      2 * ((⟪a, x⟫ + ⟪b, x⟫ + ⟪c, x⟫) + (⟪a, b⟫ + ⟪b, c⟫ + ⟪c, a⟫) + (⟪p, q⟫ + ⟪q, r⟫ + ⟪r, p⟫) + (⟪x, p⟫ + ⟪x, q⟫ + ⟪x, r⟫) +
        (⟪a, p⟫ + ⟪b, p⟫ + ⟪b, q⟫ + ⟪c, q⟫ + ⟪c, r⟫ + ⟪a, r⟫) + (⟪c, p⟫ + ⟪a, q⟫ + ⟪b, r⟫)) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right]
  rw [real_inner_comm a x, real_inner_comm b x, real_inner_comm c x, real_inner_comm a b, real_inner_comm b c, real_inner_comm c a,
    real_inner_comm p q, real_inner_comm q r, real_inner_comm r p, real_inner_comm x p, real_inner_comm x q, real_inner_comm x r,
    real_inner_comm a p, real_inner_comm b p, real_inner_comm b q, real_inner_comm c q, real_inner_comm c r, real_inner_comm a r,
    real_inner_comm c p, real_inner_comm a q, real_inner_comm b r]
  ring

namespace Inn
variable {E : Inn} {Y : Config}

/-- The shift and the tangent vector of a corner. -/
def Q (E : Inn) (Y : Config) (l a : Label) (n : ℕ) : Feat n := mQ E.D Y (Y l) (fun _ => E.D.ph) a n
def G (E : Inn) (Y : Config) (l a : Label) : T21.V := mG Y (Y l) (fun _ => E.D.ph) a

theorem G_inner (l a z : Label) : ⟪E.G Y l a, Y z⟫ = E.V * (⟪Y l, Y z⟫ - ⟪Y l, Y a⟫ * ⟪Y a, Y z⟫) := mG_inner a z

theorem spd_sq {l a : Label} (h : ⟪Y l, Y a⟫^2 < 1) : spd Y (Y l) (fun _ => E.D.ph) a^2 = E.V^2 * (1 - ⟪Y l, Y a⟫^2) := by
  rw [spd, mul_pow, Real.sq_sqrt (by linarith)]; rfl

theorem spd_inner {l a : Label} (h : ⟪Y l, Y a⟫^2 < 1) (y : T21.V) :
    spd Y (Y l) (fun _ => E.D.ph) a * ⟪toPole (Y l) (Y a), y⟫ = E.V * (⟪Y l, y⟫ - ⟪Y l, Y a⟫ * ⟪Y a, y⟫) := by
  rw [spd, ← real_inner_smul_left, toPole_scale h, real_inner_smul_left, inner_sub_left, real_inner_smul_left]; rfl

theorem Q_feat (hy : ∀ i, ‖Y i‖ = 1) {l a : Label} (h : ⟪Y l, Y a⟫^2 < 1) {y : T21.V} (y1 : ‖y‖ = 1) (n : ℕ) :
    ⟪E.Q Y l a n, feat n y⟫ = E.cp n ⟪Y l, Y a⟫ ⟪Y a, y⟫ ⟪Y l, y⟫ := by
  rw [Q, mQ, mshift_eval (bR E.D) (toPole_ortho (hy l) (hy a) h) y1, spd_inner h, spd_sq h]; rfl

theorem Q_self (hy : ∀ i, ‖Y i‖ = 1) {l a : Label} (h : ⟪Y l, Y a⟫^2 < 1) (n : ℕ) : ⟪E.Q Y l a n, E.Q Y l a n⟫ = E.cost n ⟪Y l, Y a⟫ := by
  rw [Q, mark_inner (hy l) hy h h, real_inner_self_eq_norm_sq, hy a, cost, V]
  congr 1 <;> ring

theorem sep_le (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) {a b : Label} (h : a ≠ b) : 0.6 ≤ ‖Y a - Y b‖ := by
  have := sep a b h
  rw [chord] at this; linarith

/-- The geometry of this part needs only the separation `.60`. -/
theorem weak_sep (sep : ∀ i j, i ≠ j → 0.63 < chord Y i j) : ∀ i j, i ≠ j → 0.60 < chord Y i j :=
  fun i j h => (by norm_num : (0.60 : ℝ) < 0.63).trans (sep i j h)

theorem Sound.freeC (S : E.Sound) (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.63 < chord Y i j) {l a z : Label} (az : a ≠ z)
    (t0 : 0.5 ≤ ⟪Y l, Y a⟫) (t1 : ⟪Y l, Y a⟫ < 0.82) :
    E.zCr ≤ ‖Y a - Y z‖⁻¹ + E.κ * (⟪E.G Y l a, Y z⟫ * ‖Y a - Y z‖⁻¹^3) + ∑ n ∈ Icc 1 15, ⟪E.Q Y l a n, feat n (Y z)⟫ := by
  have un := hy.2
  have h : ⟪Y l, Y a⟫^2 < 1 := by nlinarith
  obtain ⟨n0, n1⟩ := S.vel _ t0 (t1.trans (by norm_num))
  have o := toPole_ortho (un l) (un a) h
  have b := mul_le_mul_of_nonneg_left (ortho_bessel o (un z)) (sq_nonneg (spd Y (Y l) (fun _ => E.D.ph) a))
  rw [← mul_pow, spd_inner h, spd_sq h] at b
  have F := free_sound S.good.hX2 S.good.R0 S.good.S0 S.free (sep a z az).le (chord_le un a z) (inner_eq_chord un a z) n0 n1 b
  refine F.trans_eq ?_
  rw [G_inner]
  congr 1
  exact sum_congr rfl fun n _ => by rw [Q_feat un h (un z)]; rfl

theorem gram_cut {l p y : T21.V} {s t : ℝ} (hl : ‖l‖ = 1) (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) (ls : ⟪p, l⟫ = s) (lt : ⟪l, y⟫ = t) :
    (s * t - ⟪p, y⟫)^2 ≤ (1 - s^2) * (1 - t^2) := by
  have h := real_inner_mul_inner_self_le (p - s • l) (y - t • l)
  have ll : ⟪l, l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl]; norm_num
  have pp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have yy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ll, pp, yy, ls, lt, real_inner_comm p l,
    real_inner_comm l y] at h
  nlinarith only [h]

/-- **The energy inequality of the certificate.** -/
theorem Sound.energy (S : E.Sound) (hY : minimizes Y) (sep' : ∀ i j, i ≠ j → 0.63 < chord Y i j) {l i j k : Label} {p q r : T21.V} {sp sq sr : ℝ}
    (T : Three Y l i j k p q r sp sq sr) : U ≤ T21.energy Y := by
  have hy := hY.1
  have un := hy.2
  have T1 := T.rot; have T2 := T1.rot
  have R := T.ring
  have sep := weak_sep sep'
  obtain ⟨j0, j1⟩ := T.corner hy sep; obtain ⟨k0, k1⟩ := T1.corner hy sep; obtain ⟨i0, i1⟩ := T2.corner hy sep
  obtain ⟨hp, hpi, hpj⟩ := T.height hy sep; obtain ⟨hq, hqj, hqk⟩ := T1.height hy sep; obtain ⟨hr, hrk, hri⟩ := T2.height hy sep
  have sq1 {t : ℝ} (a : 0.5 ≤ t) (b : t < 0.82) : t^2 < 1 := by nlinarith
  have i2 := sq1 i0 i1; have j2 := sq1 j0 j1; have k2 := sq1 k0 k1
  have lp : ⟪Y l, p⟫ = sp := by rw [real_inner_comm]; exact T.pl
  have lq : ⟪Y l, q⟫ = sq := by rw [real_inner_comm]; exact T.ql
  have lr : ⟪Y l, r⟫ = sr := by rw [real_inner_comm]; exact T.rl
  have ll : ⟪Y l, Y l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un l]; norm_num
  have cc : ((({l, i, j, k} : Finset Label)ᶜ).card : ℝ) = 17 := by
    rw [card_compl, card_insert_of_notMem (by simp [T.li, T.lj, T.lk]), card_insert_of_notMem (by simp [T.ij, T.ki.symm]), card_pair T.jk]
    norm_num [Label]
  let W : ∀ n, Feat n := fun n => E.el n • feat n (Y l) + E.Q Y l i n + E.Q Y l j n + E.Q Y l k n + E.u n sp • feat n p +
    E.u n sq • feat n q + E.u n sr • feat n r
  let G' : Label → T21.V := fun a => if a = l then 0 else E.G Y l a
  have gl : G' l = 0 := if_pos rfl
  have gi : G' i = E.G Y l i := if_neg T.li.symm
  have gj : G' j = E.G Y l j := if_neg T.lj.symm
  have gk : G' k = E.G Y l k := if_neg T.lk.symm
  have P0 : 0 < E.D.P := by exact_mod_cast S.good.P0
  have En := shift_energy hY {l, i, j, k} 15 (coefs E.D.P E.D.m) (fun a b ab => by
      rw [hs_serD _ _ 15 S.good.len, inner_eq_chord un]
      refine (resid_sound S.good.hX P0 (by rw [S.good.len]; norm_num) (by norm_num) S.good.ser.1 (chord_pos hy ab) ?_ ?_).le
      · have := sep' a b ab; rw [chord] at this; push_cast; linarith
      · rw [S.good.ser.2]; have := chord_le un a b; push_cast; linarith) W (rhoR E.D)
    (fun n hn => ⟨(S.pay n hn).1, Or.inl (S.pay n hn).2⟩) G' (fun a _ => by
      by_cases h : a = l
      · subst h; rw [gl, inner_zero_left]
      · simp only [G', if_neg h]; rw [G_inner, real_inner_self_eq_norm_sq, un a]; ring)
    E.κ (E.zLr + 3 * E.zCr - (E.u 0 sp + E.u 0 sq + E.u 0 sr)) (fun z hz => by
      have hz : z ≠ l ∧ z ≠ i ∧ z ≠ j ∧ z ≠ k := by simpa using hz
      have pl {n : T21.V} {s : ℝ} (n1 : ‖n‖ = 1) (h : ⟪n, Y z⟫ ≤ s) (s1 : s < 0.916) : -E.u 0 s ≤ ∑ m ∈ Icc 1 15, E.u m s * ⟪feat m n, feat m (Y z)⟫ := by
        refine (S.plane s _ ?_ h s1.le).trans_eq (sum_congr rfl fun m _ => by rw [inner_feat m n1 (un z)])
        have := (abs_le.mp (abs_real_inner_le_norm n (Y z))).1
        rw [n1, un z] at this; linarith
      have a0 := S.freeL ‖Y l - Y z‖ _ (sep_le sep hz.1.symm) (chord_le un l z) (inner_eq_chord un l z)
      have a1 := S.freeC hy sep' hz.2.1.symm i0 i1
      have a2 := S.freeC hy sep' hz.2.2.1.symm j0 j1
      have a3 := S.freeC hy sep' hz.2.2.2.symm k0 k1
      have b1 := pl R.hp (T.ps z) hp
      have b2 := pl R.hq (T.qs z) hq
      have b3 := pl R.hr (T.rs z) hr
      rw [sum_four T.li T.lj T.lk T.ij T.ki.symm T.jk, gl, gi, gj, gk, inner_zero_left]
      simp only [W, inner_add_left, real_inner_smul_left, sum_add_distrib]
      simp only [inner_feat _ (un l) (un z)]
      linarith)
  rw [cc] at En
  simp only [sum_four T.li T.lj T.lk T.ij T.ki.symm T.jk, gl, gi, gj, gk, inner_zero_left, sub_self, norm_zero, inv_zero] at En
  -- the square of the shift
  have N : ∑ n ∈ Icc 1 15, rhoR E.D n * ‖W n‖^2 = ∑ n ∈ Icc 1 15, rhoR E.D n * E.el n^2 +
      (∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n ⟪Y l, Y i⟫ + ∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n ⟪Y l, Y j⟫ + ∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n ⟪Y l, Y k⟫) +
      (∑ n ∈ Icc 1 15, rhoR E.D n * E.u n sp^2 + ∑ n ∈ Icc 1 15, rhoR E.D n * E.u n sq^2 + ∑ n ∈ Icc 1 15, rhoR E.D n * E.u n sr^2) +
      2 * ((∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n ⟪Y l, Y i⟫ ⟪Y l, Y i⟫ 1) + ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n ⟪Y l, Y j⟫ ⟪Y l, Y j⟫ 1) +
          ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n ⟪Y l, Y k⟫ ⟪Y l, Y k⟫ 1)) +
        (∑ n ∈ Icc 1 15, rhoR E.D n * ⟪E.Q Y l i n, E.Q Y l j n⟫ + ∑ n ∈ Icc 1 15, rhoR E.D n * ⟪E.Q Y l j n, E.Q Y l k n⟫ +
          ∑ n ∈ Icc 1 15, rhoR E.D n * ⟪E.Q Y l k n, E.Q Y l i n⟫) +
        (∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sp * E.u n sq * P n ⟪p, q⟫) + ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sq * E.u n sr * P n ⟪q, r⟫) +
          ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sr * E.u n sp * P n ⟪r, p⟫)) +
        (∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n sp * P n sp) + ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n sq * P n sq) +
          ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n sr * P n sr)) +
        (∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sp * E.cp n ⟪Y l, Y i⟫ sp sp) + ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sp * E.cp n ⟪Y l, Y j⟫ sp sp) +
          ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sq * E.cp n ⟪Y l, Y j⟫ sq sq) + ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sq * E.cp n ⟪Y l, Y k⟫ sq sq) +
          ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sr * E.cp n ⟪Y l, Y k⟫ sr sr) + ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sr * E.cp n ⟪Y l, Y i⟫ sr sr)) +
        (∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sp * E.cp n ⟪Y l, Y k⟫ ⟪p, Y k⟫ sp) + ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sq * E.cp n ⟪Y l, Y i⟫ ⟪q, Y i⟫ sq) +
          ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n sr * E.cp n ⟪Y l, Y j⟫ ⟪r, Y j⟫ sr))) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have cl {a : Label} (h : ⟪Y l, Y a⟫^2 < 1) : ⟪E.Q Y l a n, feat n (Y l)⟫ = E.cp n ⟪Y l, Y a⟫ ⟪Y l, Y a⟫ 1 := by
      rw [Q_feat un h (un l), ll, real_inner_comm (Y l) (Y a)]
    have cn {a : Label} {ν : T21.V} {s : ℝ} (ν1 : ‖ν‖ = 1) (h : ⟪Y l, Y a⟫^2 < 1) (h2 : ⟪Y l, ν⟫ = s) : ⟪E.Q Y l a n, feat n ν⟫ = E.cp n ⟪Y l, Y a⟫ ⟪ν, Y a⟫ s := by
      rw [Q_feat un h ν1, h2, real_inner_comm ν (Y a)]
    have on {x : T21.V} (x1 : ‖x‖ = 1) : ⟪feat n x, feat n x⟫ = 1 := by rw [inner_feat n x1 x1, real_inner_self_eq_norm_sq, x1, one_pow, P_one]
    rw [norm_seven]
    simp only [real_inner_smul_left, real_inner_smul_right, on (un l), on R.hp, on R.hq, on R.hr, Q_self un i2, Q_self un j2, Q_self un k2, cl i2, cl j2, cl k2,
      inner_feat n R.hp R.hq, inner_feat n R.hq R.hr, inner_feat n R.hr R.hp, inner_feat n (un l) R.hp, inner_feat n (un l) R.hq, inner_feat n (un l) R.hr,
      lp, lq, lr, cn R.hp i2 lp, cn R.hp j2 lp, cn R.hp k2 lp, cn R.hq i2 lq, cn R.hq j2 lq, cn R.hq k2 lq, cn R.hr i2 lr, cn R.hr j2 lr, cn R.hr k2 lr,
      R.pa, R.pb, R.qb, R.qc, R.rc, R.ra]
    ring
  rw [N] at En
  -- the checks
  have tl {a : Label} (la : l ≠ a) (t0 : 0.5 ≤ ⟪Y l, Y a⟫) (t1 : ⟪Y l, Y a⟫ < 0.82) :=
    S.inner ‖Y l - Y a‖ _ (chord_pos hy la) (inner_eq_chord un l a) t0 t1
  have li := tl T.li i0 i1; have lj := tl T.lj j0 j1; have lk := tl T.lk k0 k1
  have pc {a b : Label} (ab : a ≠ b) (h : 0.2168 ≤ ⟪Y a, Y b⟫) (a0 : 0.5 ≤ ⟪Y l, Y a⟫) (a1 : ⟪Y l, Y a⟫ < 0.82) (b0 : 0.5 ≤ ⟪Y l, Y b⟫)
      (b1 : ⟪Y l, Y b⟫ < 0.82) := S.corners hy ab a0 a1 b0 b1 (sep_le sep ab) (by
        have e := inner_eq_chord un a b
        refine le_of_sq_le_sq ?_ (by norm_num); nlinarith only [e, h])
  have cij := pc T.ij R.ab i0 i1 j0 j1; have cjk := pc T.jk R.bc j0 j1 k0 k1; have cki := pc T.ki R.ca k0 k1 i0 i1
  have op {l i j k : Label} {p q r : T21.V} {sp sq sr : ℝ} (T : Three Y l i j k p q r sp sq sr) :=
    S.opp sp ⟪Y l, Y k⟫ ⟪p, Y k⟫ T.ring.p0 (T.height hy sep).1 (T.rot.corner hy sep).1 (T.rot.corner hy sep).2
      (gram_cut (un l) T.ring.hp (un k) T.pl rfl) (T.opp hy sep).1 (T.opp hy sep).2
  have o1 := op T; have o2 := op T1; have o3 := op T2
  have tw {l i j k : Label} {p q r : T21.V} {sp sq sr : ℝ} (T : Three Y l i j k p q r sp sq sr) :=
    S.two sp sq ⟪Y l, Y j⟫ ⟪p, q⟫ T.ring.p0 (T.height hy sep).1 T.ring.q0 (T.rot.height hy sep).1 (T.corner hy sep).1 (T.corner hy sep).2
      (T.height hy sep).2.2 (T.rot.height hy sep).2.1 (T.two hy sep).1 (T.two hy sep).2.1 (T.two hy sep).2.2
  have w1 := tw T; have w2 := tw T1; have w3 := tw T2
  have g1 := S.one sp _ R.p0 hp i0 i1 hpi; have g2 := S.one sp _ R.p0 hp j0 j1 hpj
  have g3 := S.one sq _ R.q0 hq j0 j1 hqj; have g4 := S.one sq _ R.q0 hq k0 k1 hqk
  have g5 := S.one sr _ R.r0 hr k0 k1 hrk; have g6 := S.one sr _ R.r0 hr i0 i1 hri
  have six := mul_le_mul_of_nonneg_left (T.six hy sep) S.c0
  -- the pairs
  have vl {a : Label} : ⟪E.G Y l a, Y l⟫ = E.V * (1 - ⟪Y l, Y a⟫^2) := by rw [G_inner, ll, real_inner_comm (Y l) (Y a)]; ring
  have m (a b : Label) : mW E.D Y (Y l) (fun _ => E.D.ph) a b = ‖Y a - Y b‖⁻¹ + E.κ * ((⟪E.G Y l a, Y b⟫ + ⟪E.G Y l b, Y a⟫) * ‖Y a - Y b‖⁻¹^3) -
      ∑ n ∈ Icc 1 15, rhoR E.D n * ⟪E.Q Y l a n, E.Q Y l b n⟫ := rfl
  rw [m] at cij cjk cki
  rw [vl, vl, vl, norm_sub_rev (Y i) (Y l), norm_sub_rev (Y j) (Y l), norm_sub_rev (Y k) (Y l), norm_sub_rev (Y j) (Y i), norm_sub_rev (Y k) (Y j),
    norm_sub_rev (Y i) (Y k)] at En
  simp only [baseR] at g1 g2 g3 g4 g5 g6
  norm_num only [zero_mul, mul_zero, add_zero, zero_add] at En
  linarith

end Inn

/-- S15 from the certificate. -/
theorem s15_of (E : Inn) (S : E.Sound) (h7 : S07) (h19 : S19) : S15 := by
  intro Y hY A s member
  obtain ⟨hU, sep⟩ := h7 Y hY
  obtain ⟨sz, adj⟩ := mem_filter.mp member
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp sz).2
  by_contra no
  obtain ⟨l, p, q, r, sp, sq, sr, T⟩ := one_inner hY.1 (Inn.weak_sep sep) (h19 Y hY) A ⟨ij, jk, ik.symm, adj i (by simp) j (by simp) ij,
    adj j (by simp) k (by simp) jk, adj k (by simp) i (by simp) ik.symm⟩ no
  exact absurd (S.energy hY sep T) (not_le.mpr hU)

end T21.Two
#print axioms T21.Two.s15_of
