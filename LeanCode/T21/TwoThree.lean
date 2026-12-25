import T21.TwoNormal
import T21.TwoHeight
import T21.Interface

/-! Three marks in a supporting plane whose height lies between two nodes. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

/-- `q / r³` is for the interpolation between two nodes. The free-point inequality at a node with the height `H` and `s = √(1 - H²)`. -/
def FreeOk (N : ℕ) (g : ℕ → ℕ → ℝ) (lam H s m q Z ρ : ℝ) : Prop :=
  ∀ z X r, z^2 + X^2 ≤ 1 → z ≤ Z → ρ ≤ r → r^2 = 2 - 2*(H*z + s*X) →
    m + q * r⁻¹^3 ≤ ptTerm lam H (H*z + s*X) z r + Sg N g z X

/-- The inequality for one pair of marks, `x` is the cosine of the difference of the azimuths. -/
def PairOk (N : ℕ) (p : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (w τ : ℕ → ℝ) (lam H s m Xm e : ℝ) : Prop :=
  ∀ x, -1 ≤ x → x ≤ Xm → e + ∑ k ∈ range (N+1), τ k * (1 + 2 * Az k 0 x) ≤ (18 / 2 * (18 * p 0 - ∑ l ∈ range (N+1), p l) - U + 54 * m) / 3 +
    (1 + lam * H) / s * (√(2 - 2*x))⁻¹ -
      1 / 2 * ∑ l ∈ Icc 1 N, w l * ∑ k ∈ range (l+1), g l k^2 / wt l k * (1 + 2 * Az k 0 x)

def mixg (t : ℝ) (g h : ℕ → ℕ → ℝ) (l k : ℕ) : ℝ := (1-t) * g l k + t * h l k

theorem Sg_mix (N : ℕ) (t : ℝ) (g h : ℕ → ℕ → ℝ) (z X : ℝ) :
    Sg N (mixg t g h) z X = (1-t) * Sg N g z X + t * Sg N h z X := by
  simp only [Sg, mixg, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring

theorem cost_mix (N : ℕ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (g h : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (hw : ∀ l ∈ Icc 1 N, 0 ≤ w l)
    (x : Fin 3 → ℝ) (hx : ∀ k, 0 ≤ 3 + 2 * ∑ j, Az k 0 (x j)) :
    costN N (mixg t g h) w x ≤ (1-t) * costN N g w x + t * costN N h w x := by
  simp only [costN, mixg, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l hl => sum_le_sum fun k hk => ?_
  have p := wt_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have f := hx k
  rw [mul_sum] at f
  have q : ((1-t) * g l k + t * h l k)^2 ≤ (1-t) * g l k^2 + t * h l k^2 := by
    nlinarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.mpr t1)) (sq_nonneg (g l k - h l k))]
  have c := mul_nonneg (mul_nonneg (hw l hl) (inv_nonneg.mpr p.le)) f
  calc _ = ((1-t) * g l k + t * h l k)^2 * (w l * (wt l k)⁻¹ * (3 + ∑ i, 2 * Az k 0 (x i))) := by ring
    _ ≤ ((1-t) * g l k^2 + t * h l k^2) * (w l * (wt l k)⁻¹ * (3 + ∑ i, 2 * Az k 0 (x i))) := mul_le_mul_of_nonneg_right q c
    _ = _ := by ring

theorem PairOk.sum {N : ℕ} {p : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {w τ : ℕ → ℝ} (hτ : ∀ k, 0 ≤ τ k) {lam H s m Xm e : ℝ}
    (h : PairOk N p g w τ lam H s m Xm e) (x : Fin 3 → ℝ) (nn : ∀ k, 0 ≤ 3 + 2 * ∑ j, Az k 0 (x j)) (h0 : ∀ j, -1 ≤ x j) (h1 : ∀ j, x j ≤ Xm) :
    3 * e ≤ 18 / 2 * (18 * p 0 - ∑ l ∈ range (N+1), p l) - U + 54 * m +
      (1 + lam * H) / s * ∑ j, (√(2 - 2*x j))⁻¹ - 1 / 2 * costN N g w x := by
  have a := h _ (h0 0) (h1 0); have b := h _ (h0 1) (h1 1); have c := h _ (h0 2) (h1 2)
  have e : costN N g w x = ∑ j, ∑ l ∈ Icc 1 N, w l * ∑ k ∈ range (l+1), g l k^2 / wt l k * (1 + 2 * Az k 0 (x j)) := by
    rw [costN, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]; simp
  have f : 0 ≤ ∑ j, ∑ k ∈ range (N+1), τ k * (1 + 2 * Az k 0 (x j)) := by
    rw [sum_comm]
    refine sum_nonneg fun k _ => ?_
    have := mul_nonneg (hτ k) (nn k)
    rw [← mul_sum, sum_add_distrib, ← mul_sum]; simpa using this
  rw [Fin.sum_univ_three] at f
  rw [e, Fin.sum_univ_three, Fin.sum_univ_three]
  linarith

theorem angle_bounds {H s : ℝ} (s0 : 0 < s) (hs : s^2 = 1 - H^2) (H0 : 0 ≤ H) :
    Real.cos (Real.arccos H) = H ∧ Real.sin (Real.arccos H) = s ∧ 0 ≤ Real.arccos H ∧ Real.arccos H ≤ Real.pi / 2 := by
  refine ⟨Real.cos_arccos (by linarith) (by nlinarith), ?_, Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr H0⟩
  rw [Real.sin_arccos, ← hs, Real.sqrt_sq s0.le]

theorem angle_diff {x σ d : ℝ} (x0 : 0 < x) (x1 : x ≤ Real.pi / 2) (h : Real.sin x = σ) (hσ : σ ≤ 1/2)
    (hd : σ ≤ d * (1 - σ^2)) : x ≤ d := by
  have a := Real.mul_le_sin x0.le x1
  rw [h] at a
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_lt_four
  have x2 : x ≤ 2 * σ := by
    have : 2 / Real.pi * x * Real.pi = 2 * x := by field_simp
    have b := mul_le_mul_of_nonneg_right a pi0.le
    rw [this] at b
    have : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi x0 (by linarith)
    rw [h] at this
    nlinarith
  have c := Real.sin_gt_sub_cube x0
  rw [h] at c
  have σ0 : 0 < σ := by linarith
  have e : x^3 / 4 ≤ x * σ^2 := by nlinarith [mul_nonneg x0.le (mul_nonneg (sub_nonneg.mpr x2) (by linarith : 0 ≤ 2 * σ + x))]
  have x3 := pow_pos x0 3
  have g : x * (1 - σ^2) < d * (1 - σ^2) := by linarith
  exact (lt_of_mul_lt_mul_right g (by nlinarith)).le

/-- The interpolation loss of one free point. -/
theorem curv_loss {ρ ρz L d q R : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ ρz) (h2 : ρz ≤ 2) (L0 : 0 ≤ L) (d0 : 0 ≤ d)
    (hq : (1 + 2*d/ρ)^3 * (2 + L * (264/25 + 384/25/ρ)) * d^2 ≤ 8 * q) (R0 : 0 < R) (hR : R ≤ ρz + 2*d) :
    curvM ρz L / 8 * d^2 ≤ q * R⁻¹^3 := by
  have hz : 0 < ρz := h0.trans_le h1
  have e : curvM ρz L = ρz⁻¹^3 * (2 + L * (8 + 32/25*ρz + 384/25/ρz)) := by unfold curvM; field_simp
  have a1 : 2 + L * (8 + 32/25*ρz + 384/25/ρz) ≤ 2 + L * (264/25 + 384/25/ρ) := by
    have : 384/25/ρz ≤ 384/25/ρ := div_le_div_of_nonneg_left (by norm_num) h0 h1
    have := mul_le_mul_of_nonneg_left (by linarith : 8 + 32/25*ρz + 384/25/ρz ≤ 264/25 + 384/25/ρ) L0
    linarith
  have a2 : ρz⁻¹ ≤ (1 + 2*d/ρ) * (ρz + 2*d)⁻¹ := by
    have : 2*d/ρz ≤ 2*d/ρ := div_le_div_of_nonneg_left (by linarith) h0 h1
    have b : ρz⁻¹ = (1 + 2*d/ρz) * (ρz + 2*d)⁻¹ := by field_simp
    rw [b]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a3 : ρz⁻¹^3 ≤ (1 + 2*d/ρ)^3 * (ρz + 2*d)⁻¹^3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) a2 3
  have a4 : (ρz + 2*d)⁻¹^3 ≤ R⁻¹^3 := pow_le_pow_left₀ (by positivity) (inv_anti₀ R0 hR) 3
  have B0 : 0 ≤ 2 + L * (264/25 + 384/25/ρ) := by positivity
  have q0 : 0 ≤ q := by
    have : 0 ≤ (1 + 2*d/ρ)^3 * (2 + L * (264/25 + 384/25/ρ)) * d^2 := by positivity
    linarith
  calc curvM ρz L / 8 * d^2 = ρz⁻¹^3 * (2 + L * (8 + 32/25*ρz + 384/25/ρz)) * (d^2/8) := by rw [e]; ring
    _ ≤ ((1 + 2*d/ρ)^3 * (ρz + 2*d)⁻¹^3) * (2 + L * (264/25 + 384/25/ρ)) * (d^2/8) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul a3 a1 (by positivity) (by positivity)) (by positivity)
    _ = ((1 + 2*d/ρ)^3 * (2 + L * (264/25 + 384/25/ρ)) * d^2) / 8 * (ρz + 2*d)⁻¹^3 := by ring
    _ ≤ q * (ρz + 2*d)⁻¹^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left a4 q0

theorem point_combine {ma mb q Ra Rb Pa Pb Sa Sb P C δ d t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (C0 : 0 ≤ C) (hd : δ^2 ≤ d^2)
    (fa : ma + q * Ra ≤ Pa + Sa) (fb : mb + q * Rb ≤ Pb + Sb)
    (I : (1-t) * Pa + t * Pb - C / 2 * (t * (1-t)) * δ^2 ≤ P) (ca : C / 8 * d^2 ≤ q * Ra) (cb : C / 8 * d^2 ≤ q * Rb) :
    (1-t) * ma + t * mb ≤ P + ((1-t) * Sa + t * Sb) := by
  have t2 := sub_nonneg.mpr t1
  have w1 := mul_le_mul_of_nonneg_left fa t2
  have w2 := mul_le_mul_of_nonneg_left fb t0
  have w3 := mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith : 0 ≤ C / 2) (mul_nonneg t0 t2))
  have w4 : C / 2 * (t * (1-t)) * d^2 ≤ C / 8 * d^2 := by
    have : t * (1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t - 1/2)]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith : 0 ≤ C / 2) (sq_nonneg d))
    linarith
  have ka := mul_le_mul_of_nonneg_left ca t2
  have kb := mul_le_mul_of_nonneg_left cb t0
  linarith

theorem total_pos {ea eb d t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (fina : 15/2 * d^2 < 3 * ea) (finb : 15/2 * d^2 < 3 * eb) :
    0 < (1-t) * (3 * ea) + t * (3 * eb) - 30 * (t * (1-t)) * d^2 := by
  have k1 : t * (1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t - 1/2)]
  have k2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg d)
  rcases eq_or_lt_of_le t0 with h | h
  · subst h; linarith [sq_nonneg d]
  · have k3 := mul_lt_mul_of_pos_left finb h
    have k4 := mul_le_mul_of_nonneg_left fina.le (sub_nonneg.mpr t1)
    linarith

set_option maxHeartbeats 1000000 in
/-- Node `a` has the larger height. -/
theorem no_three {Y : Config} (hY : minimizes Y) (hU : energy Y ≤ U) {n : V} (hn : ‖n‖ = 1) (a : Fin 3 → Label)
    (inj : Function.Injective a) {H ρ0 c : ℝ} (top : ∀ l, ⟪n, Y l⟫ ≤ H) (ha : ∀ j, ⟪n, Y (a j)⟫ = H)
    (sep : ∀ i j, i ≠ j → ρ0 ≤ ‖Y i - Y j‖) (hρ0 : 72 / 125 ≤ ρ0) (side : ∀ j, c ≤ ‖Y (a j) - Y (a (j+1))‖) (c0 : 0 ≤ c)
    {N : ℕ} {p : ℕ → ℝ} (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹) {w τa τb : ℕ → ℝ} (hτa : ∀ k, 0 ≤ τa k) (hτb : ∀ k, 0 ≤ τb k) {ga gb : ℕ → ℕ → ℝ}
    (hw : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ 0 ≤ w l ∧ (1 ≤ p l * w l ∨ ∀ k, ga l k = 0 ∧ gb l k = 0))
    {lam Ha sa ma Za Xa ea Hb sb mb Zb Xb eb ρ d L q : ℝ} (hl : |lam| ≤ L) (hL : L ≤ 1/10)
    (Hb0 : 0 ≤ Hb) (ab : Hb < Ha) (sa0 : 1/2 ≤ sa) (hsa : sa^2 = 1 - Ha^2) (sb0 : 1/2 ≤ sb) (hsb : sb^2 = 1 - Hb^2) (sb1 : sb ≤ 16/25)
    (h0 : Hb ≤ H) (h1 : H ≤ Ha) (za : H ≤ Za) (zb : H ≤ Zb)
    (hσ : sb * Ha - Hb * sa ≤ 1/2) (hd : sb * Ha - Hb * sa ≤ d * (1 - (sb * Ha - Hb * sa)^2)) (hρ : 0 < ρ) (hρd : ρ + d ≤ ρ0)
    (xa : 1 - c^2 / (2 * sb^2) ≤ Xa) (xb : 1 - c^2 / (2 * sb^2) ≤ Xb)
    (fa : FreeOk N ga lam Ha sa ma q Za ρ) (fb : FreeOk N gb lam Hb sb mb q Zb ρ)
    (pa : PairOk N p ga w τa lam Ha sa ma Xa ea) (pb : PairOk N p gb w τb lam Hb sb mb Xb eb)
    (hq : (1 + 2*d/ρ)^3 * (2 + L * (264/25 + 384/25/ρ)) * d^2 ≤ 8 * q) (fina : 15/2 * d^2 < 3 * ea) (finb : 15/2 * d^2 < 3 * eb) : False := by

  have hy := hY.1.2
  have H0 : 0 ≤ H := Hb0.trans h0
  obtain ⟨ca, ta, a0, a1⟩ := angle_bounds (by linarith) hsa (by linarith)
  obtain ⟨cb, tb, b0, b1⟩ := angle_bounds (by linarith) hsb Hb0
  set α := Real.arccos Ha
  set β := Real.arccos Hb
  have pi0 := Real.pi_pos
  have αβ : α < β := by
    by_contra h; push Not at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi b0 (by linarith) h
    rw [ca, cb] at this; linarith
  have Ha1 : Ha ≤ 1 := by nlinarith
  set η := Real.arccos H with hη
  have cη : Real.cos η = H := Real.cos_arccos (by linarith) (by linarith)
  have η0 : α ≤ η := Real.arccos_le_arccos h1
  have η1 : η ≤ β := Real.arccos_le_arccos h0
  have dd : β - α ≤ d := angle_diff (sub_pos.mpr αβ) (by linarith) (by rw [Real.sin_sub, ca, cb, ta, tb]) hσ hd
  have dp : 0 < β - α := sub_pos.mpr αβ
  obtain ⟨t, t0, t1, ht⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ (1-t) * α + t * β = η :=
    ⟨(η - α) / (β - α), div_nonneg (by linarith) dp.le, (div_le_one dp).mpr (by linarith), by field_simp; ring⟩
  have sins : ∀ x ∈ Set.Icc α β, 1/2 ≤ Real.sin x ∧ Real.sin x ≤ 16/25 := fun x hx =>
    ⟨by have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hx.2.trans b1) hx.1; linarith,
     by have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) b1 hx.2; linarith⟩
  set s := Real.sin η with hs
  obtain ⟨s0', s1⟩ := sins η ⟨η0, η1⟩
  have s0 : 0 < s := by linarith
  have ssb : s ≤ sb := by rw [← tb]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) b1 η1
  have s2 : s^2 = 1 - H^2 := by have := Real.sin_sq_add_cos_sq η; rw [cη] at this; linarith
  -- frames
  let e : Fin 3 → V := fun j => s⁻¹ • (Y (a j) - H • n)
  have oe : ∀ j, Ortho n (e j) := fun j => by
    have i1 : ⟪n, Y (a j) - H • n⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, ha, real_inner_self_eq_norm_sq, hn]; ring
    refine ⟨hn, ?_, by rw [real_inner_smul_right, i1, mul_zero]⟩
    have i2 : ‖Y (a j) - H • n‖^2 = s^2 := by
      rw [norm_sub_sq_real, hy, real_inner_smul_right, real_inner_comm, ha, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, s2]; ring
    rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, (pow_left_inj₀ (norm_nonneg _) s0.le two_ne_zero).mp i2, inv_mul_cancel₀ s0.ne']
  have ce : ∀ j, cur n (e j) η = Y (a j) := fun j => by
    rw [cur, cη, ← hs]; simp only [e]
    rw [smul_smul, mul_inv_cancel₀ s0.ne', one_smul]; abel
  have Xe : ∀ j y, (⟪Y (a j), y⟫ - H * ⟪n, y⟫) / s = ⟪e j, y⟫ := fun j y => by
    simp only [e]; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]; field_simp
  set x : Fin 3 → ℝ := fun j => (⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2 with hx
  have xe : ∀ j, x j = ⟪e j, e (j+1)⟫ := fun j => by
    have : ⟪e j, e (j+1)⟫ = s⁻¹ * ⟪e j, Y (a (j+1))⟫ := by
      conv_lhs => rw [show e (j+1) = s⁻¹ • (Y (a (j+1)) - H • n) from rfl]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, show ⟪e j, n⟫ = 0 from (real_inner_comm _ _).trans (oe j).hxe]; ring
    rw [this, ← Xe, ha]; simp only [hx]; field_simp
  have x0 : ∀ j, -1 ≤ x j := fun j => by
    rw [xe]; have := (abs_le.mp (abs_real_inner_le_norm (e j) (e (j+1)))).1
    rwa [(oe j).he, (oe _).he, mul_one] at this
  have jj : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have r2 : ∀ j, ‖Y (a j) - Y (a (j+1))‖^2 = s^2 * (2 - 2 * x j) := fun j => by
    rw [norm_sub_sq_real, hy, hy]; simp only [hx]; field_simp; rw [s2]; ring
  have rx : ∀ j, ‖Y (a j) - Y (a (j+1))‖ = s * √(2 - 2 * x j) := fun j => by
    rw [← Real.sqrt_sq (norm_nonneg (Y (a j) - Y (a (j+1)))), r2, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq s0.le]
  have x1 : ∀ j, x j ≤ 1 - c^2 / (2 * sb^2) := fun j => by
    have q := pow_le_pow_left₀ c0 (side j) 2
    rw [r2] at q
    have z : 0 ≤ 2 - 2 * x j := by
      by_contra h; push Not at h
      have := mul_neg_of_pos_of_neg (pow_pos s0 2) h
      rw [← r2 j] at this; linarith [sq_nonneg ‖Y (a j) - Y (a (j+1))‖]
    have q' : c^2 ≤ sb^2 * (2 - 2 * x j) := q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0.le ssb 2) z)
    rw [le_sub_comm, div_le_iff₀ (by positivity)]; linarith
  have g0 : ∀ j, 9/10 ≤ √(2 - 2 * x j) := fun j => by
    have := sep _ _ (inj.ne (jj j))
    rw [rx] at this
    by_contra h; push Not at h
    have : s * √(2 - 2 * x j) ≤ 16/25 * √(2 - 2 * x j) := mul_le_mul_of_nonneg_right s1 (Real.sqrt_nonneg _)
    linarith
  obtain ⟨E, nn⟩ := normal_energy hY hn a inj s0 s2 ha N p hp (mixg t ga gb) w
    (fun l hl => ⟨(hw l hl).1, (hw l hl).2.2.imp_right fun h k => by rw [mixg, (h k).1, (h k).2]; ring⟩) lam
  change _ - 1 / 2 * costN N _ w x + _ + _ ≤ _ at E
  have C := cost_mix N t0 t1 ga gb w (fun l hl => (hw l hl).2.1) x nn
  have L0 : 0 ≤ L := (abs_nonneg _).trans hl
  have tt : 0 ≤ t * (1-t) := mul_nonneg t0 (by linarith)
  have d2 : (β-α)^2 ≤ d^2 := pow_le_pow_left₀ dp.le dd 2
  -- free points
  have free : ∀ z ∈ (univ.map ⟨a, inj⟩ : Finset Label)ᶜ, 3 * ((1-t) * ma + t * mb) ≤
      ∑ j, markTerm N (mixg t ga gb) lam H s ⟪Y (a j), Y z⟫ ⟪n, Y z⟫ ‖Y (a j) - Y z‖ := by
    intro z hz
    have one : ∀ j, (1-t) * ma + t * mb ≤
        markTerm N (mixg t ga gb) lam H s ⟪Y (a j), Y z⟫ ⟪n, Y z⟫ ‖Y (a j) - Y z‖ := by
      intro j
      have ne : a j ≠ z := fun h => by
        rw [mem_compl, mem_map] at hz; exact hz ⟨j, mem_univ _, h⟩
      have r00 : ρ0 ≤ ‖Y (a j) - Y z‖ := sep _ _ ne
      have r01 : ‖Y (a j) - Y z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hy, hy]; norm_num)
      set ρz := ‖Y (a j) - Y z‖ - d with hρz
      have ρz0 : ρ ≤ ρz := by linarith
      have low : ρz + (β - α) ≤ ‖cur n (e j) ((1-t) * α + t * β) - Y z‖ := by
        rw [ht, ce]; linarith
      have I := height_interp (oe j) (hy z) αβ (hρ.trans_le ρz0) hl (fun x hx => ⟨by linarith [(sins x hx).1], (sins x hx).2⟩) t0 t1 low
      rw [ht, ce, ca, cb, cη] at I
      have B := bessel (oe j) (hy z)
      have ic : ∀ v, ⟪cur n (e j) v, Y z⟫ = Real.cos v * ⟪n, Y z⟫ + Real.sin v * ⟪e j, Y z⟫ := fun v => by
        rw [cur, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have rc : ∀ v, ‖cur n (e j) v - Y z‖^2 = 2 - 2 * (Real.cos v * ⟪n, Y z⟫ + Real.sin v * ⟪e j, Y z⟫) := fun v => by
        rw [norm_sub_sq_real, (oe j).cur, hy, ic]; ring
      have far : ∀ v ∈ Set.Icc α β, ρ ≤ ‖cur n (e j) v - Y z‖ ∧ ‖cur n (e j) v - Y z‖ ≤ ρz + 2*d := fun v hv => by
        have q := cur_dist (oe j) ((1-t) * α + t * β) v
        have q' : |(1-t) * α + t * β - v| ≤ β - α := by
          rw [ht]; exact abs_le.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩
        have q1 := norm_sub_le_norm_sub_add_norm_sub (cur n (e j) ((1-t) * α + t * β)) (cur n (e j) v) (Y z)
        have q2 := norm_sub_le_norm_sub_add_norm_sub (cur n (e j) v) (cur n (e j) ((1-t) * α + t * β)) (Y z)
        rw [norm_sub_rev (cur n (e j) v) (cur n (e j) ((1-t) * α + t * β))] at q2
        have q3 : ‖cur n (e j) ((1-t) * α + t * β) - Y z‖ = ρz + d := by rw [ht, ce]; ring
        constructor <;> linarith

      have Fa := fa _ _ _ B ((top z).trans za) (far α ⟨le_rfl, αβ.le⟩).1 (by rw [rc, ca, ta])
      have Fb := fb _ _ _ B ((top z).trans zb) (far β ⟨αβ.le, le_rfl⟩).1 (by rw [rc, cb, tb])
      rw [ic, ic, ca, cb, ta, tb] at I
      have mk : markTerm N (mixg t ga gb) lam H s ⟪Y (a j), Y z⟫ ⟪n, Y z⟫ ‖Y (a j) - Y z‖ =
          ptTerm lam H ⟪Y (a j), Y z⟫ ⟪n, Y z⟫ ‖Y (a j) - Y z‖ + ((1-t) * Sg N ga ⟪n, Y z⟫ ⟪e j, Y z⟫ + t * Sg N gb ⟪n, Y z⟫ ⟪e j, Y z⟫) := by
        rw [markTerm, Xe, Sg_mix, ptTerm]
      rw [mk]
      have cl := fun v hv => curv_loss hρ ρz0 (by linarith : ρz ≤ 2) L0 (dp.le.trans dd) hq (hρ.trans_le (far v hv).1) (far v hv).2
      exact point_combine t0 t1 (by have := hρ.trans_le ρz0; unfold curvM; positivity) d2 Fa Fb I
        (cl α ⟨le_rfl, αβ.le⟩) (cl β ⟨αβ.le, le_rfl⟩)
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) => one j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  have FS := sum_le_sum free
  rw [sum_const, show ((univ.map ⟨a, inj⟩ : Finset Label)ᶜ).card = 18 by rw [card_compl, card_map]; rfl, nsmul_eq_mul] at FS
  push_cast at FS
  -- pairs
  have PI := pair_interp αβ (hl.trans hL) (fun x hx => (sins x hx).1) t0 t1
  rw [ht, ca, cb, ta, tb, cη, ← hs] at PI
  have S : (1 + lam * H) * ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ = (1 + lam * H) / s * ∑ j, (√(2 - 2 * x j))⁻¹ := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [rx, mul_inv]; field_simp
  set T := ∑ j, (√(2 - 2 * x j))⁻¹
  have T0 : 0 ≤ T := sum_nonneg fun j _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have T1 : T ≤ 10/3 := by
    have : ∀ j ∈ (univ : Finset (Fin 3)), (√(2 - 2 * x j))⁻¹ ≤ 10/9 := fun j _ => by
      have := inv_anti₀ (by norm_num) (g0 j); norm_num at this; linarith
    have := sum_le_sum this
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this; linarith
  have P1 := mul_le_mul_of_nonneg_right PI T0
  have PA := pa.sum hτa x nn x0 fun j => (x1 j).trans xa
  have PB := pb.sum hτb x nn x0 fun j => (x1 j).trans xb
  have w1 := mul_le_mul_of_nonneg_left PA (sub_nonneg.mpr t1)
  have w2 := mul_le_mul_of_nonneg_left PB t0
  have w3 : 18 / 2 * (t * (1-t)) * (β-α)^2 * T ≤ 30 * (t * (1-t)) * d^2 := by
    have := mul_le_mul_of_nonneg_left d2 tt
    calc _ = 9 * (t * (1-t) * (β-α)^2) * T := by ring
      _ ≤ 9 * (t * (1-t) * d^2) * (10/3) := mul_le_mul (by linarith) T1 T0 (by positivity)
      _ = _ := by ring
  have f : 0 < (1-t) * (3 * ea) + t * (3 * eb) - 30 * (t * (1-t)) * d^2 := total_pos t0 t1 fina finb
  rw [S] at E
  linarith

end T21.Two
