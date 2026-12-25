import T21.QuadA
import T21.QuadLane
import T21.QuadScalK

/-! # Four-point certificates, pair classes: soundness of the kernel test `T21/QuadScalK.lean` -/
noncomputable section
namespace T21.Quad
open K

/-- `R0 + R1 x + R2 x^2 + …` -/
def evR : List ℤ → ℝ → ℝ
  | [], _ => 0
  | r :: R, x => r + x * evR R x

theorem nng_iff {z : ℤ} (h : nng z = true) : 0 ≤ z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => cases h
theorem mA_sound {A H : ℤ} : ∀ {p : List ℤ} {c : ℤ} {k : List ℤ → Bool}, mA A H p c k = true → ∃ l, k l = true ∧ ∀ v : ℝ, evR l v = c + (A + H * v) * evR p v
  | [], c, k, h => ⟨[c], h, fun v => by simp [evR]⟩
  | a :: p, c, k, h => by
    replace h : frcZ (Int.add c (Int.mul A a)) (fun x => frcZ (Int.mul H a) fun y => mA A H p y fun l => k (x :: l)) = true := h
    rw [frcZ_eq, frcZ_eq] at h
    obtain ⟨l, h, e⟩ := mA_sound h
    refine ⟨_, h, fun v => ?_⟩
    rw [evR, e v, evR, show Int.add c (Int.mul A a) = c + A * a from rfl, show Int.mul H a = H * a from rfl]
    push_cast; ring
theorem shR_sound {A H K : ℤ} : ∀ {R : List ℤ} {k : ℤ → List ℤ → Bool}, shR A H K R k = true →
    ∃ (s : ℤ) (l : List ℤ), k s l = true ∧ s = K ^ R.length ∧ ∀ v x : ℝ, K * x = A + H * v → evR l v = s * evR R x
  | [], k, h => ⟨1, [], h, by simp, fun v x _ => by simp [evR]⟩
  | r :: R, k, h => by
    replace h : shR A H K R (fun s l => frcZ (Int.mul s K) fun s => frcZ (Int.mul r s) fun c => mA A H l c fun l => k s l) = true := h
    obtain ⟨s, l, h, e, E⟩ := shR_sound h
    rw [frcZ_eq, frcZ_eq] at h
    obtain ⟨l', h, E'⟩ := mA_sound h
    refine ⟨_, l', h, ?_, fun v x hx => ?_⟩
    · rw [show Int.mul s K = s * K from rfl, e, List.length_cons, pow_succ]
    · rw [E' v, E v x hx, ← hx, evR, show Int.mul r (Int.mul s K) = r * (s * K) from rfl, show Int.mul s K = s * K from rfl]
      push_cast; ring
theorem ev7 {l : List ℤ} (h : l.length ≤ 7) (v : ℝ) : evR l v = l.getD 0 0 + l.getD 1 0 * v + l.getD 2 0 * v ^ 2 + l.getD 3 0 * v ^ 3 + l.getD 4 0 * v ^ 4
    + l.getD 5 0 * v ^ 5 + l.getD 6 0 * v ^ 6 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨i, l⟩⟩⟩⟩⟩⟩⟩⟩ <;> first | (simp only [List.length_cons] at h; omega) | (simp [evR]; try ring)

/-- the Taylor polynomial of degree 5 of `(1 - z)^(-1/2)` -/
def tay (z : ℝ) : ℝ := 1 + z / 2 + 3 / 8 * z ^ 2 + 5 / 16 * z ^ 3 + 35 / 128 * z ^ 4 + 63 / 256 * z ^ 5
/-- the Taylor polynomial of degree 5 is a lower bound -/
theorem taylor {z : ℝ} (h1 : -(1 / 2) ≤ z) (h2 : z ≤ 1 / 2) :
    tay z ≤ (Real.sqrt (1 - z))⁻¹ := by
  have p : 0 < 1 - z := by linarith
  have a2 : 0 ≤ z ^ 2 := sq_nonneg z
  have b2 : z ^ 2 ≤ 1 / 4 := by nlinarith
  have a4 : 0 ≤ z ^ 4 := by positivity
  have b4 : z ^ 4 ≤ 1 / 16 := by nlinarith
  have a3 : -(1 / 8) ≤ z ^ 3 := by nlinarith
  have a5 : -(1 / 32) ≤ z ^ 5 := by nlinarith
  have a6 : 0 ≤ z ^ 6 := by positivity
  have hq : tay z = 1 + z / 2 + 3 / 8 * z ^ 2 + 5 / 16 * z ^ 3 + 35 / 128 * z ^ 4 + 63 / 256 * z ^ 5 := rfl
  set q := tay z
  have e : (1 - z) * q ^ 2 = 1 - z ^ 6 * (231 / 512 + 99 / 512 * z + 2079 / 16384 * z ^ 2 + 1540 / 16384 * z ^ 3 + 4851 / 65536 * z ^ 4 + 3969 / 65536 * z ^ 5) := by rw [hq]; ring
  have g : 0 ≤ 231 / 512 + 99 / 512 * z + 2079 / 16384 * z ^ 2 + 1540 / 16384 * z ^ 3 + 4851 / 65536 * z ^ 4 + 3969 / 65536 * z ^ 5 := by linarith
  have le : (1 - z) * q ^ 2 ≤ 1 := by rw [e]; linarith [mul_nonneg a6 g]
  have s := Real.sqrt_pos.mpr p
  rw [← one_div, le_div_iff₀ s]
  refine le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt p.le, one_pow]; linarith) zero_le_one |> fun h => h

theorem ab_eq (z : ℤ) : ((ab z : ℤ) : ℝ) = |(z : ℝ)| := by
  rw [ab, show Int.ofNat (Int.natAbs z) = ((Int.natAbs z : ℕ) : ℤ) from rfl, Int.natCast_natAbs, Int.cast_abs]
theorem posK_sound {f0 f1 f2 f3 f4 f5 f6 : ℤ} (h : posK f0 f1 f2 f3 f4 f5 f6 = true) {v : ℝ} (hv : |v| ≤ 1) :
    0 ≤ (f0 : ℝ) + f1 * v + f2 * v ^ 2 + f3 * v ^ 3 + f4 * v ^ 4 + f5 * v ^ 5 + f6 * v ^ 6 := by
  rw [posK, frcZ_eq, Bool.and_eq_true] at h
  have h1 := nng_iff h.1; have h2 := nng_iff h.2
  change 0 ≤ f0 - ab f1 at h1
  change 0 ≤ f0 - ab f1 + f2 - (ab f3 + ab f4 + (ab f5 + ab f6)) at h2
  have h1 : (0 : ℝ) ≤ f0 - |(f1 : ℝ)| := by rw [← ab_eq]; exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ f0 - |(f1 : ℝ)| + f2 - (|(f3 : ℝ)| + |(f4 : ℝ)| + (|(f5 : ℝ)| + |(f6 : ℝ)|)) := by simp only [← ab_eq]; exact_mod_cast h2
  have v2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  have w2 : 0 ≤ v ^ 2 := sq_nonneg v
  have lin : ∀ f : ℝ, ∀ u : ℝ, |u| ≤ 1 → -|f| ≤ f * u := fun f u hu => by
    have := neg_abs_le (f * u); rw [abs_mul] at this
    nlinarith [abs_nonneg f, abs_nonneg u]
  have pw : ∀ n : ℕ, |v ^ n| ≤ 1 := fun n => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg v) hv
  have t : ∀ (f : ℝ) (n : ℕ), -|f| * v ^ 2 ≤ f * v ^ (n + 2) := fun f n => by
    have := mul_le_mul_of_nonneg_right (lin f _ (pw n)) w2
    rwa [mul_assoc, ← pow_add] at this
  have l1 := lin f1 v hv
  have l3 : -|(f3 : ℝ)| * v ^ 2 ≤ f3 * v ^ 3 := t f3 1
  have l4 : -|(f4 : ℝ)| * v ^ 2 ≤ f4 * v ^ 4 := t f4 2
  have l5 : -|(f5 : ℝ)| * v ^ 2 ≤ f5 * v ^ 5 := t f5 3
  have l6 : -|(f6 : ℝ)| * v ^ 2 ≤ f6 * v ^ 6 := t f6 4
  have a := mul_nonneg w2 h2
  have b := mul_nonneg (sub_nonneg.mpr v2) h1
  linarith

theorem tay_nonneg {z : ℝ} (z1 : -(1 / 2) ≤ z) (z2 : z ≤ 1 / 2) : 0 ≤ tay z := by
  have a2 : 0 ≤ z ^ 2 := sq_nonneg z
  have b2 : z ^ 2 ≤ 1 / 4 := by nlinarith
  have a4 : 0 ≤ z ^ 4 := by positivity
  have a3 : -(1 / 8) ≤ z ^ 3 := by nlinarith
  have b4 : z ^ 4 ≤ 1 / 16 := by nlinarith
  have a5 : -(1 / 32) ≤ z ^ 5 := by nlinarith
  rw [tay]; linarith
theorem en_low {V K P z t : ℝ} (V0 : 0 < V) (K0 : 0 < K) (P0 : 0 ≤ P) (VP : P * P * V ≤ 1329227995784915872903807060280344576000000 * K) (z1 : -(1 / 2) ≤ z) (z2 : z ≤ 1 / 2)
    (u : 2 - 2 * t = V / (1000000 * K) * (1 - z)) : P / 2 ^ 60 * tay z ≤ en t := by
  have g0 : 0 < V / (1000000 * K) := by positivity
  have r : P / 2 ^ 60 ≤ (Real.sqrt (V / (1000000 * K)))⁻¹ := by
    have sp := Real.sqrt_pos.mpr g0
    rw [← one_div, le_div_iff₀ sp]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt g0.le, div_pow, one_pow, div_mul_div_comm, div_le_one (by positivity)]
    nlinarith
  rw [en, u, Real.sqrt_mul g0.le, mul_inv]
  exact mul_le_mul r (taylor z1 z2) (tay_nonneg z1 z2) (inv_nonneg.mpr (Real.sqrt_nonneg _))
theorem tay_mul {V B v z : ℝ} (h : z * V = B * v) :
    256 * V ^ 5 * tay z = 256 * V ^ 5 + 128 * V ^ 4 * (B * v) + 96 * V ^ 3 * (B * v) ^ 2 + 80 * V ^ 2 * (B * v) ^ 3 + 70 * V * (B * v) ^ 4 + 63 * (B * v) ^ 5 := by
  rw [← h, tay]; ring
theorem pt_eq {lo hi C W K A H v x V B z : ℝ} (cW : W = hi - lo) (cC : C = 4000000 - lo - hi) (K0 : 0 < K) (V0 : 0 < V) (hV : V = C * K - W * A) (hB : B = W * H)
    (zV : z * V = B * v) (hx : K * x = A + H * v) : 2 - 2 * ((lo + hi - 2000000 + (hi - lo) * x) / 2000000) = V / (1000000 * K) * (1 - z) := by
  have : V * (1 - z) = K * (C - W * x) := by
    have : V * (1 - z) = V - B * v := by rw [mul_sub, mul_one, mul_comm V z, zV]
    rw [this, hV, hB]; linear_combination W * hx
  rw [div_mul_eq_mul_div, this, cW, cC, mul_comm (1000000 : ℝ) K, mul_div_mul_left _ _ K0.ne']
  ring

/-- the bound at one point -/
def Good (lo hi n : ℕ) (low : ℤ) (R : List ℤ) (x : ℝ) : Prop := (low : ℝ) + evR R x ≤ 2 ^ 60 * n * en ((lo + hi - 2000000 + (hi - lo) * x) / 2000000)

/-- what the kernel test of an interval gives, in real numbers -/
theorem segK_real {W C n low K A H P : ℤ} {R : List ℤ} (hK : 0 < K) (h : segK W C n low K R A H P = true) {v x : ℝ} (hv : |v| ≤ 1) (hx : K * x = A + H * v) :
    ∃ V B s : ℝ, V = C * K - W * A ∧ B = W * H ∧ 0 < s ∧ 0 ≤ V - 1 ∧ 0 ≤ V - 2 * B ∧ P * P * V ≤ 1329227995784915872903807060280344576000000 * K ∧
      0 ≤ n * P * s * (256 * V ^ 5 + 128 * V ^ 4 * (B * v) + 96 * V ^ 3 * (B * v) ^ 2 + 80 * V ^ 2 * (B * v) ^ 3 + 70 * V * (B * v) ^ 4 + 63 * (B * v) ^ 5) - 256 * V ^ 5 * (s * evR R x + low * s) := by
  simp only [segK, frcZ_eq, Bool.and_eq_true] at h
  obtain ⟨⟨V1, VB⟩, VP, h⟩ := h
  have V1 := nng_iff V1; have VB := nng_iff VB; have VP := nng_iff VP
  obtain ⟨s, l, h, hs, E⟩ := shR_sound h
  rw [Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have F := posK_sound h hv
  have E := E v x hx
  rw [ev7 (Nat.le_of_ble_eq_true hl)] at E
  change 0 ≤ C * K - W * A - 1 at V1
  change 0 ≤ C * K - W * A - 2 * (W * H) at VB
  change 0 ≤ 1329227995784915872903807060280344576000000 * K - P * P * (C * K - W * A) at VP
  refine ⟨((C * K - W * A : ℤ) : ℝ), ((W * H : ℤ) : ℝ), s, by push_cast; rfl, by push_cast; rfl, by rw [hs]; push_cast; exact pow_pos (Int.cast_pos.mpr hK) _, by exact_mod_cast V1,
    by exact_mod_cast VB, by exact_mod_cast sub_nonneg.mp VP, ?_⟩
  simp only [show ∀ a b : ℤ, Int.sub a b = a - b from fun _ _ => rfl, show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, show ∀ a b : ℤ, Int.add a b = a + b from fun _ _ => rfl,
    show ∀ a : ℤ, Int.neg a = -a from fun _ => rfl] at F
  generalize C * K - W * A = V at F ⊢
  generalize W * H = B at F ⊢
  rw [← E]
  push_cast at F
  refine F.trans_eq ?_
  ring

theorem segK_sound {lo hi n : ℕ} (h1 : lo < hi) (h2 : hi < 2000000) {low K : ℤ} (hK : 0 < K) {R : List ℤ} {A : ℤ} {H P : ℕ}
    (h : segK (Int.ofNat (hi - lo)) (Int.ofNat (4000000 - (lo + hi))) (Int.ofNat n) low K R A (Int.ofNat H) (Int.ofNat P) = true) {v x : ℝ} (hv : |v| ≤ 1) (hx : K * x = A + H * v) :
    Good lo hi n low R x := by
  have cW : ((Int.ofNat (hi - lo) : ℤ) : ℝ) = hi - lo := by rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_sub h1.le]
  have cC : ((Int.ofNat (4000000 - (lo + hi)) : ℤ) : ℝ) = 4000000 - lo - hi := by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_sub (by omega)]; push_cast; ring
  have cn : ((Int.ofNat n : ℤ) : ℝ) = n := by simp
  have cH : ((Int.ofNat H : ℤ) : ℝ) = H := by simp
  have cP : ((Int.ofNat P : ℤ) : ℝ) = P := by simp
  have W0 : (0 : ℝ) < hi - lo := sub_pos.mpr (Nat.cast_lt.mpr h1)
  obtain ⟨V, B, s, hV, hB, s0, V1, VB, VP, F⟩ := segK_real hK h hv (by rw [cH]; exact hx)
  rw [cn, cP] at F
  rw [cP] at VP
  have K0 : (0 : ℝ) < K := Int.cast_pos.mpr hK
  have V0 : 0 < V := by linarith
  have B0 : 0 ≤ B := by rw [hB, cW, cH]; exact mul_nonneg W0.le (Nat.cast_nonneg H)
  obtain ⟨v1, v2⟩ := abs_le.mp hv
  have Bv1 : -B ≤ B * v := by have := mul_nonneg B0 (by linarith : 0 ≤ v + 1); linarith
  have Bv2 : B * v ≤ B := by have := mul_nonneg B0 (by linarith : 0 ≤ 1 - v); linarith
  have zV : B * v / V * V = B * v := div_mul_cancel₀ _ V0.ne'
  have z1 : -(1 / 2) ≤ B * v / V := by rw [le_div_iff₀ V0]; linarith
  have z2 : B * v / V ≤ 1 / 2 := by rw [div_le_iff₀ V0]; linarith
  have en1 := en_low V0 K0 (Nat.cast_nonneg P) VP z1 z2 (pt_eq cW cC K0 V0 hV hB zV (by rw [cH]; exact hx))
  rw [← tay_mul zV] at F
  generalize tay (B * v / V) = Q at en1 F
  have : 0 ≤ n * P * Q - low - evR R x := by
    by_contra c
    have : 256 * V ^ 5 * s * (n * P * Q - low - evR R x) < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp c)
    linarith
  have m := mul_le_mul_of_nonneg_left en1 (by positivity : (0 : ℝ) ≤ 2 ^ 60 * n)
  unfold Good
  linarith

theorem segs_sound {lo hi n : ℕ} (h1 : lo < hi) (h2 : hi < 2000000) {low K : ℤ} (hK : 0 < K) {R : List ℤ} : ∀ {L : List (ℤ × ℕ × ℕ)} {b : ℤ},
    segs (Int.ofNat (hi - lo)) (Int.ofNat (4000000 - (lo + hi))) (Int.ofNat n) low K R L b = true → ∀ {x : ℝ}, (b : ℝ) ≤ K * x → x < 1 → Good lo hi n low R x
  | [], b, h, x, hb, hx => by
    have h := nng_iff (z := b - K) h
    have h : (K : ℝ) ≤ b := by exact_mod_cast sub_nonneg.mp h
    have K0 : (0 : ℝ) < K := Int.cast_pos.mpr hK
    nlinarith
  | a :: L, b, h, x, hb, hx => by
    replace h : and (nng (Int.sub b (Int.sub a.1 (Int.ofNat a.2.1)))) (and (segK (Int.ofNat (hi - lo)) (Int.ofNat (4000000 - (lo + hi))) (Int.ofNat n) low K R a.1 (Int.ofNat a.2.1) (Int.ofNat a.2.2))
      (frcZ (Int.add a.1 (Int.ofNat a.2.1)) (segs (Int.ofNat (hi - lo)) (Int.ofNat (4000000 - (lo + hi))) (Int.ofNat n) low K R L))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, frcZ_eq] at h
    obtain ⟨c, s, t⟩ := h
    have c := nng_iff c
    change 0 ≤ b - (a.1 - (a.2.1 : ℤ)) at c
    have c : (a.1 : ℝ) - a.2.1 ≤ b := by exact_mod_cast sub_nonneg.mp c
    rcases le_total ((K : ℝ) * x) (a.1 + a.2.1) with g | g
    · rcases Nat.eq_zero_or_pos a.2.1 with e | e
      · refine segK_sound h1 h2 hK s (v := 0) (by simp) ?_
        rw [e] at c g ⊢; push_cast at c g ⊢; linarith
      · have e : (0 : ℝ) < a.2.1 := Nat.cast_pos.mpr e
        refine segK_sound h1 h2 hK s (v := (K * x - a.1) / a.2.1) ?_ (by field_simp; ring)
        rw [abs_le, le_div_iff₀ e, div_le_iff₀ e]; constructor <;> linarith
    · refine segs_sound h1 h2 hK t ?_ hx
      change (((a.1 + (a.2.1 : ℤ) : ℤ)) : ℝ) ≤ K * x
      push_cast; exact g

/-- **One inequality in one variable.** -/
theorem scal_sound {lo hi n : ℕ} {low : ℤ} {R : List ℤ} {w : ℕ × List (ℤ × ℕ × ℕ)} (h : K.scalK lo hi n low R w = true) {x : ℝ} (hx : |x| ≤ 1) :
    (low : ℝ) + evR R x ≤ 2 ^ 60 * n * en ((lo + hi - 2000000 + (hi - lo) * x) / 2000000) := by
  simp only [K.scalK, frc_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  have h1 : lo < hi := Nat.blt_eq.mp h1; have h2 : hi < 2000000 := Nat.blt_eq.mp h2
  have hK : (0 : ℤ) < Int.ofNat (Nat.pow 2 w.1) := by
    change (0 : ℤ) < ((2 ^ w.1 : ℕ) : ℤ); positivity
  obtain ⟨a, b⟩ := abs_le.mp hx
  have K0 : (0 : ℝ) < (Int.ofNat (Nat.pow 2 w.1) : ℤ) := Int.cast_pos.mpr hK
  rcases lt_or_eq_of_le b with b | rfl
  · refine segs_sound h1 h2 hK h ?_ b
    rw [show Int.neg (Int.ofNat (Nat.pow 2 w.1)) = -Int.ofNat (Nat.pow 2 w.1) from rfl]; push_cast; nlinarith
  · -- the right end by continuity
    have cl : ∀ y ∈ Set.Ico (-1 : ℝ) 1, Good lo hi n low R y := fun y hy => segs_sound h1 h2 hK h (by
      rw [show Int.neg (Int.ofNat (Nat.pow 2 w.1)) = -Int.ofNat (Nat.pow 2 w.1) from rfl]; push_cast; nlinarith [hy.1]) hy.2
    have ce : ∀ R : List ℤ, Continuous (evR R) := fun R => by
      induction R with
      | nil => exact continuous_const
      | cons r R ih => exact continuous_const.add (continuous_id.mul ih)
    have hh : (hi : ℝ) < 2000000 := by exact_mod_cast h2
    have c1 : ContinuousWithinAt (fun y : ℝ => (low : ℝ) + evR R y) (Set.Ico (-1) 1) 1 := (continuous_const.add (ce R)).continuousWithinAt
    have c2 : ContinuousWithinAt (fun y : ℝ => 2 ^ 60 * (n : ℝ) * en ((lo + hi - 2000000 + (hi - lo) * y) / 2000000)) (Set.Ico (-1) 1) 1 := by
      refine ContinuousAt.continuousWithinAt (continuousAt_const.mul ?_)
      unfold en
      refine ContinuousAt.inv₀ (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) (Real.sqrt_ne_zero'.mpr ?_)
      ring_nf; linarith
    refine ContinuousWithinAt.closure_le ?_ c1 c2 cl
    rw [closure_Ico (by norm_num)]; exact ⟨by norm_num, le_refl _⟩
end T21.Quad
#print axioms T21.Quad.scal_sound
