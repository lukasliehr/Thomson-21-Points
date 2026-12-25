import T21.FaceFun
import T21.FaceKernel2

/-! # The quotient in the terms with `μ` -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

/-- `(r2² + r3² - r1²) / (r2 r3)` for the products `x, y, z`. -/
def quo (x y z : ℝ) : ℝ := ((2 - 2 * y) + (2 - 2 * z) - (2 - 2 * x)) / √((2 - 2 * y) * (2 - 2 * z))

theorem quo_swap (x y z : ℝ) : quo x z y = quo x y z := by
  unfold quo; rw [mul_comm (2 - 2 * z), add_comm (2 - 2 * z)]

theorem quo_curved {x z a b Yh Zh P q : ℝ} (hab : a < b) (hY : 0 < Yh) (hZ : 0 < Zh) (hb : Yh ≤ 2 - 2 * b) (hz : Zh ≤ 2 - 2 * z)
    (hP : 0 ≤ P) (hx : (2 - 2 * x) - Zh ≤ P) (hq : 0 < q) (h : q ^ 2 ≤ Yh * Zh) :
    Curved (fun y => -quo x y z) a b ((Yh + 3 * P) / (Yh ^ 2 * q)) := by
  have Zp : 0 < 2 - 2 * z := hZ.trans_le hz
  have p : ∀ t ∈ Set.Icc a b, Yh ≤ 2 - 2 * t := fun t ht => by linarith [ht.2]
  show Curved (fun y => -(((2 - 2 * y) + (2 - 2 * z) - (2 - 2 * x)) / √((2 - 2 * y) * (2 - 2 * z)))) a b _
  generalize 2 - 2 * z = Z at *
  have dY : ∀ t, HasDerivAt (fun t : ℝ => 2 - 2 * t) (-2) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
  have key : ∀ t ∈ Set.Icc a b, 0 < √((2 - 2 * t) * Z) ∧ √((2 - 2 * t) * Z) ^ 2 = (2 - 2 * t) * Z := fun t ht => by
    have := mul_pos (hY.trans_le (p t ht)) Zp
    exact ⟨sqrt_pos.mpr this, sq_sqrt this.le⟩
  have dS : ∀ t ∈ Set.Icc a b, HasDerivAt (fun t : ℝ => √((2 - 2 * t) * Z)) (-Z / √((2 - 2 * t) * Z)) t := fun t ht => by
    have := mul_pos (hY.trans_le (p t ht)) Zp
    refine (((dY t).mul_const Z).sqrt this.ne').congr_deriv ?_
    have := (key t ht).1
    field_simp
  refine curved_of_deriv hab (f1 := fun t => Z * ((2 - 2 * t) - Z + (2 - 2 * x)) / √((2 - 2 * t) * Z) ^ 3)
    (f2 := fun t => Z ^ 2 * ((2 - 2 * t) + 3 * ((2 - 2 * x) - Z)) / √((2 - 2 * t) * Z) ^ 5) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨s, e⟩ := key t ht
    refine ((((dY t).add_const Z).sub_const (2 - 2 * x)).div (dS t ht) s.ne').neg.congr_deriv ?_
    generalize √((2 - 2 * t) * Z) = S at *
    generalize 2 - 2 * t = Y at *
    field_simp
    linear_combination (2 * Z * 0 + 2) * e
  · obtain ⟨s, e⟩ := key t ht
    have d := (((((dY t).sub_const Z).add_const (2 - 2 * x)).const_mul Z).div ((dS t ht).pow 3) (pow_pos s 3).ne')
    refine d.congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    generalize √((2 - 2 * t) * Z) = S at *
    generalize 2 - 2 * t = Y at *
    field_simp
    linear_combination (-2) * e
  · obtain ⟨s, e⟩ := key t ht
    have Y0 := p t ht
    have qS : q ≤ √((2 - 2 * t) * Z) := le_sqrt_of_sq_le (h.trans (mul_le_mul Y0 hz hZ.le (hY.le.trans Y0)))
    show Z ^ 2 * ((2 - 2 * t) + 3 * ((2 - 2 * x) - Z)) / √((2 - 2 * t) * Z) ^ 5 ≤ _
    generalize √((2 - 2 * t) * Z) = S at *
    generalize 2 - 2 * t = Y at *
    have Yp := hY.trans_le Y0
    have r : Z ^ 2 * (Y + 3 * ((2 - 2 * x) - Z)) / S ^ 5 = (Y + 3 * ((2 - 2 * x) - Z)) / (Y ^ 2 * S) := by
      rw [show S ^ 5 = (S ^ 2) ^ 2 * S by ring, e]; field_simp
    rw [r]
    have h1 : (Y + 3 * ((2 - 2 * x) - Z)) / (Y ^ 2 * S) ≤ (Y + 3 * P) / (Y ^ 2 * S) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (Y + 3 * P) / (Y ^ 2 * S) = 1 / (Y * S) + 3 * P / (Y ^ 2 * S) := by field_simp
    have h3 : (Yh + 3 * P) / (Yh ^ 2 * q) = 1 / (Yh * q) + 3 * P / (Yh ^ 2 * q) := by field_simp
    refine h1.trans ?_
    rw [h2, h3]
    exact add_le_add (div_le_div₀ zero_le_one le_rfl (by positivity) (mul_le_mul Y0 qS hq.le Yp.le))
      (div_le_div₀ (by positivity) le_rfl (by positivity) (mul_le_mul (pow_le_pow_left₀ hY.le Y0 2) qS hq.le (by positivity)))

theorem comp_eq {x : ℕ} (h : x ≤ 16384) : ((Nat.sub 16384 x : ℕ) : ℝ) = 16384 * (1 - x / 16384) := by
  rw [sub_eq h]; push_cast; ring

/-- The test in real numbers. `D`, `c1`, `c2` are the rounded quotients. -/
theorem quoCore_nat {s sh X Y Z Yh Zh wb wc T : ℕ} (H : quoCore s sh X Y Z Yh Zh wb wc T = true) :
    1 ≤ sh ∧ sh * sh ≤ Yh * Zh * 1073741824 ∧ ∃ c1 c2 D : ℕ,
      (((Yh + 3 * (X - Zh)) * (wb * wb) * 1073741824 : ℕ) : ℝ) / (Yh * Yh * sh : ℕ) ≤ c1 + 1 ∧
      (((Zh + 3 * (X - Yh)) * (wc * wc) * 1073741824 : ℕ) : ℝ) / (Zh * Zh * sh : ℕ) ≤ c2 + 1 ∧
      ((X ≤ Y + Z ∧ 1 ≤ s ∧ s * s ≤ Y * Z * 1073741824 ∧ (((Y + Z - X) * 34359738368 : ℕ) : ℝ) / s ≤ D + 1 ∧
          T + (D + 1 + (c1 + 1 + (c2 + 1))) ≤ 4194304) ∨
        (Y + Z ≤ X ∧ Y * Z * 1073741824 ≤ (s + 1) * (s + 1) ∧ (D : ℝ) ≤ ((X - (Y + Z)) * 34359738368 : ℕ) / ((s + 1 : ℕ) : ℝ) ∧
          T + (c1 + 1 + (c2 + 1)) ≤ 4194304 + D)) := by
  have H' : (Nat.ble 1 sh && (Nat.ble (sh * sh) (Yh * Zh * 1073741824) &&
      (cond (Nat.ble X (Y + Z))
        (Nat.ble 1 s && (Nat.ble (s * s) (Y * Z * 1073741824) && Nat.ble (T + (((Y + Z - X) * 34359738368) / s + 1 +
          ((Yh + 3 * (X - Zh)) * (wb * wb) * 1073741824 / (Yh * Yh * sh) + 1 + ((Zh + 3 * (X - Yh)) * (wc * wc) * 1073741824 / (Zh * Zh * sh) + 1)))) 4194304))
        (Nat.ble (Y * Z * 1073741824) ((s + 1) * (s + 1)) && Nat.ble (T +
          ((Yh + 3 * (X - Zh)) * (wb * wb) * 1073741824 / (Yh * Yh * sh) + 1 + ((Zh + 3 * (X - Yh)) * (wc * wc) * 1073741824 / (Zh * Zh * sh) + 1)))
          (4194304 + (X - (Y + Z)) * 34359738368 / (s + 1)))))) = true := H
  clear H
  have dv : ∀ n d : ℕ, (n : ℝ) / (d : ℕ) ≤ ((n / d : ℕ) : ℝ) + 1 := div_ge
  have d1 := dv ((Yh + 3 * (X - Zh)) * (wb * wb) * 1073741824) (Yh * Yh * sh)
  have d2 := dv ((Zh + 3 * (X - Yh)) * (wc * wc) * 1073741824) (Zh * Zh * sh)
  have d3 := dv ((Y + Z - X) * 34359738368) s
  have d4 := @Nat.cast_div_le ℝ _ _ _ ((X - (Y + Z)) * 34359738368) (s + 1)
  rw [Bool.and_eq_true, Bool.and_eq_true] at H'
  obtain ⟨h1, h2, h3⟩ := H'
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, ?_⟩
  cases l : Nat.ble X (Y + Z)
  · rw [l, cond_false, Bool.and_eq_true] at h3
    have l' : Y + Z ≤ X := by by_contra n; rw [Nat.ble_eq_true_of_le (by omega)] at l; simp at l
    exact ⟨_, _, _, d1, d2, .inr ⟨l', Nat.le_of_ble_eq_true h3.1, d4, Nat.le_of_ble_eq_true h3.2⟩⟩
  · rw [l, cond_true, Bool.and_eq_true, Bool.and_eq_true] at h3
    exact ⟨_, _, _, d1, d2, .inl ⟨Nat.le_of_ble_eq_true l, Nat.le_of_ble_eq_true h3.1, Nat.le_of_ble_eq_true h3.2.1, d3,
      Nat.le_of_ble_eq_true h3.2.2⟩⟩

/-- The value of the quotient against the table. -/
theorem quo_value {s X Y Z : ℝ} {T e1 e2 D : ℝ} (hY : 0 < Y) (hZ : 0 < Z) (s0 : 0 ≤ s)
    (h : (0 ≤ Y + Z - X ∧ 0 < s ∧ s * s ≤ Y * Z * 1073741824 ∧ (Y + Z - X) * 34359738368 / s ≤ D + 1 ∧ T + (D + 1 + (e1 + e2)) ≤ 4194304) ∨
      (0 ≤ X - (Y + Z) ∧ Y * Z * 1073741824 ≤ (s + 1) * (s + 1) ∧ D ≤ (X - (Y + Z)) * 34359738368 / (s + 1) ∧ T + (e1 + e2) ≤ 4194304 + D)) :
    (T - 4194304) / 2 ^ 20 ≤ -((Y + Z - X) / √(Y * Z)) - e1 / 2 ^ 20 - e2 / 2 ^ 20 := by
  have YZ : 0 < Y * Z := by positivity
  have rp := sqrt_pos.mpr YZ
  rcases h with ⟨l, s1, k1, k2, k3⟩ | ⟨l, k1, k2, k3⟩
  · have r : s / 2 ^ 15 ≤ √(Y * Z) := by
      refine le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc s ^ 2 = s * s := by ring
        _ ≤ Y * Z * 1073741824 := k1
        _ = _ := by ring
    have g1 : (Y + Z - X) / √(Y * Z) ≤ (Y + Z - X) * 34359738368 / s / 2 ^ 20 := by
      rw [div_div, div_le_div_iff₀ rp (by positivity)]
      have := mul_le_mul_of_nonneg_left r l
      calc (Y + Z - X) * (s * 2 ^ 20) = ((Y + Z - X) * (s / 2 ^ 15)) * 34359738368 := by ring
        _ ≤ ((Y + Z - X) * √(Y * Z)) * 34359738368 := mul_le_mul_of_nonneg_right this (by norm_num)
        _ = _ := by ring
    have g2 := div_le_div_of_nonneg_right k2 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
    refine le_trans ?_ (sub_le_sub_right (sub_le_sub_right (neg_le_neg (g1.trans g2)) _) _)
    rw [← neg_div, ← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have r : √(Y * Z) ≤ (s + 1) / 2 ^ 15 := by
      rw [sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      calc Y * Z * (2 ^ 15) ^ 2 = Y * Z * 1073741824 := by ring
        _ ≤ (s + 1) * (s + 1) := k1
        _ = _ := by ring
    have g1 : (X - (Y + Z)) * 34359738368 / (s + 1) / 2 ^ 20 ≤ (X - (Y + Z)) / √(Y * Z) := by
      rw [div_div, div_le_div_iff₀ (by positivity) rp]
      have := mul_le_mul_of_nonneg_left r l
      calc (X - (Y + Z)) * 34359738368 * √(Y * Z) = ((X - (Y + Z)) * √(Y * Z)) * 34359738368 := by ring
        _ ≤ ((X - (Y + Z)) * ((s + 1) / 2 ^ 15)) * 34359738368 := mul_le_mul_of_nonneg_right this (by norm_num)
        _ = _ := by ring
    have g2 := div_le_div_of_nonneg_right k2 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
    have e : -((Y + Z - X) / √(Y * Z)) = (X - (Y + Z)) / √(Y * Z) := by ring
    rw [e]
    refine le_trans ?_ (sub_le_sub_right (sub_le_sub_right (g2.trans g1) _) _)
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The correction in one direction. -/
theorem quo_corr {Yh P w sh c : ℝ} (hY : 0 < Yh) (hs : 0 < sh) (h : (Yh + 3 * P) * (w * w) * 1073741824 / (Yh * Yh * sh) ≤ c) :
    (2 * Yh / 16384 + 3 * (2 * P / 16384)) / ((2 * Yh / 16384) ^ 2 * (2 * sh / 2 ^ 15 / 16384)) * ((w / 16384) ^ 2 / 8) ≤ c / 2 ^ 20 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  field_simp; norm_num; ring

theorem quo_sound {x : ℕ} {a b c : Nd} {T h : ℕ} (hx : x < 16384) (nb : b.l ≤ b.x ∧ b.x ≤ b.h ∧ b.h < 16384)
    (nc : c.l ≤ c.x ∧ c.x ≤ c.h ∧ c.h < 16384) (H : quoOK x b c T h = true) :
    Low (fun _ y z => -quo (x / 16384) y z) a b c (((T : ℝ) - 4194304) / 2 ^ 20) := by
  have H := quoCore_nat (show quoCore _ _ _ _ _ _ _ _ _ _ = true from H)
  generalize Nat.mod h 4294967296 = s at H
  generalize Nat.shiftRight h 32 = sh at H
  have eX := comp_eq hx.le
  have eY := comp_eq (x := b.x) (by omega)
  have eZ := comp_eq (x := c.x) (by omega)
  have eYh := comp_eq (x := b.h) (by omega)
  have eZh := comp_eq (x := c.h) (by omega)
  have pY : 0 < Nat.sub 16384 b.x := Nat.sub_pos_of_lt (by omega)
  have pZ : 0 < Nat.sub 16384 c.x := Nat.sub_pos_of_lt (by omega)
  have pYh : 0 < Nat.sub 16384 b.h := Nat.sub_pos_of_lt (by omega)
  have pZh : 0 < Nat.sub 16384 c.h := Nat.sub_pos_of_lt (by omega)
  have by1 : ∀ t ∈ Dc b, 2 * (Nat.sub 16384 b.h : ℕ) / 16384 ≤ 2 - 2 * t := fun t ht => by
    rw [eYh]; linarith [ht.2]
  have cy1 : ∀ t ∈ Dc c, 2 * (Nat.sub 16384 c.h : ℕ) / 16384 ≤ 2 - 2 * t := fun t ht => by
    rw [eZh]; linarith [ht.2]
  have vX : (2 - 2 * (x / 16384 : ℝ)) = 2 * (Nat.sub 16384 x : ℕ) / 16384 := by rw [eX]; ring
  have vY : (2 - 2 * (b.x / 16384 : ℝ)) = 2 * (Nat.sub 16384 b.x : ℕ) / 16384 := by rw [eY]; ring
  have vZ : (2 - 2 * (c.x / 16384 : ℝ)) = 2 * (Nat.sub 16384 c.x : ℕ) / 16384 := by rw [eZ]; ring
  generalize Nat.sub 16384 x = X at *
  generalize Nat.sub 16384 b.x = Y at *
  generalize Nat.sub 16384 c.x = Z at *
  generalize Nat.sub 16384 b.h = Yh at *
  generalize Nat.sub 16384 c.h = Zh at *
  clear eX eY eZ eYh eZh
  obtain ⟨h1, h2, c1, c2, D, d1, d2, h3⟩ := H
  have sp : (0 : ℝ) < sh := by exact_mod_cast h1
  have Yp : (0 : ℝ) < Y := by exact_mod_cast pY
  have Zp : (0 : ℝ) < Z := by exact_mod_cast pZ
  have Yhp : (0 : ℝ) < Yh := by exact_mod_cast pYh
  have Zhp : (0 : ℝ) < Zh := by exact_mod_cast pZh
  have h2' : (sh : ℝ) * sh ≤ Yh * Zh * 1073741824 := by exact_mod_cast h2
  have P1 : (X : ℝ) - Zh ≤ (X - Zh : ℕ) := sub_ge X Zh
  have P2 : (X : ℝ) - Yh ≤ (X - Yh : ℕ) := sub_ge X Yh
  generalize X - Zh = Pc at *
  generalize X - Yh = Pb at *
  have q2 : (2 * (sh : ℝ) / 2 ^ 15 / 16384) ^ 2 ≤ 2 * Yh / 16384 * (2 * Zh / 16384) := by
    have : (2 * (sh : ℝ) / 2 ^ 15 / 16384) ^ 2 = sh * sh * (4 / 16384 ^ 2) / 1073741824 := by ring
    rw [this, div_le_iff₀ (by norm_num)]
    calc (sh : ℝ) * sh * (4 / 16384 ^ 2) ≤ Yh * Zh * 1073741824 * (4 / 16384 ^ 2) := mul_le_mul_of_nonneg_right h2' (by positivity)
      _ = _ := by ring
  have C1 : ∀ z ∈ Dc c, Pays (fun y => -quo (x / 16384) y z) b
      ((2 * Yh / 16384 + 3 * (2 * Pc / 16384)) / ((2 * Yh / 16384) ^ 2 * (2 * (sh : ℝ) / 2 ^ 15 / 16384))) := fun z hz s t st _ ht =>
    quo_curved st (by positivity) (by positivity) (by have := by1 (b.h / 16384) ⟨div_le_div_of_nonneg_right
        (by exact_mod_cast nb.1.trans nb.2.1) (by norm_num), le_rfl⟩; linarith) (cy1 z hz) (by positivity)
      (by rw [vX, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)) (by positivity) q2
  have C2 : ∀ y ∈ Dc b, Pays (fun z => -quo (x / 16384) y z) c
      ((2 * Zh / 16384 + 3 * (2 * Pb / 16384)) / ((2 * Zh / 16384) ^ 2 * (2 * (sh : ℝ) / 2 ^ 15 / 16384))) := fun y hy s t st _ ht => by
    have := quo_curved (x := x / 16384) (z := y) st (Yh := 2 * Zh / 16384) (Zh := 2 * Yh / 16384) (P := 2 * Pb / 16384)
      (q := 2 * (sh : ℝ) / 2 ^ 15 / 16384) (by positivity) (by positivity) (by
        have := cy1 (c.h / 16384) ⟨div_le_div_of_nonneg_right (by exact_mod_cast nc.1.trans nc.2.1) (by norm_num), le_rfl⟩; linarith)
      (by1 y hy) (by positivity) (by rw [vX, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)) (by positivity)
      (by rw [mul_comm (2 * (Zh : ℝ) / 16384)]; exact q2)
    simp only [quo_swap] at this; exact this
  refine ⟨0, _, _, ⟨le_rfl, by positivity, by positivity⟩, fun y _ z _ s t st _ _ t' ht' => ?_, fun _ _ => C1, fun _ _ => C2, ?_⟩
  · unfold lerp; linarith
  push_cast at d1 d2
  have e1 := quo_corr (w := b.w) Yhp sp d1
  have e2 := quo_corr (w := c.w) Zhp sp d2
  have val : quo (x / 16384) (b.x / 16384) (c.x / 16384) = ((Y : ℝ) + Z - X) / √(Y * Z) := by
    unfold quo
    rw [vX, vY, vZ, show (2 * Y / 16384 * (2 * Z / 16384) : ℝ) = Y * Z * (2 / 16384) ^ 2 by ring, sqrt_mul' _ (by positivity),
      sqrt_sq (by norm_num)]
    field_simp
  have g := quo_value (s := s) (X := X) (Y := Y) (Z := Z) (T := T) (e1 := c1 + 1) (e2 := c2 + 1) (D := D) Yp Zp (Nat.cast_nonneg s) (by
    rcases h3 with ⟨l, k0, k1, k2, k3⟩ | ⟨l, k1, k2, k3⟩
    · have l' : (X : ℝ) ≤ ((Y + Z : ℕ) : ℝ) := by exact_mod_cast l
      have k1' : ((s * s : ℕ) : ℝ) ≤ ((Y * Z * 1073741824 : ℕ) : ℝ) := by exact_mod_cast k1
      have k3' : ((T + (D + 1 + (c1 + 1 + (c2 + 1))) : ℕ) : ℝ) ≤ ((4194304 : ℕ) : ℝ) := by exact_mod_cast k3
      push_cast [Nat.cast_sub l] at l' k1' k2 k3'
      exact .inl ⟨by linarith, by exact_mod_cast k0, k1', k2, k3'⟩
    · have l' : ((Y + Z : ℕ) : ℝ) ≤ X := by exact_mod_cast l
      have k1' : ((Y * Z * 1073741824 : ℕ) : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast k1
      have k3' : ((T + (c1 + 1 + (c2 + 1)) : ℕ) : ℝ) ≤ ((4194304 + D : ℕ) : ℝ) := by exact_mod_cast k3
      push_cast [Nat.cast_sub l] at l' k1' k2 k3'
      exact .inr ⟨by linarith, k1', k2, k3'⟩)
  show _ ≤ -quo (x / 16384) (b.x / 16384) (c.x / 16384) - 0 * _ - _ - _
  rw [val]; linarith

/-- The term with a piecewise linear factor `m ≥ 0`. -/
theorem Tri.quot {L1 L2 L3 : List Nd} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {m : ℕ → ℝ} (hm : ∀ a, 0 ≤ m a)
    {v : ℕ → ℕ → ℕ → ℝ} (h : Corners i j k fun a b c => Low (fun _ y z => -quo (pt L1 a) y z) (nd L1 a) (nd L2 b) (nd L3 c) (v a b c))
    {ρ d : ℝ} (hρ : 0 < ρ) (h2 : ρ ≤ 2 - 2 * pt L2 (j+1)) (h3 : ρ ≤ 2 - 2 * pt L3 (k+1)) (hd : 0 ≤ d) (hd' : m i - m (i+1) ≤ d) :
    Tri L1 L2 L3 i j k (fun x y z => -(plf L1 m x * quo x y z)) (fun a b c => m a * v a b c)
      (4 * d / ((pt L1 (i+1) - pt L1 i) * ρ)) 0 0 := fun x hx y hy z hz => by
  have Yp : ρ ≤ 2 - 2 * y := by linarith [hy.2]
  have Zp : ρ ≤ 2 - 2 * z := by linarith [hz.2]
  have w := sub_pos.mpr (pt_lt A1 hi)
  have r : ρ ≤ √((2 - 2 * y) * (2 - 2 * z)) :=
    le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul Yp Zp hρ.le (hρ.le.trans Yp))
  have rp := hρ.trans_le r
  have one := One.pl_mul A1 m (-((2 - 2 * y) + (2 - 2 * z) - 2) / √((2 - 2 * y) * (2 - 2 * z))) (-2 / √((2 - 2 * y) * (2 - 2 * z))) hi x hx
  have q : ∀ t, -quo t y z = -((2 - 2 * y) + (2 - 2 * z) - 2) / √((2 - 2 * y) * (2 - 2 * z)) + -2 / √((2 - 2 * y) * (2 - 2 * z)) * t := by
    intro t; unfold quo; field_simp; ring
  simp only [← q] at one
  have p := pos_mem (pt_lt A1 hi) hx
  have c : 2 * (-2 / √((2 - 2 * y) * (2 - 2 * z))) * (m (i+1) - m i) / (pt L1 (i+1) - pt L1 i) ≤ 4 * d / ((pt L1 (i+1) - pt L1 i) * ρ) := by
    have e : 2 * (-2 / √((2 - 2 * y) * (2 - 2 * z))) * (m (i+1) - m i) / (pt L1 (i+1) - pt L1 i) =
        4 * (m i - m (i+1)) / ((pt L1 (i+1) - pt L1 i) * √((2 - 2 * y) * (2 - 2 * z))) := by field_simp; ring
    rw [e]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (mul_le_mul_of_nonneg_left r w.le)
  have c' := mul_le_mul_of_nonneg_right c (bump_nonneg hx)
  have fix : ∀ a, (a = i ∨ a = i + 1) → lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z)
      (fun _ b c => v a b c) i j k ≤ -quo (pt L1 a) y z := fun a ha => by
    refine Low.cell (f := fun _ y z => -quo (pt L1 a) y z) A1 A2 A3 hi hj hk (v := fun _ b c => v a b c) (fun a' b c ha' hb hc => ?_) hx hy hz
    obtain ⟨A, B, C, h0, h1, h2, h3, h4⟩ := h a b c ha hb hc
    exact ⟨0, B, C, ⟨le_rfl, h0.2.1, h0.2.2⟩, fun y _ z _ s t _ _ _ t' _ => by unfold lerp; linarith,
      fun x _ z hz => h2 (pt L1 a) (cell_mem A1 hi ha ⟨by rcases ha with rfl | rfl; exacts [le_rfl, (pt_lt A1 hi).le],
        by rcases ha with rfl | rfl; exacts [(pt_lt A1 hi).le, le_rfl]⟩) z hz,
      fun x _ y hy => h3 (pt L1 a) (cell_mem A1 hi ha ⟨by rcases ha with rfl | rfl; exacts [le_rfl, (pt_lt A1 hi).le],
        by rcases ha with rfl | rfl; exacts [(pt_lt A1 hi).le, le_rfl]⟩) y hy,
      by have := mul_nonneg h0.1 (by positivity : (0 : ℝ) ≤ ((nd L1 a).w / 16384) ^ 2 / 8); simp only at h4 ⊢; linarith⟩
  have g1 := mul_le_mul_of_nonneg_left (fix i (.inl rfl)) (hm i)
  have g2 := mul_le_mul_of_nonneg_left (fix (i+1) (.inr rfl)) (hm (i+1))
  have g := lerp_mono p g1 g2
  have e : lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z)
      (fun a b c => m a * v a b c) i j k =
      lerp (pos (pt L1 i) (pt L1 (i+1)) x) (m i * lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y)
      (pos (pt L3 k) (pt L3 (k+1)) z) (fun _ b c => v i b c) i j k) (m (i+1) * lerp3 (pos (pt L1 i) (pt L1 (i+1)) x)
      (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z) (fun _ b c => v (i+1) b c) i j k) := by
    simp only [lerp3, lerp]; ring
  rw [e]
  have : plf L1 m x * -quo x y z = -(plf L1 m x * quo x y z) := by ring
  simp only [this] at one
  simp only [zero_mul, sub_zero]
  linarith
end T21.Face
#print axioms T21.Face.quo_sound
#print axioms T21.Face.Tri.quot
