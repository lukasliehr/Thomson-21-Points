import T21.FaceKernel
import T21.FaceBound
import T21.FaceCos
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Meaning of the tests of `T21/FaceKernel.lean` for one node -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun l => by rw [Nat.ble_eq_true_of_le l] at h; simp at h
    simp; omega
  · have := Nat.le_of_ble_eq_true h; simp; omega
theorem sub_ge (a b : ℕ) : (a : ℝ) - b ≤ (Nat.sub a b : ℕ) := by
  have : a ≤ a - b + b := by omega
  have : a ≤ Nat.sub a b + b := this
  have : (a : ℝ) ≤ (Nat.sub a b : ℕ) + b := by exact_mod_cast this
  linarith
theorem sub_eq {a b : ℕ} (h : b ≤ a) : ((Nat.sub a b : ℕ) : ℝ) = a - b := by
  have : Nat.sub a b + b = a := Nat.sub_add_cancel h
  have : ((Nat.sub a b : ℕ) : ℝ) + b = a := by exact_mod_cast this
  linarith
theorem div_ge (n d : ℕ) : (n : ℝ) / d ≤ (Nat.div n d : ℕ) + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp only [Nat.cast_zero, div_zero]; positivity
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    have := Nat.lt_div_mul_add (a := n) h
    have : n ≤ (n / d + 1) * d := by rw [add_mul, one_mul]; omega
    exact_mod_cast this
theorem dev_ge {z0 z1 x0 x1 y0 y1 : ℕ} {z x y : ℝ} (hz : z ∈ Set.Icc (z0 / 16384 : ℝ) (z1 / 16384))
    (hx : x ∈ Set.Icc (x0 / 16384 : ℝ) (x1 / 16384)) (hy : y ∈ Set.Icc (y0 / 16384 : ℝ) (y1 / 16384)) :
    |z - x * y| ≤ dev z0 z1 x0 x1 y0 y1 / 16384 ^ 2 := by
  have x00 : (0 : ℝ) ≤ x0 / 16384 := by positivity
  have y00 : (0 : ℝ) ≤ y0 / 16384 := by positivity
  have p1 := mul_le_mul hx.1 hy.1 y00 (x00.trans hx.1)
  have p2 := mul_le_mul hx.2 hy.2 (y00.trans hy.1) ((x00.trans hx.1).trans hx.2)
  have e1 := sub_ge (z1 * 16384) (x0 * y0)
  have e2 := sub_ge (x1 * y1) (z0 * 16384)
  have m1 : ((Nat.sub (z1 * 16384) (x0 * y0) : ℕ) : ℝ) ≤ dev z0 z1 x0 x1 y0 y1 := by
    unfold dev; rw [mx_eq]; exact_mod_cast Nat.le_max_left ..
  have m2 : ((Nat.sub (x1 * y1) (z0 * 16384) : ℕ) : ℝ) ≤ dev z0 z1 x0 x1 y0 y1 := by
    unfold dev; rw [mx_eq]; exact_mod_cast Nat.le_max_right ..
  push_cast at e1 e2
  have f1 : z1 / 16384 - x0 / 16384 * (y0 / 16384) = ((z1 : ℝ) * 16384 - x0 * y0) / 16384 ^ 2 := by ring
  have f2 : x1 / 16384 * (y1 / 16384) - z0 / 16384 = ((x1 : ℝ) * y1 - z0 * 16384) / 16384 ^ 2 := by ring
  rw [abs_le]; constructor
  · have := div_le_div_of_nonneg_right (e2.trans m2) (by positivity : (0 : ℝ) ≤ 16384 ^ 2)
    rw [← f2] at this; linarith [hz.1]
  · have := div_le_div_of_nonneg_right (e1.trans m1) (by positivity : (0 : ℝ) ≤ 16384 ^ 2)
    rw [← f1] at this; linarith [hz.2]

set_option exponentiation.threshold 3000 in
theorem cos_parts (T : ℕ) : cosT 12 ((T : ℝ) / 2 ^ 30) =
    (((cosE ((T * T) * (T * T)) * 1152921504606846976 : ℕ) : ℝ) - ((cosO ((T * T) * (T * T)) * (T * T) : ℕ) : ℝ)) /
      (1124000727777607680000 * 2 ^ 660) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (T : ℝ) / 2 ^ 30 := ⟨_, rfl⟩
  have hT : (T : ℝ) = t * 2 ^ 30 := by rw [ht]; field_simp
  rw [← ht]
  have hE : ((cosE ((T * T) * (T * T)) * 1152921504606846976 : ℕ) : ℝ) =
      (((((462 * t ^ 4 + 53721360) * t ^ 4 + 2346549004800) * t ^ 4 + 27877002177024000) * t ^ 4 + 46833363657400320000) * t ^ 4 +
        1124000727777607680000) * 2 ^ 660 := by
    simp only [cosE, K, Nat.mul_eq, Nat.add_eq]; push_cast; rw [hT]; ring
  have hO : ((cosO ((T * T) * (T * T)) * (T * T) : ℕ) : ℝ) =
      (((((t ^ 4 + 175560) * t ^ 4 + 12893126400) * t ^ 4 + 309744468633600) * t ^ 4 + 1561112121913344000) * t ^ 4 +
        562000363888803840000) * t ^ 2 * 2 ^ 660 := by
    simp only [cosO, K, Nat.mul_eq, Nat.add_eq]; push_cast; rw [hT]; ring
  rw [hE, hO, ← sub_mul, mul_div_mul_right _ _ (by positivity)]
  simp only [cosT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast; ring

theorem side_eq' {x : ℕ} (h : x < 16384) : ((Nat.sub 268435456 (x * x) : ℕ) : ℝ) = 16384 ^ 2 * (1 - (x / 16384 : ℝ) ^ 2) := by
  rw [sub_eq (by nlinarith)]; push_cast; ring
theorem sq_lt' {x : ℕ} (h : x < 16384) : (x / 16384 : ℝ) ^ 2 < 1 := by
  have : (x : ℝ) < 16384 := by exact_mod_cast h
  rw [sq_lt_one_iff₀ (by positivity), div_lt_one (by norm_num)]; exact this

theorem cmp_sound {z x y E O : ℕ} (hx : x < 16384) (hy : y < 16384)
    (h : angCmp (z * 16384) (x * y) (Nat.sub 268435456 (x * x) * Nat.sub 268435456 (y * y)) E O = true) {X Y c : ℝ}
    (hX : X = x / 16384) (hY : Y = y / 16384) (hc : c = ((E : ℝ) - O) / (1124000727777607680000 * 2 ^ 660)) :
    (0 ≤ c ∧ (z / 16384 - X * Y ≤ 0 ∨ (z / 16384 - X * Y) ^ 2 ≤ c ^ 2 * ((1 - X ^ 2) * (1 - Y ^ 2)))) ∨
      (z / 16384 - X * Y ≤ 0 ∧ c ^ 2 * ((1 - X ^ 2) * (1 - Y ^ 2)) ≤ (z / 16384 - X * Y) ^ 2) := by
  have sx := side_eq' hx
  have sy := side_eq' hy
  have px := sub_pos.mpr (sq_lt' hx)
  have py := sub_pos.mpr (sq_lt' hy)
  have zz : (z / 16384 : ℝ) - X * Y = (z * 16384 - x * y) / 16384 ^ 2 := by rw [hX, hY]; ring
  rw [← hX] at sx px
  rw [← hY] at sy py
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 1124000727777607680000 * 2 ^ 660 := ⟨_, rfl⟩
  have Sp : (0 : ℝ) < S := by exact_mod_cast (by rw [hS]; positivity : 0 < S)
  rw [zz, hc, show (1124000727777607680000 * 2 ^ 660 : ℝ) = S by rw [hS]; push_cast; rfl]
  unfold angCmp at h
  rw [show SQ = S * S by rw [hS]; decide +kernel] at h
  clear hc hS hX hY zz
  cases ho : Nat.ble O E <;> rw [ho] at h <;> simp only [cond_true, cond_false, Bool.and_eq_true, Bool.or_eq_true, Nat.mul_eq] at h
  · have l : E ≤ O := by
      by_contra n; rw [Nat.ble_eq_true_of_le (by omega)] at ho; simp at ho
    obtain ⟨h1, h2⟩ := h
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    have h1' : (z : ℝ) * 16384 ≤ x * y := by exact_mod_cast h1
    have h2' := (Nat.cast_le (α := ℝ)).mpr h2
    simp only [Nat.cast_mul, sx, sy, sub_eq l, sub_eq h1] at h2'
    have l' : (E : ℝ) ≤ O := by exact_mod_cast l
    refine .inr ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at h2'
    linarith
  · have l := Nat.le_of_ble_eq_true ho
    have l' : (O : ℝ) ≤ E := by exact_mod_cast l
    refine .inl ⟨div_nonneg (by linarith) Sp.le, ?_⟩
    rcases Nat.le_total (z * 16384) (x * y) with h1 | h1
    · have h1' : (z : ℝ) * 16384 ≤ x * y := by exact_mod_cast h1
      exact .inl (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rcases h with h | h
    · have h1' : (z : ℝ) * 16384 ≤ x * y := by exact_mod_cast Nat.le_of_ble_eq_true h
      exact .inl (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · have h2' := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h)
      simp only [Nat.cast_mul, sx, sy, sub_eq l, sub_eq h1] at h2'
      right
      rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at h2'
      linarith

theorem ang_sound {z x y T : ℕ} (hx : x < 16384) (hy : y < 16384) (h : angOK z x y T = true) :
    (T : ℝ) / 2 ^ 30 ≤ angle (z / 16384) (x / 16384) (y / 16384) := by
  simp only [angOK, Bool.and_eq_true, Nat.mul_eq] at h
  obtain ⟨hT, h⟩ := h
  have hT : (T : ℝ) ≤ 3373259426 := by exact_mod_cast Nat.le_of_ble_eq_true hT
  have c := cos_lower (t := (T : ℝ) / 2 ^ 30) (by positivity)
  refine angle_lower (sq_lt' hx) (sq_lt' hy) (by positivity) ?_ c (cmp_sound hx hy h rfl rfl (cos_parts T))
  have := Real.pi_gt_d20; rw [div_le_iff₀ (by positivity)]; linarith

/-- The double cell around a node. -/
def Dc (a : Nd) : Set ℝ := Set.Icc (a.l / 16384 : ℝ) (a.h / 16384)

theorem Dc_sq {a : Nd} (h : a.h < 16384) {x : ℝ} (hx : x ∈ Dc a) : 0 ≤ x ∧ x ^ 2 < 1 ∧
    ((Nat.sub 268435456 (a.h * a.h) : ℕ) : ℝ) / 16384 ^ 2 ≤ 1 - x ^ 2 := by
  have x0 : 0 ≤ x := le_trans (by positivity) hx.1
  have p := pow_le_pow_left₀ x0 hx.2 2
  have q := sq_lt' h
  refine ⟨x0, by linarith, ?_⟩
  rw [side_eq' h, mul_div_cancel_left₀ _ (by positivity)]; linarith

theorem dlow_sound {a b c : Nd} {d : ℕ} (hd : 1 ≤ d) (hb : b.h < 16384) (hc : c.h < 16384) (h : d * d ≤ dlow a b c)
    {z x y : ℝ} (hz : z ∈ Dc a) (hx : x ∈ Dc b) (hy : y ∈ Dc c) : ((d : ℝ) / 16384 ^ 2) ^ 2 ≤ Δ z x y := by
  have v := dev_ge hz hx hy
  obtain ⟨-, -, sx⟩ := Dc_sq hb hx
  obtain ⟨-, -, sy⟩ := Dc_sq hc hy
  simp only [dlow, Nat.mul_eq] at h
  generalize Nat.sub 268435456 (b.h * b.h) = A at *
  generalize Nat.sub 268435456 (c.h * c.h) = B at *
  generalize dev a.l a.h b.l b.h c.l c.h = m at *
  have h' : d * d + m * m ≤ A * B := by
    have : 1 ≤ d * d := Nat.mul_pos hd hd
    have e : Nat.sub (A * B) (m * m) = A * B - m * m := rfl
    omega
  have h'' : (d : ℝ) * d + m * m ≤ A * B := by exact_mod_cast h'
  have p := mul_le_mul sx sy (by positivity) ((by positivity : (0 : ℝ) ≤ A / 16384 ^ 2).trans sx)
  have q := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at q
  rw [Δ_eq]
  have e : ((d : ℝ) / 16384 ^ 2) ^ 2 + (m / 16384 ^ 2) ^ 2 ≤ A / 16384 ^ 2 * (B / 16384 ^ 2) := by
    rw [div_pow, div_pow, ← add_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- `C` bounds the second derivative on all intervals of the double cell, and `v / 2^30` pays the interpolation error. -/
def Pays (f : ℝ → ℝ) (a : Nd) (C : ℝ) : Prop :=
  ∀ s t : ℝ, s < t → a.l / 16384 ≤ s → t ≤ a.h / 16384 → Curved f s t C

theorem own_sound {z x y : Nd} {d : ℕ} (hd : 1 ≤ d) (hx : x.h < 16384) (hy : y.h < 16384)
    (hD : ∀ a ∈ Dc z, ∀ b ∈ Dc x, ∀ c ∈ Dc y, ((d : ℝ) / 16384 ^ 2) ^ 2 ≤ Δ a b c) :
    ∃ C : ℝ, 0 ≤ C ∧ C * ((z.w / 16384 : ℝ) ^ 2 / 8) ≤ (own z x y (d * (d * d)) : ℝ) / 2 ^ 30 ∧
      ∀ b ∈ Dc x, ∀ c ∈ Dc y, Pays (fun a => angle a b c) z C := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨((Nat.sub (x.h * y.h) (z.l * 16384) : ℕ) / 16384 ^ 2) / ((d : ℝ) / 16384 ^ 2) ^ 3, by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    simp only [own, Nat.mul_eq, Nat.add_eq]
    generalize Nat.sub (x.h * y.h) (z.l * 16384) = K0
    have := div_ge (K0 * (z.w * z.w) * 36028797018963968) (d * (d * d))
    push_cast at this ⊢
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num; ring
  · intro b hb c hc s t st hs ht
    obtain ⟨b0, b1, -⟩ := Dc_sq hx hb
    obtain ⟨c0, c1, -⟩ := Dc_sq hy hc
    have sub : ∀ a ∈ Set.Icc s t, a ∈ Dc z := fun a ha => ⟨hs.trans ha.1, ha.2.trans ht⟩
    refine angle_curved_own st b1 c1 (by positivity) (by positivity) (fun a ha => hD a (sub a ha) b hb c hc) fun a ha => ?_
    have p := mul_le_mul hb.2 hc.2 c0 (b0.trans hb.2)
    have e := sub_ge (x.h * y.h) (z.l * 16384)
    have q := (sub a ha).1
    rw [le_div_iff₀ (by positivity)]
    push_cast at e
    have : b * c - a ≤ x.h / 16384 * (y.h / 16384) - z.l / 16384 := by linarith
    calc (b * c - a) * 16384 ^ 2 ≤ (x.h / 16384 * (y.h / 16384) - z.l / 16384) * 16384 ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = x.h * y.h - z.l * 16384 := by ring
      _ ≤ _ := e

theorem off_sound {z x y : Nd} {d : ℕ} (hd : 1 ≤ d) (hz : z.h < 16384) (hx : x.h < 16384) (hy : y.h < 16384)
    (hD : ∀ a ∈ Dc z, ∀ b ∈ Dc x, ∀ c ∈ Dc y, ((d : ℝ) / 16384 ^ 2) ^ 2 ≤ Δ a b c) :
    ∃ C : ℝ, 0 ≤ C ∧ C * ((x.w / 16384 : ℝ) ^ 2 / 8) ≤ (off z x y d (d * (d * d)) : ℝ) / 2 ^ 30 ∧
      ∀ a ∈ Dc z, ∀ c ∈ Dc y, Pays (fun b => angle a b c) x C := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have sp : (0 : ℝ) < (Nat.sub 268435456 (x.h * x.h) : ℕ) := by
    have : 0 < 268435456 - x.h * x.h := Nat.sub_pos_of_lt (by nlinarith)
    exact_mod_cast this
  refine ⟨((dev y.l y.h x.l x.h z.l z.h * dev x.l x.h y.l y.h z.l z.h : ℕ) / 16384 ^ 4) /
        (((Nat.sub 268435456 (x.h * x.h) : ℕ) / 16384 ^ 2) * ((d : ℝ) / 16384 ^ 2) ^ 3) +
      ((Nat.sub (2 * x.h * (Nat.sub (y.h * 16384) (x.l * z.l))) (z.l * Nat.sub 268435456 (x.h * x.h)) : ℕ) / 16384 ^ 3) /
        (((Nat.sub 268435456 (x.h * x.h) : ℕ) / 16384 ^ 2) ^ 2 * ((d : ℝ) / 16384 ^ 2)), by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    simp only [off, Nat.mul_eq, Nat.add_eq]
    generalize Nat.sub (2 * x.h * (Nat.sub (y.h * 16384) (x.l * z.l))) (z.l * Nat.sub 268435456 (x.h * x.h)) = B at *
    generalize Nat.sub 268435456 (x.h * x.h) = s at *
    generalize dev y.l y.h x.l x.h z.l z.h * dev x.l x.h y.l y.h z.l z.h = P at *
    have e1 := div_ge (P * (x.w * x.w) * 36028797018963968) (s * (d * (d * d)))
    have e2 := div_ge (B * (x.w * x.w) * 2199023255552) (s * s * d)
    push_cast at e1 e2 ⊢
    have e := add_le_add e1 e2
    refine le_trans (le_of_eq ?_) (e.trans (by linarith))
    field_simp; norm_num; ring
  · intro a ha c hc s t st hs ht
    obtain ⟨a0, -, -⟩ := Dc_sq hz ha
    obtain ⟨c0, c1, -⟩ := Dc_sq hy hc
    have sub : ∀ b ∈ Set.Icc s t, b ∈ Dc x := fun b hb => ⟨hs.trans hb.1, hb.2.trans ht⟩
    refine angle_curved_off st c1 (by positivity) (by positivity) (by positivity) (by positivity)
      (fun b hb => hD a ha b (sub b hb) c hc) (fun b hb => (Dc_sq hx (sub b hb)).2.2) (fun b hb => ?_) (fun b hb => ?_)
    · have v1 := dev_ge hc (sub b hb) ha
      have v2 := dev_ge (sub b hb) hc ha
      calc (b * a - c) * (c * a - b) ≤ |(b * a - c) * (c * a - b)| := le_abs_self _
        _ = |c - b * a| * |b - c * a| :=
          (abs_mul _ _).trans (congrArg₂ (· * ·) (abs_sub_comm _ _) (abs_sub_comm _ _))
        _ ≤ _ := mul_le_mul v1 v2 (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
        _ = _ := by rw [div_mul_div_comm, ← pow_add]; push_cast; rfl
    · have hb' := sub b hb
      obtain ⟨b0, b1, b2⟩ := Dc_sq hx hb'
      have e1 := sub_ge (2 * x.h * (Nat.sub (y.h * 16384) (x.l * z.l))) (z.l * Nat.sub 268435456 (x.h * x.h))
      have e2 := sub_ge (y.h * 16384) (x.l * z.l)
      generalize Nat.sub (2 * x.h * (Nat.sub (y.h * 16384) (x.l * z.l))) (z.l * Nat.sub 268435456 (x.h * x.h)) = B at e1 ⊢
      generalize Nat.sub 268435456 (x.h * x.h) = s at e1 b2
      generalize hq : Nat.sub (y.h * 16384) (x.l * z.l) = q at e1 e2
      push_cast at e1 e2
      have p1 : c - b * a ≤ q / 16384 ^ 2 := by
        have p := mul_le_mul hb'.1 ha.1 (by positivity) b0
        have : c - b * a ≤ y.h / 16384 - x.l / 16384 * (z.l / 16384) := by linarith [hc.2]
        refine this.trans ?_
        rw [le_div_iff₀ (by positivity)]
        calc ((y.h : ℝ) / 16384 - x.l / 16384 * (z.l / 16384)) * 16384 ^ 2 = y.h * 16384 - x.l * z.l := by ring
          _ ≤ _ := e2
      have p2 : b * (c - b * a) ≤ x.h / 16384 * (q / 16384 ^ 2) :=
        (mul_le_mul_of_nonneg_left p1 b0).trans (mul_le_mul_of_nonneg_right hb'.2 (by positivity))
      have p3 : (z.l / 16384 : ℝ) * (s / 16384 ^ 2) ≤ a * (1 - b ^ 2) := mul_le_mul ha.1 b2 (by positivity) a0
      rw [le_div_iff₀ (by positivity)]
      have : -(2 * b * (b * a - c) + a * (1 - b ^ 2)) ≤ 2 * (x.h / 16384 * (q / 16384 ^ 2)) - z.l / 16384 * (s / 16384 ^ 2) := by
        linarith
      calc _ ≤ (2 * (x.h / 16384 * (q / 16384 ^ 2)) - z.l / 16384 * (s / 16384 ^ 2) : ℝ) * 16384 ^ 3 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 * x.h * q - z.l * s := by ring
        _ ≤ _ := e1
end T21.Face
#print axioms T21.Face.own_sound
#print axioms T21.Face.off_sound
#print axioms T21.Face.dlow_sound
