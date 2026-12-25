import T21.FaceNode

/-! # Meaning of the credit test: the angle sum is concave in each product -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

def Ic (a : Iv) : Set ℝ := Set.Icc (a.a / 16384 : ℝ) (a.b / 16384)

/-- Lower bound for a product of two differences. -/
theorem gap_sound {z x y : Iv} {t b c : ℝ} (ht : t ∈ Ic z) (hb : b ∈ Ic x) (hc : c ∈ Ic y) :
    ((mx (Nat.sub (z.a * 16384) (x.b * y.b)) (Nat.sub (x.a * y.a) (z.b * 16384)) : ℕ) / 16384 ^ 2 : ℝ) ^ 2 ≤ (t - b * c) ^ 2 := by
  have x0 : (0 : ℝ) ≤ x.a / 16384 := by positivity
  have y0 : (0 : ℝ) ≤ y.a / 16384 := by positivity
  have p1 := mul_le_mul hb.1 hc.1 y0 (x0.trans hb.1)
  have p2 := mul_le_mul hb.2 hc.2 (y0.trans hc.1) ((x0.trans hb.1).trans hb.2)
  have t1 := ht.1
  have t2 := ht.2
  rw [mx_eq]
  have key : ∀ u v : ℕ, ((u : ℝ) - v) / 16384 ^ 2 ≤ |t - b * c| → ((Nat.sub u v : ℕ) / 16384 ^ 2 : ℝ) ≤ |t - b * c| := by
    intro u v h
    rcases Nat.le_total v u with l | l
    · rwa [sub_eq l]
    · rw [show Nat.sub u v = 0 from Nat.sub_eq_zero_of_le l]; simp
  have k1 := key (z.a * 16384) (x.b * y.b) (by
    refine le_trans ?_ (le_abs_self _)
    calc (((z.a * 16384 : ℕ) : ℝ) - (x.b * y.b : ℕ)) / 16384 ^ 2 = z.a / 16384 - x.b / 16384 * (y.b / 16384) := by push_cast; ring
      _ ≤ _ := by linarith)
  have k2 := key (x.a * y.a) (z.b * 16384) (by
    refine le_trans ?_ (neg_le_abs _)
    calc (((x.a * y.a : ℕ) : ℝ) - (z.b * 16384 : ℕ)) / 16384 ^ 2 = x.a / 16384 * (y.a / 16384) - z.b / 16384 := by push_cast; ring
      _ ≤ _ := by linarith)
  rw [← sq_abs (t - b * c)]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rcases Nat.le_total (Nat.sub (z.a * 16384) (x.b * y.b)) (Nat.sub (x.a * y.a) (z.b * 16384)) with l | l
  · rw [max_eq_right l]; exact k2
  · rw [max_eq_left l]; exact k1

theorem hi_sound {z x y : Iv} {e : ℕ} (hx : x.b < 16384) (hy : y.b < 16384) (h : hiOK z x y e = true) {t b c : ℝ}
    (ht : t ∈ Ic z) (hb : b ∈ Ic x) (hc : c ∈ Ic y) : Δ t b c ≤ ((e : ℝ) / 16384 ^ 2) ^ 2 := by
  have g := gap_sound ht hb hc
  have xa : x.a < 16384 := by
    have := hb.1.trans hb.2
    have : (x.a : ℝ) ≤ x.b := by rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
    have : x.a ≤ x.b := by exact_mod_cast this
    omega
  have ya : y.a < 16384 := by
    have := hc.1.trans hc.2
    have : (y.a : ℝ) ≤ y.b := by rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
    have : y.a ≤ y.b := by exact_mod_cast this
    omega
  have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h)
  simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, side_eq' xa, side_eq' ya] at h'
  have x0 : (0 : ℝ) ≤ x.a / 16384 := by positivity
  have y0 : (0 : ℝ) ≤ y.a / 16384 := by positivity
  have q1 : 1 - b ^ 2 ≤ 1 - (x.a / 16384 : ℝ) ^ 2 := by linarith [pow_le_pow_left₀ x0 hb.1 2]
  have q2 : 1 - c ^ 2 ≤ 1 - (y.a / 16384 : ℝ) ^ 2 := by linarith [pow_le_pow_left₀ y0 hc.1 2]
  have b1 : b ^ 2 < 1 := (pow_le_pow_left₀ (x0.trans hb.1) hb.2 2).trans_lt (sq_lt' hx)
  have c1 : c ^ 2 < 1 := (pow_le_pow_left₀ (y0.trans hc.1) hc.2 2).trans_lt (sq_lt' hy)
  have p := mul_le_mul q1 q2 (sub_nonneg.mpr c1.le) ((sub_nonneg.mpr b1.le).trans q1)
  rw [Δ_eq]
  generalize ((mx (Nat.sub (z.a * 16384) (x.b * y.b)) (Nat.sub (x.a * y.a) (z.b * 16384)) : ℕ) : ℝ) = G at *
  have : (1 - (x.a / 16384 : ℝ) ^ 2) * (1 - (y.a / 16384 : ℝ) ^ 2) ≤ (G / 16384 ^ 2) ^ 2 + (e / 16384 ^ 2) ^ 2 := by
    rw [show (G / 16384 ^ 2) ^ 2 + (e / 16384 ^ 2 : ℝ) ^ 2 = (G ^ 2 + e ^ 2) / (16384 ^ 2) ^ 2 by ring, le_div_iff₀ (by positivity)]
    calc _ = 16384 ^ 2 * (1 - (x.a / 16384 : ℝ) ^ 2) * (16384 ^ 2 * (1 - (y.a / 16384 : ℝ) ^ 2)) := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  linarith

theorem lo_sound {z x y : Iv} {d : ℕ} (hx : x.b < 16384) (hy : y.b < 16384) (h : loOK z x y d = true) {t b c : ℝ}
    (ht : t ∈ Ic z) (hb : b ∈ Ic x) (hc : c ∈ Ic y) : ((d : ℝ) / 16384 ^ 2) ^ 2 ≤ Δ t b c := by
  have g := dev_ge ht hb hc
  have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h)
  simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, side_eq' hx, side_eq' hy] at h'
  have x0 : (0 : ℝ) ≤ x.a / 16384 := by positivity
  have y0 : (0 : ℝ) ≤ y.a / 16384 := by positivity
  have q1 : 1 - (x.b / 16384 : ℝ) ^ 2 ≤ 1 - b ^ 2 := by linarith [pow_le_pow_left₀ (x0.trans hb.1) hb.2 2]
  have q2 : 1 - (y.b / 16384 : ℝ) ^ 2 ≤ 1 - c ^ 2 := by linarith [pow_le_pow_left₀ (y0.trans hc.1) hc.2 2]
  have p := mul_le_mul q1 q2 (sub_nonneg.mpr (sq_lt' hy).le) ((sub_nonneg.mpr (sq_lt' hx).le).trans q1)
  have g2 := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at g2
  rw [Δ_eq]
  generalize ((dev z.a z.b x.a x.b y.a y.b : ℕ) : ℝ) = G at *
  have : (G / 16384 ^ 2) ^ 2 + (d / 16384 ^ 2) ^ 2 ≤ (1 - (x.b / 16384 : ℝ) ^ 2) * (1 - (y.b / 16384 : ℝ) ^ 2) := by
    rw [show (G / 16384 ^ 2) ^ 2 + (d / 16384 ^ 2 : ℝ) ^ 2 = (G ^ 2 + d ^ 2) / (16384 ^ 2) ^ 2 by ring, div_le_iff₀ (by positivity)]
    calc G ^ 2 + (d : ℝ) ^ 2 = d * d + G * G := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  linarith

/-- The claim of the credit test. -/
def Credit (z x y : Iv) : Prop := ∃ ν : ℝ, (z.e : ℝ) / 2 ^ 30 ≤ ν * ((z.b / 16384 - z.a / 16384 : ℝ) ^ 2 / 8) ∧
  ∀ b ∈ Ic x, ∀ c ∈ Ic y, Curved (fun t => asum t b c) (z.a / 16384) (z.b / 16384) (-ν)

theorem cred_sound {z x y : Iv} {e d : ℕ} (hz : z.a < z.b) (hz1 : z.b < 16384) (hx : x.b < 16384) (hy : y.b < 16384)
    (hD : ∀ t ∈ Ic z, ∀ b ∈ Ic x, ∀ c ∈ Ic y, 0 < Δ t b c) (h : credOK z x y e d = true) : Credit z x y := by
  simp only [credOK, Bool.and_eq_true, Bool.or_eq_true, Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨he, hh, h⟩ := h
  have ep : (0 : ℝ) < e := by exact_mod_cast Nat.le_of_ble_eq_true he
  have hi : ∀ t ∈ Ic z, ∀ b ∈ Ic x, ∀ c ∈ Ic y, Δ t b c ≤ ((e : ℝ) / 16384 ^ 2) ^ 2 := fun t ht b hb c hc => by
    rcases hh with hh | hh
    · exact hi_sound hx hy hh ht hb hc
    · have := hi_sound hz1 hy hh hb ht hc
      have s : Δ b t c = Δ t b c := by unfold Δ; ring
      rwa [s] at this
  have lt : (z.a / 16384 : ℝ) < z.b / 16384 := by
    have : (z.a : ℝ) < z.b := by exact_mod_cast hz
    exact div_lt_div_of_pos_right this (by norm_num)
  have wr : ((Nat.sub z.b z.a : ℕ) : ℝ) = z.b - z.a := sub_eq hz.le
  have z0 : (0 : ℝ) ≤ z.a / 16384 := by positivity
  have x0 : (0 : ℝ) ≤ x.a / 16384 := by positivity
  have y0 : (0 : ℝ) ≤ y.a / 16384 := by positivity
  -- common part: from a bound of the numerator to the claim
  have main : ∀ N : ℝ, (z.e : ℝ) * ((16384 + z.b) * (16384 + z.b)) ≤ N * (16384 * ((z.b - z.a) * (z.b - z.a)) * 134217728) →
      0 ≤ N → (∀ t ∈ Ic z, ∀ b ∈ Ic x, ∀ c ∈ Ic y, N * 16384 ≤
        ((b + c) * Δ t b c + (1 + t - b - c) * ((t - b * c) * (1 + t))) / (Δ t b c * √(Δ t b c))) → Credit z x y := by
    intro N h1 hN h2
    refine ⟨N * 16384 / (1 + z.b / 16384) ^ 2, ?_, fun b hb c hc => ?_⟩
    · have q : (0 : ℝ) < (16384 + z.b) * (16384 + z.b) := by positivity
      have h1' := (le_div_iff₀ q).mpr h1
      rw [div_le_iff₀ (by positivity)]
      refine h1'.trans (le_of_eq ?_)
      field_simp; norm_num; ring
    · obtain ⟨b0, b1⟩ : 0 ≤ b ∧ b ^ 2 < 1 :=
        ⟨x0.trans hb.1, (pow_le_pow_left₀ (x0.trans hb.1) hb.2 2).trans_lt (sq_lt' hx)⟩
      obtain ⟨c0, c1⟩ : 0 ≤ c ∧ c ^ 2 < 1 :=
        ⟨y0.trans hc.1, (pow_le_pow_left₀ (y0.trans hc.1) hc.2 2).trans_lt (sq_lt' hy)⟩
      refine asum_curved lt b1 c1 (fun t ht => hD t ht b hb c hc)
        (fun t ht => (pow_le_pow_left₀ (z0.trans ht.1) ht.2 2).trans_lt (sq_lt' hz1)) fun t ht => ?_
      have k := h2 t ht b hb c hc
      have t0 : 0 ≤ t := z0.trans ht.1
      have s : (1 + t) ^ 2 ≤ (1 + z.b / 16384) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [ht.2]) 2
      have r : N * 16384 / (1 + z.b / 16384 : ℝ) ^ 2 * (1 + t) ^ 2 ≤ N * 16384 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left s (by positivity)
      refine r.trans (k.trans (le_of_eq ?_)); ring
  have a0 : (0 : ℝ) ≤ (x.a + y.a) / 16384 := by positivity
  have a1 : ∀ b ∈ Ic x, ∀ c ∈ Ic y, ((x.a : ℝ) + y.a) / 16384 ≤ b + c := fun b hb c hc => by
    rw [add_div]; exact add_le_add hb.1 hc.1
  rcases h with ⟨g1, g2, h⟩ | ⟨g1, g2, h⟩ | ⟨g1, g2, h⟩
  · have g1 := Nat.le_of_ble_eq_true g1
    have g2 := Nat.le_of_ble_eq_true g2
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h)
    simp only [Nat.cast_mul, Nat.cast_add, sub_eq g1, sub_eq g2, wr, Nat.cast_ofNat] at h
    have g1 : (x.b : ℝ) * y.b ≤ z.a * 16384 := by exact_mod_cast g1
    have g2 : (x.b : ℝ) + y.b ≤ 16384 + z.a := by exact_mod_cast g2
    refine main (((x.a + y.a) * (e * e) + 16384 * ((16384 + z.a - (x.b + y.b)) * (z.a * 16384 - x.b * y.b)) * (16384 + z.a)) / (e * (e * e)))
      ?_ (div_nonneg (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
        (by positivity))) (by positivity)) fun t ht b hb c hc => ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h; ring
    · have t0 := z0.trans ht.1
      have p2 := mul_le_mul hb.2 hc.2 (y0.trans hc.1) ((x0.trans hb.1).trans hb.2)
      have n1 : (16384 + z.a - (x.b + y.b)) / 16384 ≤ 1 + t - b - c := by
        have := ht.1; have := hb.2; have := hc.2
        calc (16384 + (z.a : ℝ) - (x.b + y.b)) / 16384 = 1 + z.a / 16384 - x.b / 16384 - y.b / 16384 := by ring
          _ ≤ _ := by linarith
      have n2 : (z.a * 16384 - x.b * y.b) / 16384 ^ 2 ≤ t - b * c := by
        have := ht.1
        calc ((z.a : ℝ) * 16384 - x.b * y.b) / 16384 ^ 2 = z.a / 16384 - x.b / 16384 * (y.b / 16384) := by ring
          _ ≤ _ := by linarith
      have n3 : (16384 + z.a : ℝ) / 16384 ≤ 1 + t := by
        have := ht.1
        calc (16384 + z.a : ℝ) / 16384 = 1 + z.a / 16384 := by ring
          _ ≤ _ := by linarith
      have m1 : (0 : ℝ) ≤ (16384 + z.a - (x.b + y.b)) / 16384 := div_nonneg (by linarith) (by norm_num)
      have m2 : (0 : ℝ) ≤ (z.a * 16384 - x.b * y.b) / 16384 ^ 2 := div_nonneg (by linarith) (by norm_num)
      have m3 : (0 : ℝ) ≤ (16384 + z.a : ℝ) / 16384 := by positivity
      have m := mul_le_mul n1 (mul_le_mul n2 n3 m3 (m2.trans n2)) (mul_nonneg m2 m3) (m1.trans n1)
      have s := sum_good (hD t ht b hb c hc) (by positivity : (0 : ℝ) < e / 16384 ^ 2) (hi t ht b hb c hc) a0 (a1 b hb c hc)
        (mul_nonneg m1 (mul_nonneg m2 m3)) m
      refine le_trans (le_of_eq ?_) s
      field_simp
  · have g1 := Nat.le_of_ble_eq_true g1
    have g2 := Nat.le_of_ble_eq_true g2
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h)
    simp only [Nat.cast_mul, Nat.cast_add, sub_eq g1, sub_eq g2, wr, Nat.cast_ofNat] at h
    have g1 : (z.b : ℝ) * 16384 ≤ x.a * y.a := by exact_mod_cast g1
    have g2 : (16384 : ℝ) + z.b ≤ x.a + y.a := by exact_mod_cast g2
    refine main (((x.a + y.a) * (e * e) + 16384 * ((x.a + y.a - (16384 + z.b)) * (x.a * y.a - z.b * 16384)) * (16384 + z.a)) / (e * (e * e)))
      ?_ (div_nonneg (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
        (by positivity))) (by positivity)) fun t ht b hb c hc => ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h; ring
    · have t0 := z0.trans ht.1
      have p2 := mul_le_mul hb.1 hc.1 y0 (x0.trans hb.1)
      have n1 : (x.a + y.a - (16384 + z.b)) / 16384 ≤ -(1 + t - b - c) := by
        have := ht.2; have := hb.1; have := hc.1
        calc ((x.a : ℝ) + y.a - (16384 + z.b)) / 16384 = x.a / 16384 + y.a / 16384 - 1 - z.b / 16384 := by ring
          _ ≤ _ := by linarith
      have n2 : (x.a * y.a - z.b * 16384) / 16384 ^ 2 ≤ -(t - b * c) := by
        have := ht.2
        calc ((x.a : ℝ) * y.a - z.b * 16384) / 16384 ^ 2 = x.a / 16384 * (y.a / 16384) - z.b / 16384 := by ring
          _ ≤ _ := by linarith
      have n3 : (16384 + z.a : ℝ) / 16384 ≤ 1 + t := by
        have := ht.1
        calc (16384 + z.a : ℝ) / 16384 = 1 + z.a / 16384 := by ring
          _ ≤ _ := by linarith
      have m1 : (0 : ℝ) ≤ (x.a + y.a - (16384 + z.b)) / 16384 := div_nonneg (by linarith) (by norm_num)
      have m2 : (0 : ℝ) ≤ (x.a * y.a - z.b * 16384) / 16384 ^ 2 := div_nonneg (by linarith) (by norm_num)
      have m3 : (0 : ℝ) ≤ (16384 + z.a : ℝ) / 16384 := by positivity
      have m := mul_le_mul n1 (mul_le_mul n2 n3 m3 (m2.trans n2)) (mul_nonneg m2 m3) (m1.trans n1)
      have s := sum_good (hD t ht b hb c hc) (by positivity : (0 : ℝ) < e / 16384 ^ 2) (hi t ht b hb c hc) a0 (a1 b hb c hc)
        (mul_nonneg m1 (mul_nonneg m2 m3)) (m.trans (le_of_eq (by ring : _ = (1 + t - b - c) * ((t - b * c) * (1 + t)))))
      refine le_trans (le_of_eq ?_) s
      field_simp
  · have dp : (0 : ℝ) < d := by exact_mod_cast Nat.le_of_ble_eq_true g1
    have lo : ∀ t ∈ Ic z, ∀ b ∈ Ic x, ∀ c ∈ Ic y, ((d : ℝ) / 16384 ^ 2) ^ 2 ≤ Δ t b c := fun t ht b hb c hc => by
      rcases g2 with hh | hh
      · exact lo_sound hx hy hh ht hb hc
      · have := lo_sound hz1 hy hh hb ht hc
        have s : Δ b t c = Δ t b c := by unfold Δ; ring
        rwa [s] at this
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h)
    have dv : ∀ t ∈ Ic z, ∀ b ∈ Ic x, ∀ c ∈ Ic y, |t - b * c| ≤ dev z.a z.b x.a x.b y.a y.b / 16384 ^ 2 :=
      fun t ht b hb c hc => dev_ge ht hb hc
    have nv : ∀ t ∈ Ic z, ∀ b ∈ Ic x, ∀ c ∈ Ic y,
        |1 + t - b - c| ≤ mx (Nat.sub (16384 + z.b) (x.a + y.a)) (Nat.sub (x.b + y.b) (16384 + z.a)) / 16384 := by
      intro t ht b hb c hc
      have e1 := sub_ge (16384 + z.b) (x.a + y.a)
      have e2 := sub_ge (x.b + y.b) (16384 + z.a)
      have m1 : ((Nat.sub (16384 + z.b) (x.a + y.a) : ℕ) : ℝ) ≤ mx (Nat.sub (16384 + z.b) (x.a + y.a)) (Nat.sub (x.b + y.b) (16384 + z.a)) := by
        rw [mx_eq]; exact_mod_cast Nat.le_max_left ..
      have m2 : ((Nat.sub (x.b + y.b) (16384 + z.a) : ℕ) : ℝ) ≤ mx (Nat.sub (16384 + z.b) (x.a + y.a)) (Nat.sub (x.b + y.b) (16384 + z.a)) := by
        rw [mx_eq]; exact_mod_cast Nat.le_max_right ..
      push_cast at e1 e2
      have t1 := ht.1; have t2 := ht.2; have b1 := hb.1; have b2 := hb.2; have c1 := hc.1; have c2 := hc.2
      rw [le_div_iff₀ (by norm_num)]
      rw [div_le_iff₀ (by norm_num)] at t1 b1 c1
      rw [le_div_iff₀ (by norm_num)] at t2 b2 c2
      rw [show |1 + t - b - c| * 16384 = |(1 + t - b - c) * 16384| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16384)], abs_le]
      constructor <;> linarith
    simp only [Nat.cast_mul, Nat.cast_add, wr, Nat.cast_ofNat] at h
    generalize ((mx (Nat.sub (16384 + z.b) (x.a + y.a)) (Nat.sub (x.b + y.b) (16384 + z.a)) : ℕ) : ℝ) = M at *
    generalize ((dev z.a z.b x.a x.b y.a y.b : ℕ) : ℝ) = G at *
    have key : (z.e : ℝ) * ((16384 + z.b) * (16384 + z.b)) ≤
        ((x.a + y.a) / e - 16384 * (M * G) * (16384 + z.b) / (d * (d * d))) * (16384 * ((z.b - z.a) * (z.b - z.a)) * 134217728) := by
      have r : ((x.a + y.a : ℝ) / e - 16384 * (M * G) * (16384 + z.b) / (d * (d * d))) =
          ((x.a + y.a) * (d * (d * d)) - 16384 * (M * G) * (16384 + z.b) * e) / (e * (d * (d * d))) := by field_simp
      rw [r, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have wp : (0 : ℝ) < 16384 * ((z.b - z.a) * (z.b - z.a)) * 134217728 := by
      have : (0 : ℝ) < z.b - z.a := by rw [← wr]; exact_mod_cast Nat.sub_pos_of_lt hz
      positivity
    refine main _ key (nonneg_of_mul_nonneg_left (le_trans (by positivity) key) wp) fun t ht b hb c hc => ?_
    have t0 := z0.trans ht.1
    have u : (1 + t : ℝ) ≤ (16384 + z.b) / 16384 := by
      have := ht.2
      calc (1 + t : ℝ) ≤ 1 + z.b / 16384 := by linarith
        _ = _ := by ring
    have v1 := nv t ht b hb c hc
    have v2 := dv t ht b hb c hc
    have M0 : 0 ≤ M / 16384 := (abs_nonneg _).trans v1
    have G0 : 0 ≤ G / 16384 ^ 2 := (abs_nonneg _).trans v2
    have ab : |(1 + t - b - c) * ((t - b * c) * (1 + t))| ≤ M / 16384 * (G / 16384 ^ 2 * ((16384 + z.b) / 16384)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + t)]
      exact mul_le_mul v1 (mul_le_mul v2 u (by linarith) G0) (by positivity) M0
    have s := sum_bad (by positivity : (0 : ℝ) < d / 16384 ^ 2) (lo t ht b hb c hc) (by positivity : (0 : ℝ) < e / 16384 ^ 2)
      (hi t ht b hb c hc) a0 (a1 b hb c hc) (by positivity) (abs_le.mp ab).1
    refine le_trans (le_of_eq ?_) s
    field_simp
end T21.Face
#print axioms T21.Face.cred_sound
