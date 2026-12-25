import T21.FaceMain
import T21.FaceChkX

/-! # The nodes of the grid with one long side that a face of the hull can come near -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

/-- The circumradius bound for a face: long side `a`, sum `s` of the squares of the two others. -/
def Circ (a s : ℝ) : Prop := 156640000 / 100000000 * (a - s) ^ 2 ≤ s ^ 2 * (156640000 / 100000000 - a)

theorem circ_out {a s a0 τ : ℝ} (h : Circ a s) (hs : 0 ≤ s) (h0 : a0 ≤ a) (h1 : τ < a0) (h2 : a0 ≤ 156640000 / 100000000)
    (h3 : τ ^ 2 * (156640000 / 100000000 - a0) < 156640000 / 100000000 * (a0 - τ) ^ 2) : τ < s := by
  by_contra! le
  unfold Circ at h
  have d : (a0 - τ) ^ 2 ≤ (a - s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rcases le_or_gt a (156640000 / 100000000) with c | c
  · have : s ^ 2 * (156640000 / 100000000 - a) ≤ τ ^ 2 * (156640000 / 100000000 - a0) :=
      mul_le_mul (pow_le_pow_left₀ hs le 2) (by linarith) (by linarith) (sq_nonneg _)
    linarith
  · have : s ^ 2 * (156640000 / 100000000 - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have := mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr h2)
    linarith

theorem live_eq {a b c : ℕ} (ha : a < 21) (hb : b < 40) (hc : c < 40) (h : LvM a b c) :
    lane (Xa a) (40 * b + c) = lane (Ma a) (40 * b + c) ∧ lane (Xt1 a) (40 * b + c) = lane (Mt1 a) (40 * b + c) := by
  have h1 := allL_get (lvX a ha) (j := b) (by rw [lenS]; exact hb) ⟨0, 0, 0, 0, 0⟩
  have h2 := allL_get h1 (j := c) (by rw [lenS]; exact hc) ⟨0, 0, 0, 0, 0⟩
  simp only [zero_add, Bool.or_eq_true, Bool.and_eq_true] at h2
  rcases h2 with h2 | h2
  · exact absurd (Nat.le_of_ble_eq_true h2) (not_le.mpr h)
  · exact ⟨Nat.eq_of_beq_eq_true h2.1, Nat.eq_of_beq_eq_true h2.2⟩

theorem live_cell {i j k : ℕ} (hi : i + 1 < axL.length) (hj : j + 1 < axS.length) (hk : k + 1 < axS.length) {x y z : ℝ}
    (hx : x ∈ Set.Icc (pt axL i) (pt axL (i+1))) (hy : y ∈ Set.Icc (pt axS j) (pt axS (j+1))) (hz : z ∈ Set.Icc (pt axS k) (pt axS (k+1)))
    (y1 : y ≤ 1) (z1 : z ≤ 1) (h : Circ (2 - 2 * x) ((2 - 2 * y) + (2 - 2 * z))) : Corners i j k LvM := by
  intro a b c ha hb hc
  have hx := cell_mem axis_L hi ha hx
  have hy := cell_mem axis_S hj hb hy
  have hz := cell_mem axis_S hk hc hz
  rw [lenL] at hi; rw [lenS] at hj hk
  have a21 : a < 21 := by omega
  have t := thrX a a21
  simp only [thrOK, Bool.and_eq_true] at t
  obtain ⟨t1, t2, t3⟩ := t
  have t1 := Nat.le_of_ble_eq_true t1
  have t2 := Nat.le_of_ble_eq_true t2
  have t3 := Nat.le_of_ble_eq_true t3
  have na := axis_L.nice a (by rw [lenL]; exact a21)
  have nb := axis_S.nice b (by rw [lenS]; omega)
  have nc := axis_S.nice c (by rw [lenS]; omega)
  have na2 : (axL.getD a ⟨0, 0, 0, 0, 0⟩).h < 16384 := na.2.2
  have ux := hx.2
  have ly := hy.1
  have lz := hz.1
  change x ≤ ((axL.getD a ⟨0, 0, 0, 0, 0⟩).h : ℝ) / 16384 at ux
  generalize (axL.getD a ⟨0, 0, 0, 0, 0⟩).h = H at *
  unfold LvM
  generalize thrM.getD a 0 = T at *
  generalize (nd axS b).l = lb at *
  generalize (nd axS c).l = lc at *
  have hH : H < 16384 := na2
  have eA : ((Nat.sub 16384 H : ℕ) : ℝ) = 16384 - H := by rw [Nat.sub_eq, Nat.cast_sub hH.le]; norm_num
  generalize Nat.sub 16384 H = A at *
  have t1' : (T : ℝ) < A := by exact_mod_cast t1
  have t2' : (100000000 : ℝ) * A ≤ 156640000 * 8192 := by exact_mod_cast t2
  have t3' : ((T : ℝ) * T) * (156640000 * 8192 - 100000000 * A) < (156640000 * 8192) * ((A - T) * (A - T)) := by
    have e1 : ((Nat.sub (Nat.mul 156640000 8192) (Nat.mul 100000000 A) : ℕ) : ℝ) = 156640000 * 8192 - 100000000 * A := by
      rw [Nat.sub_eq, Nat.cast_sub t2, Nat.mul_eq, Nat.mul_eq]; push_cast; ring
    have e2 : ((Nat.sub A T : ℕ) : ℝ) = A - T := by rw [Nat.sub_eq, Nat.cast_sub (by exact_mod_cast t1'.le)]
    have t3 := Nat.lt_of_succ_le t3
    have t3 := (Nat.cast_lt (α := ℝ)).mpr t3
    simp only [Nat.mul_eq, Nat.cast_mul] at t3
    simp only [Nat.mul_eq] at e1
    rw [e1, e2] at t3
    exact_mod_cast t3
  have out := circ_out (a0 := A / 8192) (τ := T / 8192) h (by linarith) (by rw [eA]; linarith) (div_lt_div_of_pos_right t1' (by norm_num))
    (by rw [div_le_iff₀ (by norm_num)]; linarith) (by
      have : (T / 8192 : ℝ) ^ 2 * (156640000 / 100000000 - A / 8192) = ((T : ℝ) * T) * (156640000 * 8192 - 100000000 * A) / (8192 ^ 3 * 100000000) := by ring
      rw [this, show 156640000 / 100000000 * (A / 8192 - T / 8192 : ℝ) ^ 2 = (156640000 * 8192) * ((A - T) * (A - T)) / (8192 ^ 3 * 100000000) by ring]
      exact div_lt_div_of_pos_right t3' (by norm_num))
  rw [div_lt_iff₀ (by norm_num)] at out
  rw [div_le_iff₀ (by norm_num)] at ly lz
  have eb : ((16384 - lb : ℕ) : ℝ) = 16384 - lb := by rw [Nat.cast_sub (by omega)]; norm_num
  have ec : ((16384 - lc : ℕ) : ℝ) = 16384 - lc := by rw [Nat.cast_sub (by omega)]; norm_num
  have : (T : ℝ) < ((16384 - lb + (16384 - lc) : ℕ) : ℝ) := by rw [Nat.cast_add, eb, ec]; linarith
  exact_mod_cast this
end T21.Face
#print axioms T21.Face.live_eq
#print axioms T21.Face.live_cell
