import T21.HullCertKernel
import T21.FaceCheck

/-! # Fields of packed numbers -/
namespace T21.HC1
open Finset

/-- `w` bits from the place `s` on -/
def bt (V s w : ℕ) : ℕ := V / 2 ^ s % 2 ^ w

theorem bt_lt (V s w : ℕ) : bt V s w < 2 ^ w := Nat.mod_lt _ (by positivity)
theorem test_bt (V s w j : ℕ) : (bt V s w).testBit j = (decide (j < w) && V.testBit (s + j)) := by
  rw [bt, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
theorem fld_eq (V s w : ℕ) {m : ℕ} (h : m = 2 ^ w - 1) : Nat.land (Nat.shiftRight V s) m = bt V s w := by
  subst h
  show (V >>> s) &&& (2 ^ w - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, bt]
theorem land_eq (V w : ℕ) {m : ℕ} (h : m = 2 ^ w - 1) : Nat.land V m = bt V 0 w := by
  rw [← fld_eq V 0 w h]; rfl
theorem bt_bt (V s w t u : ℕ) (h : t + u ≤ w) : bt (bt V s w) t u = bt V (s + t) u := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [test_bt]
  by_cases hj : j < u
  · simp [hj, show t + j < w by omega, add_assoc]
  · simp [hj]
theorem bt_and (a b s w : ℕ) : bt (a &&& b) s w = bt a s w &&& bt b s w := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [test_bt, Nat.testBit_and]
  cases decide (j < w) <;> simp
theorem and_ones {x w : ℕ} (h : x < 2 ^ w) : x &&& (2 ^ w - 1) = x := by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
/-- a mask with ones in the field -/
theorem bt_mask {M s w : ℕ} (h : bt M s w = 2 ^ w - 1) (a : ℕ) : bt (a &&& M) s w = bt a s w := by
  rw [bt_and, h, and_ones (bt_lt _ _ _)]
/-- a mask with zeros in the field -/
theorem bt_mask0 {M s w : ℕ} (h : bt M s w = 0) (a : ℕ) : bt (a &&& M) s w = 0 := by rw [bt_and, h, Nat.and_zero]
theorem bt_split (V s a b : ℕ) : bt V s (a + b) = bt V s a + 2 ^ a * bt V (s + a) b := by
  unfold bt
  rw [pow_add, Nat.mod_mul, pow_add 2 s a, ← Nat.div_div_eq_div_mul]
theorem bt_full {V w : ℕ} (h : V < 2 ^ w) : bt V 0 w = V := by simp [bt, Nat.mod_eq_of_lt h]
theorem bt_zero_of_lt {V s w : ℕ} (h : V < 2 ^ s) : bt V s w = 0 := by simp [bt, Nat.div_eq_of_lt h]

/-! ### The other side of an edge -/
/-- bit `40 y + j` of a mask that has the same 40 bits in 114 lanes -/
theorem mask_bit {M m : ℕ} (h : ∀ y < 114, bt M (40 * y) 40 = m) {y j : ℕ} (hy : y < 114) (hj : j < 40) : M.testBit (40 * y + j) = m.testBit j := by
  rw [← h y hy, test_bt]; simp [hj]
theorem star_lt {U : ℕ} (h : U < 2 ^ 4560) : star U < 2 ^ 4560 := by
  unfold star
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) (Nat.xor_lt_two_pow ?_ ?_))
  all_goals first
    | exact lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
    | decide +kernel

theorem star_bit (U : ℕ) {y j : ℕ} (hy : y < 114) (hj : j < 40) : (star U).testBit (40 * y + j) =
    (((U.testBit (40 * y + j + 8) && (255 : ℕ).testBit j) || (decide (8 ≤ 40 * y + j) && U.testBit (40 * y + j - 8) && (65280 : ℕ).testBit j)) ||
      ((U.testBit (40 * y + j + 2) && (196608 : ℕ).testBit j) || (decide (2 ≤ 40 * y + j) && U.testBit (40 * y + j - 2) && (786432 : ℕ).testBit j) ||
        ((U.testBit (40 * y + j) && (1099510579200 : ℕ).testBit j) ^^ (1099510579200 : ℕ).testBit j))) := by
  unfold star
  show (((U >>> 8 &&& _) ||| (U <<< 8 &&& _)) ||| (((U >>> 2 &&& _) ||| (U <<< 2 &&& _)) ||| ((U &&& _) ^^^ _))).testBit _ = _
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  generalize U.testBit (40 * y + j) = u0
  rw [mask_bit (m := 255) (by decide +kernel) hy hj, mask_bit (m := 65280) (by decide +kernel) hy hj, mask_bit (m := 196608) (by decide +kernel) hy hj,
    mask_bit (m := 786432) (by decide +kernel) hy hj, mask_bit (m := 1099510579200) (by decide +kernel) hy hj]
  simp only [add_comm 8, add_comm 2, ge_iff_le]

/-- first label, second label, the two parts of the number of the vector, price -/
theorem star_fields (U : ℕ) {y : ℕ} (hy : y < 114) :
    bt (star U) (40 * y) 8 = bt U (40 * y + 8) 8 ∧ bt (star U) (40 * y + 8) 8 = bt U (40 * y) 8 ∧
    bt (star U) (40 * y + 16) 2 = bt U (40 * y + 18) 2 ∧ bt (star U) (40 * y + 18) 2 = bt U (40 * y + 16) 2 ∧
    bt (star U) (40 * y + 20) 20 + bt U (40 * y + 20) 20 = 1048575 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro j
    rw [test_bt, test_bt]
    by_cases hj : j < 8
    · rw [star_bit U hy (by omega), show 40 * y + 8 + j = 40 * y + j + 8 by ring]
      interval_cases j <;> simp [Nat.testBit]
    · simp [hj]
  · apply Nat.eq_of_testBit_eq; intro j
    rw [test_bt, test_bt]
    by_cases hj : j < 8
    · rw [show 40 * y + 8 + j = 40 * y + (8 + j) by ring, star_bit U hy (by omega), show 40 * y + (8 + j) - 8 = 40 * y + j by omega]
      interval_cases j <;> simp [Nat.testBit]
    · simp [hj]
  · apply Nat.eq_of_testBit_eq; intro j
    rw [test_bt, test_bt]
    by_cases hj : j < 2
    · rw [show 40 * y + 16 + j = 40 * y + (16 + j) by ring, star_bit U hy (by omega), show 40 * y + (16 + j) + 2 = 40 * y + 18 + j by omega]
      interval_cases j <;> simp [Nat.testBit]
    · simp [hj]
  · apply Nat.eq_of_testBit_eq; intro j
    rw [test_bt, test_bt]
    by_cases hj : j < 2
    · rw [show 40 * y + 18 + j = 40 * y + (18 + j) by ring, star_bit U hy (by omega), show 40 * y + (18 + j) - 2 = 40 * y + 16 + j by omega]
      interval_cases j <;> simp [Nat.testBit]
    · simp [hj]
  · have h := bt_lt U (40 * y + 20) 20
    have : bt (star U) (40 * y + 20) 20 = 2 ^ 20 - (bt U (40 * y + 20) 20 + 1) := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_two_pow_sub_succ h, test_bt, test_bt]
      by_cases hj : j < 20
      · rw [show 40 * y + 20 + j = 40 * y + (20 + j) by ring, star_bit U hy (by omega)]
        interval_cases j <;> simp [Nat.testBit]
      · simp [hj]
    omega

theorem horner_bt {a g : ℕ} (h : g < 2 ^ 40) (x : ℕ) : bt (a * 2 ^ 40 + g) (40 * (x + 1)) 40 = bt a (40 * x) 40 := by
  rw [bt, bt, show 40 * (x + 1) = 40 + 40 * x by ring, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt h, zero_add]
theorem gather_lane (V R : ℕ) : ∀ n, ∀ x < n, ∃ y, bt (gather V R n) (40 * x) 40 = bt V (40 * y) 40
  | 0, x, h => absurd h (by omega)
  | n + 1, x, h => by
    have e : gather V R (n + 1) = gather V R n * 2 ^ 40 + bt V (40 * bt R (8 * n) 8) 40 := by
      rw [← fld_eq V _ 40 (by norm_num : 1099511627775 = 2 ^ 40 - 1), ← fld_eq R _ 8 (by norm_num : 255 = 2 ^ 8 - 1)]; rfl
    have l := bt_lt V (40 * bt R (8 * n) 8) 40
    rcases x with _ | x
    · refine ⟨bt R (8 * n) 8, ?_⟩
      rw [e, bt, mul_zero, pow_zero, Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l]
    · obtain ⟨y, hy⟩ := gather_lane V R n x (by omega)
      refine ⟨y, ?_⟩
      rw [← hy, e, horner_bt l]

/-- every side has another one with the labels exchanged -/
theorem edges_sound {U R : ℕ} (hU : U < 2 ^ 4560) (h : edges U R = true) {x : ℕ} (hx : x < 114) (nz : bt U (40 * x) 8 ≠ 0) : ∃ y < 114,
    bt U (40 * x) 8 = bt U (40 * y + 8) 8 ∧ bt U (40 * x + 8) 8 = bt U (40 * y) 8 ∧
    bt U (40 * x + 16) 4 = bt U (40 * y + 16) 4 / 4 + 4 * (bt U (40 * y + 16) 4 % 4) ∧ bt U (40 * x + 20) 20 + bt U (40 * y + 20) 20 = 1048575 := by
  have h : Nat.beq (gather (star U) R 114) U = true := h
  obtain ⟨y, e⟩ := gather_lane (star U) R 114 x hx
  rw [Nat.eq_of_beq_eq_true h] at e
  have f (t w : ℕ) (hw : t + w ≤ 40) : bt U (40 * x + t) w = bt (star U) (40 * y + t) w := by rw [← bt_bt U (40 * x) 40 t w hw, e, bt_bt _ _ _ _ _ hw]
  have hy : y < 114 := by
    by_contra c
    apply nz
    have := f 0 8 (by norm_num)
    rw [add_zero, add_zero] at this
    rw [this, bt_zero_of_lt]
    exact (star_lt hU).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨a, b, c, d, g⟩ := star_fields U hy
  have s1 := bt_split U (40 * x + 16) 2 2
  have s2 := bt_split U (40 * y + 16) 2 2
  have l1 := bt_lt U (40 * y + 16) 2
  have l2 := bt_lt U (40 * y + 18) 2
  rw [show 40 * x + 16 + 2 = 40 * x + 18 by ring] at s1
  rw [show 40 * y + 16 + 2 = 40 * y + 18 by ring] at s2
  norm_num at s1 s2 l1 l2
  refine ⟨y, hy, ?_, ?_, ?_, ?_⟩
  · have := f 0 8 (by norm_num); rw [add_zero, add_zero] at this; rw [this, a]
  · rw [f 8 8 (by norm_num), b]
  · have e1 := f 16 2 (by norm_num); have e2 := f 18 2 (by norm_num)
    rw [c] at e1; rw [d] at e2
    rw [s1, s2, e1, e2]; omega
  · rw [f 20 20 (by norm_num)]; exact g
end T21.HC1
