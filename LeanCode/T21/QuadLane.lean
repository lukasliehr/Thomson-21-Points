import T21.Lib
import T21.QuadK

/-! # Sum of the absolute values of the lanes of a number

`absK_sound`: if `Z = ∑ c_q 2^(L q)` and all `c_q` are small, the kernel function `absK` bounds `∑ |c_q|`. -/
namespace T21.Quad
open Finset K

theorem frc_eq (e : ℕ) (f : ℕ → Bool) : frc e f = f e := rfl
theorem frcZ_eq (z : ℤ) (f : ℤ → Bool) : frcZ z f = f z := by cases z <;> rfl

/-- number with the lanes `d 0, …, d (W-1)` -/
def num (L : ℕ) (d : ℕ → ℕ) (W : ℕ) : ℕ := ∑ q ∈ range W, d q * 2 ^ (L * q)

theorem num_succ (L : ℕ) (d : ℕ → ℕ) (W : ℕ) : num L d (W + 1) = 2 ^ (L * W) * d W + num L d W := by
  rw [num, sum_range_succ, num]; ring
theorem num_lt {L : ℕ} {d : ℕ → ℕ} (h : ∀ q, d q < 2 ^ L) (W : ℕ) : num L d W < 2 ^ (L * W) := by
  induction W with
  | zero => simp [num]
  | succ W ih =>
    have e : 2 ^ (L * (W + 1)) = 2 ^ (L * W) * 2 ^ L := by rw [← pow_add]; ring_nf
    have := h W
    rw [num_succ, e]
    nlinarith [Nat.mul_le_mul_left (2 ^ (L * W)) (Nat.succ_le_of_lt this)]
theorem num_land {L : ℕ} {a b : ℕ → ℕ} (ha : ∀ q, a q < 2 ^ L) (hb : ∀ q, b q < 2 ^ L) (W : ℕ) :
    num L a W &&& num L b W = num L (fun q => a q &&& b q) W := by
  induction W with
  | zero => simp [num]
  | succ W ih =>
    rw [num_succ, num_succ, num_succ, ← ih]
    refine Nat.eq_of_testBit_eq fun j => ?_
    have h : (num L a W &&& num L b W) < 2 ^ (L * W) := lt_of_le_of_lt Nat.and_le_left (num_lt ha W)
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (num_lt ha W), Nat.testBit_two_pow_mul_add _ (num_lt hb W), Nat.testBit_two_pow_mul_add _ h]
    split_ifs <;> simp [Nat.testBit_and]
theorem num_mod {L : ℕ} (hL : 0 < L) (d : ℕ → ℕ) (W : ℕ) (h : ∑ q ∈ range W, d q < 2 ^ L - 1) : num L d W % (2 ^ L - 1) = ∑ q ∈ range W, d q := by
  have h1 : 2 ^ L ≡ 1 [MOD 2 ^ L - 1] := by
    have : 2 ^ L = 1 + (2 ^ L - 1) := by have := Nat.one_le_two_pow (n := L); omega
    conv_lhs => rw [this]
    simp [Nat.ModEq]
  have h2 : num L d W ≡ ∑ q ∈ range W, d q [MOD 2 ^ L - 1] := by
    clear h
    induction W with
    | zero => rfl
    | succ W ih =>
      rw [num_succ, sum_range_succ, add_comm]
      refine ih.add ?_
      have := (h1.pow W).mul_right (d W)
      rwa [← pow_mul, one_pow, one_mul] at this
  exact (Nat.mod_eq_of_modEq h2 h)
theorem num_congr {L : ℕ} {a b : ℕ → ℕ} {W : ℕ} (h : ∀ q < W, a q = b q) : num L a W = num L b W :=
  sum_congr rfl fun q hq => by rw [h q (mem_range.1 hq)]
theorem num_mul (L k : ℕ) (d : ℕ → ℕ) (W : ℕ) : num L (fun q => k * d q) W = k * num L d W := by
  rw [num, num, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem top_eq {L : ℕ} (hL : 0 < L) (W : ℕ) : top L W = num L (fun _ => 2 ^ (L - 1)) W := by
  have g : num L (fun _ => 1) W * (2 ^ L - 1) = 2 ^ (L * W) - 1 := by
    induction W with
    | zero => simp [num]
    | succ W ih =>
      rw [num_succ, add_mul, ih, mul_one, Nat.mul_sub, mul_one, ← pow_add, show L * W + L = L * (W + 1) by ring]
      have h1 : 2 ^ (L * W) ≤ 2 ^ (L * (W + 1)) := Nat.pow_le_pow_right two_pos (by nlinarith)
      have h2 := Nat.one_le_two_pow (n := L * W)
      omega
  have p : 0 < 2 ^ L - 1 := by have := Nat.one_lt_two_pow hL.ne'; omega
  change 2 ^ (L - 1) * ((2 ^ (L * W) - 1) / (2 ^ L - 1)) = _
  rw [← g, Nat.mul_div_cancel _ p, ← num_mul]; simp

theorem pos_unfold (L H D : ℕ) (f : ℕ → Bool) : pos L H D f = f ((D &&& ((D &&& H) - (D &&& H) >>> (L - 1))) % (2 ^ L - 1)) := by
  simp only [pos, frc_eq]; rfl

theorem pos_eq {L : ℕ} (hL : 0 < L) {W : ℕ} {d : ℕ → ℕ} (hd : ∀ q, d q < 2 ^ L) (hs : ∑ q ∈ range W, (d q - 2 ^ (L - 1)) < 2 ^ L - 1)
    (f : ℕ → Bool) : pos L (top L W) (num L d W) f = f (∑ q ∈ range W, (d q - 2 ^ (L - 1))) := by
  have hh : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 := Nat.one_le_two_pow (n := L - 1)
  let t : ℕ → ℕ := fun q => if 2 ^ (L - 1) ≤ d q then 1 else 0
  have ht : ∀ q, t q ≤ 1 := fun q => by simp only [t]; split_ifs <;> simp
  have a1 : num L d W &&& top L W = 2 ^ (L - 1) * num L t W := by
    rw [top_eq hL, num_land hd (fun _ => by omega), ← num_mul]
    refine num_congr fun q _ => ?_
    simp only [t]
    rw [Nat.and_two_pow]
    have := hd q
    split_ifs with c
    · rw [Nat.testBit_eq_decide_div_mod_eq, show d q / 2 ^ (L - 1) = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]; simp
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; simp
  have a2 : 2 ^ (L - 1) * num L t W - (2 ^ (L - 1) * num L t W) >>> (L - 1) = num L (fun q => (2 ^ (L - 1) - 1) * t q) W := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by omega), num_mul, Nat.sub_mul, one_mul]
  have a3 : num L d W &&& num L (fun q => (2 ^ (L - 1) - 1) * t q) W = num L (fun q => d q - 2 ^ (L - 1)) W := by
    rw [num_land hd fun q => by have := Nat.mul_le_mul_left (2 ^ (L - 1) - 1) (ht q); omega]
    refine num_congr fun q _ => ?_
    simp only [t]
    have := hd q
    split_ifs with c
    · rw [mul_one, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]
    · rw [mul_zero, Nat.and_zero]; omega
  rw [pos_unfold]
  rw [a1, a2, a3, num_mod hL _ _ hs]

theorem absK_sound {L W : ℕ} (hL : 0 < L) {Z : ℤ} {c : ℕ → ℤ} (hZ : Z = ∑ q ∈ range W, c q * 2 ^ (L * q)) {b : ℤ} (hc : ∑ q ∈ range W, |c q| ≤ b)
    (hb : b < 2 ^ (L - 1)) {e : ℕ} (h : absK L (top L W) Z e = true) : ∑ q ∈ range W, |c q| ≤ e := by
  have hh : (2 : ℤ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hh' : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 := Nat.one_le_two_pow (n := L - 1)
  -- both signs
  have key : ∀ (s : ℤ → ℤ), (∀ x, |s x| ≤ |x|) → ∀ T : ℤ, T = ∑ q ∈ range W, s (c q) * 2 ^ (L * q) →
      ∀ f : ℕ → Bool, pos L (top L W) (Int.toNat (top L W + T)) f = f (∑ q ∈ range W, (s (c q)).toNat) := by
    intro s hs T hT f
    let d : ℕ → ℕ := fun q => if q < W then ((2 : ℤ) ^ (L - 1) + s (c q)).toNat else 0
    have hq : ∀ q < W, |s (c q)| ≤ b := fun q hq =>
      ((hs _).trans (single_le_sum (f := fun q => |c q|) (fun _ _ => abs_nonneg _) (mem_range.2 hq))).trans hc
    have d1 : ∀ q < W, (d q : ℤ) = 2 ^ (L - 1) + s (c q) := fun q h => by
      have := abs_le.1 (hq q h)
      simp only [d, if_pos h]; rw [Int.toNat_of_nonneg (by linarith)]
    have d2 : ∀ q, d q < 2 ^ L := fun q => by
      by_cases h : q < W
      · have := abs_le.1 (hq q h); have := d1 q h
        have : (d q : ℤ) < 2 ^ L := by rw [this, hh]; linarith
        exact_mod_cast this
      · simp only [d, if_neg h]; positivity
    have d3 : ∀ q < W, d q - 2 ^ (L - 1) = (s (c q)).toNat := fun q h => by
      have := d1 q h
      have e : ((2 : ℤ) ^ (L - 1)) = ((2 ^ (L - 1) : ℕ) : ℤ) := by push_cast; rfl
      rw [e] at this; omega
    have n1 : Int.toNat (top L W + T) = num L d W := by
      have : (top L W : ℤ) + T = (num L d W : ℕ) := by
        rw [top_eq hL, hT, num, num]; push_cast; rw [← sum_add_distrib]
        exact sum_congr rfl fun q hq => by rw [d1 q (mem_range.1 hq)]; ring
      rw [this, Int.toNat_natCast]
    have e1 : ∑ q ∈ range W, (d q - 2 ^ (L - 1)) = ∑ q ∈ range W, (s (c q)).toNat := sum_congr rfl fun q hq => d3 q (mem_range.1 hq)
    have e2 : ((∑ q ∈ range W, (s (c q)).toNat : ℕ) : ℤ) ≤ b := by
      push_cast
      refine le_trans (sum_le_sum fun q _ => ?_) hc
      have := (le_abs_self _).trans (hs (c q)); have := abs_nonneg (c q); omega
    have e3 : ∑ q ∈ range W, (d q - 2 ^ (L - 1)) < 2 ^ L - 1 := by
      rw [e1]
      have : ((∑ q ∈ range W, (s (c q)).toNat : ℕ) : ℤ) < ((2 ^ (L - 1) : ℕ) : ℤ) := by push_cast at e2 ⊢; linarith
      have := Int.ofNat_lt.1 this; omega
    rw [n1, pos_eq hL d2 e3, e1]
  have h' : pos L (top L W) (Int.toNat (top L W + Z)) (fun p => pos L (top L W) (Int.toNat (top L W + -Z)) fun n => Nat.ble (p + n) e) = true := h
  rw [key (fun x => x) (fun _ => le_rfl) Z hZ, key (fun x => -x) (fun x => (abs_neg x).le) (-Z) (by rw [hZ, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring)] at h'
  have h2 := Nat.le_of_ble_eq_true h'
  rw [← sum_add_distrib] at h2
  have h3 : ((∑ q ∈ range W, ((c q).toNat + (-c q).toNat) : ℕ) : ℤ) = ∑ q ∈ range W, |c q| := by
    push_cast
    refine sum_congr rfl fun q _ => ?_
    rcases le_total 0 (c q) with g | g
    · rw [abs_of_nonneg g]; omega
    · rw [abs_of_nonpos g]; omega
  rw [← h3]; exact_mod_cast h2
end T21.Quad
