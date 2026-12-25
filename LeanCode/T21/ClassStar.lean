import T21.ClassSum
import T21.ClassKernel

/-! # The star check of a class certificate is sound -/

namespace T21.Cls
open Finset

@[simp] theorem force_eq (e : ℕ) (f : ℕ → Bool) : force e f = f e := rfl
theorem mn_le_left (a b : ℕ) : mn a b ≤ a := by
  unfold mn; cases h : Nat.ble a b
  · have : ¬a ≤ b := fun g => by rw [Nat.ble_eq.mpr g] at h; cases h
    show b ≤ a; omega
  · exact le_rfl
theorem mn_le_right (a b : ℕ) : mn a b ≤ b := by
  unfold mn; cases h : Nat.ble a b
  · exact le_rfl
  · exact Nat.ble_eq.mp h

/-- The value of a corner: `Q` is the number of the four letters, `x`, `y` say whether the two spokes are long. -/
def cor (M Q : ℕ) (x y : Bool) : ℕ := ent (chunk M Q) (48 * x.toNat + 24 * y.toNat)

theorem dp_sound {th M : ℕ} : ∀ (n Q : ℕ) (st : Bool → Bool → ℕ),
    dp th M n Q (st false false) (st false true) (st true false) (st true true) = true →
    ∀ y : ℕ → Bool, th ≤ st (y n) (y 0) + ∑ j ∈ range n, cor M (Q >>> (2 * j)) (y j) (y (j + 1))
  | 0, Q, st, h, y => by
    have h : Bool.rec false (Nat.ble th (st true true)) (Nat.ble th (st false false)) = true := h
    cases a : Nat.ble th (st false false)
    · rw [a] at h; cases h
    · rw [a] at h
      have h1 := Nat.ble_eq.mp a; have h2 := Nat.ble_eq.mp h
      simp only [range_zero, sum_empty, add_zero]
      cases y 0
      · exact h1
      · exact h2
  | n + 1, Q, st, h, y => by
    let st' : Bool → Bool → ℕ := fun s e => mn (st s false + cor M Q false e) (st s true + cor M Q true e)
    have h' : dp th M n (Q >>> 2) (st' false false) (st' false true) (st' true false) (st' true true) = true := h
    have ih := dp_sound n (Q >>> 2) st' h' (fun j => y (j + 1))
    have one : st' (y (n + 1)) (y 1) ≤ st (y (n + 1)) (y 0) + cor M Q (y 0) (y 1) := by
      cases y 0
      · exact mn_le_left _ _
      · exact mn_le_right _ _
    rw [sum_range_succ']
    have e : ∀ j, Q >>> 2 >>> (2 * j) = Q >>> (2 * (j + 1)) := fun j => by rw [← Nat.shiftRight_add]; congr 1; ring
    simp only [e] at ih
    simp only [mul_zero, Nat.shiftRight_zero, zero_add] at *
    omega


/-- The number of a word. -/
def num (c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, c i * 4 ^ i

theorem num_succ (c : ℕ → ℕ) (n : ℕ) : num c (n + 1) = num c n + c n * 4 ^ n := sum_range_succ _ _
theorem num_add (c : ℕ → ℕ) (a b : ℕ) : num c (a + b) = num c a + 4 ^ a * num (fun j => c (a + j)) b := by
  rw [num, sum_range_add, num, num, mul_sum]; congr 1
  exact sum_congr rfl fun j _ => by rw [pow_add]; ring
theorem num_lt {c : ℕ → ℕ} : ∀ {n : ℕ}, (∀ i < n, c i < 4) → num c n < 4 ^ n
  | 0, _ => by simp [num]
  | n + 1, h => by
    have := num_lt (n := n) fun i hi => h i (by omega)
    have h1 := h n (by omega)
    rw [num_succ, pow_succ]; nlinarith [pow_pos (show 0 < 4 by norm_num) n]
theorem num_congr {c c' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, c i = c' i) : num c n = num c' n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem num_shift {c : ℕ → ℕ} {a b : ℕ} (h : ∀ i < a, c i < 4) : num c (a + b) >>> (2 * a) = num (fun j => c (a + j)) b := by
  rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ (2 * a) = 4 ^ a by rw [pow_mul]; norm_num, num_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (num_lt h), zero_add]
theorem num_low {c : ℕ → ℕ} {a b : ℕ} (h : ∀ i < a, c i < 4) : num c (a + b) % 4 ^ a = num c a := by
  rw [num_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (num_lt h)]
theorem window {e : ℕ → ℕ} {n i : ℕ} (h : ∀ j < n, e j < 4) (hi : i + 4 ≤ n) :
    Nat.land (num e n >>> (2 * i)) 255 = num (fun j => e (i + j)) 4 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_assoc, num_shift fun j hj => h j (by omega)]
  show _ &&& 255 = _
  rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 8 = 4 ^ 4 by norm_num]
  exact num_low fun j hj => h _ (by omega)

/-- The word with one letter in front and two at the end. -/
def ext (c : ℕ → ℕ) (h j : ℕ) : ℕ := c ((j + h - 1) % h)

theorem cyc_num {c : ℕ → ℕ} {h : ℕ} (h2 : 2 ≤ h) (hc : ∀ i < h, c i < 4) : cyc h (num c h) = num (ext c h) (h + 3) := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have l1 : num c (g + 1) >>> (2 * g) = c g := by
    rw [num_shift fun i hi => hc i (by omega)]; simp [num]
  have l2 : num c (g + 1) &&& 15 = c 0 + 4 * c 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 4 = 4 ^ 2 by norm_num,
      show k + 1 + 1 = 2 + k by ring, num_low fun j hj => hc j (by omega)]
    simp [num, sum_range_succ]; ring
  show num c (g + 1) >>> (2 * (g + 1 - 1)) + 4 * num c (g + 1) + (num c (g + 1) &&& 15) <<< (2 * (g + 1 + 1)) = _
  rw [Nat.add_sub_cancel, l1, l2, Nat.shiftLeft_eq, show g + 1 + 3 = 1 + (g + 1 + 2) by ring, num_add (ext c (g + 1)) 1 (g + 1 + 2),
    num_add (fun j => ext c (g + 1) (1 + j)) (g + 1) 2]
  have e0 : num (ext c (g + 1)) 1 = c g := by simp [num, ext]
  have e1 : num (fun j => ext c (g + 1) (1 + j)) (g + 1) = num c (g + 1) :=
    num_congr fun i hi => by rw [ext, show 1 + i + (g + 1) - 1 = i + (g + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have e2 : num (fun j => ext c (g + 1) (1 + (g + 1 + j))) 2 = c 0 + 4 * c 1 := by
    have a0 : ext c (g + 1) (1 + (g + 1 + 0)) = c 0 := by
      rw [ext, show 1 + (g + 1 + 0) + (g + 1) - 1 = 0 + (g + 1) + (g + 1) by omega, Nat.add_mod_right, Nat.add_mod_right, Nat.zero_mod]
    have a1 : ext c (g + 1) (1 + (g + 1 + 1)) = c 1 := by
      rw [ext, show 1 + (g + 1 + 1) + (g + 1) - 1 = 1 + (g + 1) + (g + 1) by omega, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [num, sum_range_succ, range_zero, sum_empty, a0, a1]; ring
  rw [e0, e1, e2, pow_mul]; norm_num [pow_succ]; ring

theorem chunk_land (M Q : ℕ) : chunk M (Nat.land Q 255) = chunk M Q := by
  unfold chunk
  have : Nat.land (Nat.land Q 255) 255 = Nat.land Q 255 := by
    show (Q &&& 255) &&& 255 = Q &&& 255
    rw [Nat.and_assoc, Nat.and_self]
  rw [this]

/-- The check for one word covers all choices of long spokes. -/
theorem star_sound {th M h big : ℕ} (h2 : 2 ≤ h) {c : ℕ → ℕ} (hc : ∀ i < h, c i < 4)
    (ok : dp th M h (cyc h (num c h)) 0 big big 0 = true) (y : ℕ → Bool) (hy : y h = y 0) :
    th ≤ ∑ i ∈ range h, cor M (num (fun j => ext c h (i + j)) 4) (y i) (y (i + 1)) := by
  have s := dp_sound h (cyc h (num c h)) (fun s e => if s = e then 0 else big) ok y
  simp only [hy, if_true, zero_add] at s
  refine s.trans_eq (sum_congr rfl fun i hi => ?_)
  have hi := mem_range.mp hi
  rw [cor, cor, ← chunk_land, cyc_num h2 hc, window (fun j _ => ?_) (by omega)]
  exact hc _ (Nat.mod_lt _ (by omega))

/-! ### All words -/

def pack (k : ℕ → ℕ) : ℕ := k 0 + 256 * k 1 + 65536 * k 2 + 16777216 * k 3
def byt (K d : ℕ) : ℕ := Nat.land (Nat.shiftRight K (Nat.mul 8 d)) 255

theorem byt_lt (K d : ℕ) : byt K d < 256 := by
  show _ &&& 255 < 256
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
theorem byt_digits {a b c z : ℕ} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hz : z < 256) :
    (a + 256 * b + 65536 * c + 16777216 * z) % 256 = a ∧
    (a + 256 * b + 65536 * c + 16777216 * z) / 256 % 256 = b ∧
    (a + 256 * b + 65536 * c + 16777216 * z) / 65536 % 256 = c ∧
    (a + 256 * b + 65536 * c + 16777216 * z) / 16777216 % 256 = z := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem byt_eq (K d : ℕ) : byt K d = K / 2 ^ (8 * d) % 256 := by
  show (K >>> (8 * d)) &&& 255 = _
  rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
theorem byt_pack {k : ℕ → ℕ} (hk : ∀ d < 4, k d < 256) {d : ℕ} (hd : d < 4) : byt (pack k) d = k d := by
  obtain ⟨e0, e1, e2, e3⟩ := byt_digits (hk 0 (by norm_num)) (hk 1 (by norm_num)) (hk 2 (by norm_num)) (hk 3 (by norm_num))
  rw [byt_eq, pack]
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with h | h | h | h
  · rw [h, show 2 ^ (8 * 0) = 1 by norm_num, Nat.div_one]; exact e0
  · rw [h, show 2 ^ (8 * 1) = 256 by norm_num]; exact e1
  · rw [h, show 2 ^ (8 * 2) = 65536 by norm_num]; exact e2
  · rw [h, show 2 ^ (8 * 3) = 16777216 by norm_num]; exact e3
theorem pack_one (k : ℕ → ℕ) {d : ℕ} (hd : d < 4) : pack k + 1 <<< (8 * d) = pack fun e => k e + if d = e then 1 else 0 := by
  unfold pack
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  all_goals simp [Nat.shiftLeft_eq]
  all_goals ring
theorem four {b0 b1 b2 b3 : Bool}
    (h : (Bool.rec false (Bool.rec false (Bool.rec false b3 b2) b1) b0 : Bool) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true := by
  cases b0
  · cases h
  cases b1
  · cases h
  cases b2
  · cases h
  exact ⟨rfl, rfl, rfl, h⟩
/-- how many of the first `n` letters are `d` -/
def cnt (c : ℕ → ℕ) (n d : ℕ) : ℕ := ((range n).filter fun i => c i = d).card

theorem cnt_succ (c : ℕ → ℕ) (n d : ℕ) : cnt c (n + 1) d = (if c 0 = d then 1 else 0) + cnt (fun j => c (j + 1)) n d := by
  simp only [cnt, card_filter]
  rw [sum_range_succ', add_comm]
theorem num_succ' (c : ℕ → ℕ) (n : ℕ) : num c (n + 1) = c 0 + 4 * num (fun j => c (j + 1)) n := by
  rw [add_comm n 1, num_add]; simp [num, add_comm]

theorem letter_eq (ih : ℕ → ℕ → ℕ → Bool) (K P s C d : ℕ) :
    letter ih K P s C d = Bool.rec true (ih (P + d <<< s) (s + 2) (C + 1 <<< (8 * d))) (Nat.blt (byt C d) (byt K d)) := rfl
theorem words_succ (f : ℕ → ℕ → Bool) (K n P s C : ℕ) : words f K (n + 1) P s C =
    Bool.rec false (Bool.rec false (Bool.rec false (letter (words f K n) K P s C 3) (letter (words f K n) K P s C 2))
      (letter (words f K n) K P s C 1)) (letter (words f K n) K P s C 0) := rfl

theorem words_sound {f : ℕ → ℕ → Bool} {K : ℕ} : ∀ (n P s : ℕ) (k : ℕ → ℕ), words f K n P s (pack k) = true →
    ∀ c : ℕ → ℕ, (∀ i < n, c i < 4) → (∀ d < 4, k d + cnt c n d ≤ byt K d) →
      f (P + 2 ^ s * num c n) (pack fun d => k d + cnt c n d) = true
  | 0, P, s, k, h, c, _, _ => by
    have h : f P (pack k) = true := h
    simpa [num, cnt] using h
  | n + 1, P, s, k, h, c, hc, hk => by
    have small : ∀ d < 4, k d < 256 := fun d hd => by have := hk d hd; have := byt_lt K d; omega
    rw [words_succ] at h
    obtain ⟨b0, b1, b2, b3⟩ := four h
    have c0 := hc 0 (by omega)
    have hb : letter (words f K n) K P s (pack k) (c 0) = true := by
      obtain e | e | e | e : c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 ∨ c 0 = 3 := by omega
      all_goals rw [e]; assumption
    have lt : byt (pack k) (c 0) < byt K (c 0) := by
      rw [byt_pack small c0]
      have := hk _ c0; rw [cnt_succ, if_pos rfl] at this; omega
    have blt : Nat.blt (byt (pack k) (c 0)) (byt K (c 0)) = true := Nat.ble_eq.mpr lt
    rw [letter_eq, blt] at hb
    have hb : words f K n (P + c 0 <<< s) (s + 2) (pack k + 1 <<< (8 * c 0)) = true := hb
    rw [pack_one k c0] at hb
    have ih := words_sound n _ _ _ hb (fun j => c (j + 1)) (fun i hi => hc _ (by omega)) fun d hd => by
      have := hk d hd; rw [cnt_succ] at this; omega
    have e1 : P + c 0 <<< s + 2 ^ (s + 2) * num (fun j => c (j + 1)) n = P + 2 ^ s * num c (n + 1) := by
      rw [num_succ', Nat.shiftLeft_eq, pow_add]; ring
    have e2 : (fun d => (k d + if c 0 = d then 1 else 0) + cnt (fun j => c (j + 1)) n d) = fun d => k d + cnt c (n + 1) d := by
      funext d; rw [cnt_succ]; ring
    rw [e1, e2] at ih; exact ih

end T21.Cls
