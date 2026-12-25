import T21.ClassFaces

/-! # Meaning of the check of one word -/
noncomputable section
namespace T21.Cls
open Finset

theorem cut_cut (M k s t w : ℕ) (h : t + w ≤ s) : M / 2 ^ k % 2 ^ s / 2 ^ t % 2 ^ w = M / 2 ^ (k + t) % 2 ^ w := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add 2 k t, ← Nat.div_div_eq_div_mul]
  generalize M / 2 ^ k = N
  rw [add_assoc, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]

theorem ch_eq (M n : ℕ) : ch M n = M / 2 ^ (96 * n) % 2 ^ 96 := by
  show (M >>> (96 * n)) &&& (2 ^ 96 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
theorem chunk_eq (M Q : ℕ) : chunk M Q = M / 2 ^ (96 * (Q % 256)) % 2 ^ 96 := by
  show (M >>> (96 * (Q &&& (2 ^ 8 - 1)))) &&& (2 ^ 96 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem blkS_eq (M a s : ℕ) : blkS s M a = M / 2 ^ (s * a) % 2 ^ s := by
  have h := Nat.and_two_pow_sub_one_eq_mod (M >>> (s * a)) s
  rw [← Nat.shiftRight_eq_div_pow]; exact h
theorem chunk_blkS {s : ℕ} (hs : s = 24576) (M a Q : ℕ) : chunk (blkS s M a) Q = ch M (Q % 256 + 256 * a) := by
  have l : Q % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [chunk_eq, blkS_eq, cut_cut _ _ _ _ _ (by omega), ch_eq, show s * a + 96 * (Q % 256) = 96 * (Q % 256 + 256 * a) by rw [hs]; ring]
theorem chunk_blk (M a Q : ℕ) : chunk (blk M a) Q = ch M (Q % 256 + 256 * a) := chunk_blkS rfl M a Q

/-- the corner value with the number `n` for the long spokes `x`, `y` -/
def cv (M n : ℕ) (x y : Bool) : ℕ := ent (ch M n) (48 * x.toNat + 24 * y.toNat)
theorem cor_blk (M a Q : ℕ) (x y : Bool) : cor (blk M a) Q x y = cv M (Q % 256 + 256 * a) x y := by rw [cor, chunk_blk, cv]

theorem used_sound {A a : ℕ} : ∀ {n Q : ℕ}, used A a n Q = true → ∀ i < n, bit A ((Q >>> (2 * i)) % 256 + 256 * a) = true
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, Q, h, i, hi => by
    have h : Bool.rec false (used A a n (Q >>> 2)) (bit A ((Q &&& 255) + 256 * a)) = true := h
    cases e : bit A ((Q &&& 255) + 256 * a)
    · rw [e] at h; cases h
    · rw [e] at h
      rcases i with _ | i
      · rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod] at e; simpa using e
      · have := used_sound (n := n) h i (by omega)
        rw [← Nat.shiftRight_add] at this; rwa [show 2 * (i + 1) = 2 + 2 * i by ring]

theorem ands {a b c d : Bool} (h : (Bool.rec false (Bool.rec false (Bool.rec false d c) b) a : Bool) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a
  · cases h
  cases b
  · cases h
  cases c
  · cases h
  exact ⟨rfl, rfl, rfl, h⟩

def big : ℕ := 1099511627776

theorem leaf_eq (T : CT) (Lb B V u h P C : ℕ) : leaf T Lb B V u h P C =
    Bool.rec false (Bool.rec false (Bool.rec false
      (dp (tb B 32 4294967295 (tb Lb 8 255 P) + u * tb V 16 65535 P) (blk T.M (tb Lb 8 255 P)) h (cyc h P) 0 big big 0)
      (used T.A (tb Lb 8 255 P) h (cyc h P))) (Nat.beq (tb V 16 65535 P) (tb V 16 65535 (rev h P 0))))
      (Nat.beq (tb Lb 8 255 P) (tb Lb 8 255 (rot h P))) := rfl

/-- What the check of the word `c 0, ..., c (h-1)` says. -/
structure Leaf (T : CT) (Lb B V u h : ℕ) (c : ℕ → ℕ) : Prop where
  rot : tb Lb 8 255 (num c h) = tb Lb 8 255 (rot h (num c h))
  rev : tb V 16 65535 (num c h) = tb V 16 65535 (rev h (num c h) 0)
  bit : ∀ i < h, bit T.A (num (fun j => ext c h (i + j)) 4 + 256 * tb Lb 8 255 (num c h)) = true
  sum : ∀ y : ℕ → Bool, y h = y 0 → tb B 32 4294967295 (tb Lb 8 255 (num c h)) + u * tb V 16 65535 (num c h) ≤
    ∑ i ∈ range h, cv T.M (num (fun j => ext c h (i + j)) 4 + 256 * tb Lb 8 255 (num c h)) (y i) (y (i + 1))

theorem ext_lt {c : ℕ → ℕ} {h : ℕ} (h0 : 0 < h) (hc : ∀ i < h, c i < 4) (j : ℕ) : ext c h j < 4 := hc _ (Nat.mod_lt _ h0)
theorem win_lt {c : ℕ → ℕ} {h : ℕ} (h0 : 0 < h) (hc : ∀ i < h, c i < 4) (i : ℕ) : num (fun j => ext c h (i + j)) 4 < 256 :=
  num_lt fun j _ => ext_lt h0 hc _

theorem leaf_sound {T : CT} {Lb B V u h C : ℕ} (h2 : 2 ≤ h) {c : ℕ → ℕ} (hc : ∀ i < h, c i < 4)
    (H : leaf T Lb B V u h (num c h) C = true) : Leaf T Lb B V u h c := by
  rw [leaf_eq] at H
  obtain ⟨e1, e2, e3, e4⟩ := ands H
  have small := win_lt (c := c) (h := h) (by omega) hc
  refine ⟨Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, fun i hi => ?_, fun y hy => ?_⟩
  · have w := used_sound e3 i hi
    rw [cyc_num h2 hc] at w
    have e := window (e := ext c h) (n := h + 3) (i := i) (fun j _ => ext_lt (by omega) hc j) (by omega)
    have m (x : ℕ) : Nat.land x 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
    rw [m] at e
    rwa [e] at w
  · refine (star_sound h2 hc e4 y hy).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [cor_blk, Nat.mod_eq_of_lt (small i)]

end T21.Cls
