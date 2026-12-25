import T21.GenClass

/-! # A long list of hulls is good: the list is halved again and again

`goodHulls HH n 0` shifts the whole list once per hull, and the kernel keeps all these numbers (20 GB for 10,000 hulls). `goodS` cuts the list into halves. -/
namespace T21.Gen
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100

/-- the first `m` hulls of `H` are good, `m ≤ 2^n` -/
def goodS : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun H m => Bool.rec (darts 38 (hullAt H 0) 0) true (Nat.beq m 0)) fun n ih H m =>
    Bool.rec (force (Nat.mul 912 (Nat.pow 2 n)) fun s => and (force (Nat.land H (Nat.sub (Nat.pow 2 s) 1)) fun L => ih L (Nat.pow 2 n))
      (force (Nat.shiftRight H s) fun R => force (Nat.sub m (Nat.pow 2 n)) fun m' => ih R m')) (ih H m) (Nat.ble m (Nat.pow 2 n))

theorem hullAt_bit (H k i : ℕ) : (hullAt H k).testBit i = (H.testBit (912 * k + i) && decide (i < 912)) := by
  show ((H >>> (912 * k)) &&& (1 <<< 912 - 1)).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
theorem hullAt_low {H N k : ℕ} (h : k < N) : hullAt (Nat.land H (2 ^ (912 * N) - 1)) k = hullAt H k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [hullAt_bit, hullAt_bit]
  show ((H &&& (2 ^ (912 * N) - 1)).testBit (912 * k + i) && decide (i < 912)) = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 912
  · have : 912 * k + i < 912 * N := by nlinarith
    simp [this]
  · simp [hi]
theorem hullAt_high {H N k : ℕ} : hullAt (Nat.shiftRight H (912 * N)) k = hullAt H (N + k) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [hullAt_bit, hullAt_bit]
  show ((H >>> (912 * N)).testBit (912 * k + i) && decide (i < 912)) = _
  rw [Nat.testBit_shiftRight, show 912 * N + (912 * k + i) = 912 * (N + k) + i by ring]

theorem goodS_ok : ∀ {n H m : ℕ}, goodS n H m = true → m ≤ 2 ^ n → ∀ k < m, darts 38 (hullAt H k) 0 = true
  | 0, H, m, h, hm, k, hk => by
    obtain rfl : m = 1 := by simp at hm; omega
    obtain rfl : k = 0 := by omega
    exact h
  | n + 1, H, m, h, hm, k, hk => by
    have h : @Bool.rec (fun _ => Bool) (and (goodS n (Nat.land H (2 ^ (912 * 2 ^ n) - 1)) (2 ^ n))
      (goodS n (Nat.shiftRight H (912 * 2 ^ n)) (m - 2 ^ n))) (goodS n H m) (Nat.ble m (2 ^ n)) = true := h
    cases c : Nat.ble m (2 ^ n) <;> rw [c] at h
    · obtain ⟨h1, h2⟩ := and_iff.mp h
      rcases Nat.lt_or_ge k (2 ^ n) with l | l
      · rw [← hullAt_low l]; exact goodS_ok h1 le_rfl k l
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
        rw [← hullAt_high]
        exact goodS_ok h2 (by rw [pow_succ] at hm; omega) j (by omega)
    · exact goodS_ok h (Nat.ble_eq.mp c) k hk

theorem goodHulls_of {H : ℕ} : ∀ {n k0 : ℕ}, (∀ j < n, darts 38 (hullAt H (k0 + j)) 0 = true) → goodHulls H n k0 = true
  | 0, _, _ => rfl
  | n + 1, k0, h => and_iff.mpr ⟨h 0 (by omega), goodHulls_of fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show k0 + (j + 1) = k0 + 1 + j by ring] at this⟩

/-- **The list is good**, for up to `2^n` hulls -/
theorem good_of {H m : ℕ} (n : ℕ) (h : and (Nat.ble m (2 ^ n)) (goodS n H m) = true) : goodHulls H m 0 = true := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  exact goodHulls_of fun j hj => by rw [zero_add]; exact goodS_ok h2 (Nat.ble_eq.mp h1) j hj

end T21.Gen
#print axioms T21.Gen.good_of
