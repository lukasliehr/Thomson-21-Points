import Mathlib.Data.Nat.Bitwise

/-! # Two masks for the same list -/
namespace T21.HC1

/-- a number whose bit is set in one of two masks -/
theorem or_mask {n G H : ℕ} {P : ℕ → Prop} (h1 : ∀ k < n, G.testBit k = true → P k) (h2 : ∀ k < n, H.testBit k = true → P k) : ∀ k < n, (Nat.lor G H).testBit k = true → P k := by
  intro k hk h
  rw [show (Nat.lor G H).testBit k = (G.testBit k || H.testBit k) from Nat.testBit_or G H k, Bool.or_eq_true] at h
  exact h.elim (h1 k hk) (h2 k hk)

/-- the empty mask -/
theorem no_mask {n : ℕ} {P : ℕ → Prop} : ∀ k < n, (0 : ℕ).testBit k = true → P k := fun k _ h => absurd h (by simp)

end T21.HC1
