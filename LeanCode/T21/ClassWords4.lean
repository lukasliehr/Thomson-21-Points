import T21.ClassStar

/-! # The words of one degree, divided by the first letter -/
namespace T21.Cls

/-- the first letter in four pieces -/
theorem words_four {f : ℕ → ℕ → Bool} {K P s C : ℕ} (n : ℕ) (h0 : letter (words f K n) K P s C 0 = true) (h1 : letter (words f K n) K P s C 1 = true)
    (h2 : letter (words f K n) K P s C 2 = true) (h3 : letter (words f K n) K P s C 3 = true) : words f K (n + 1) P s C = true := by
  show (Bool.rec false (Bool.rec false (Bool.rec false (letter (words f K n) K P s C 3) (letter (words f K n) K P s C 2)) (letter (words f K n) K P s C 1))
    (letter (words f K n) K P s C 0) : Bool) = true
  rw [h0, h1, h2]; exact h3
end T21.Cls
