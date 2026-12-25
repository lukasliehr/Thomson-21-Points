import T21.CellStops
namespace T21.Ref.Cell.Target
theorem eqb (x y : Nat) : Nat.beq x y = decide (x=y) := by
  by_cases e : x=y
  · subst y; simp
  · rw [decide_eq_false e]; cases k : Nat.beq x y
    · rfl
    · exact (e (Nat.eq_of_beq_eq_true k)).elim
theorem leb (x y : Nat) : Nat.ble x y = decide (x≤y) := by
  by_cases e : x≤y
  · rw [decide_eq_true e]; exact Nat.ble_eq.mpr e
  · rw [decide_eq_false e]; cases k : Nat.ble x y
    · rfl
    · exact (e (Nat.le_of_ble_eq_true k)).elim
end T21.Ref.Cell.Target
