import T21.OneKer4

/-! # The test of a piece with the constants of the face check

This file and the files of the pieces do not load Mathlib. `mX0`, `bX0` are the constants `mX`, `bX` of `T21/FaceConst.lean`. -/
namespace T21.One
open K T21.Face.K
noncomputable def mX0 : Nat := Nat.mul 18158513697557839872 (geo 18446744073709551616 61)
noncomputable def bX0 : Nat := Nat.pred (Nat.pow 18446744073709551616 61)
noncomputable def pieceB (R : RW) (t : List Nat) (P : PC) : Bool := pieceK mX0 bX0 R t P
/-- a proper interval of lanes -/
def Wf (s : Nat) : Prop := loS s < hiS s ∧ hiS s ≤ 60
theorem stK_sound {s : Nat} (h : stK s = true) : Wf s := by
  rw [stK, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.2, Nat.le_of_ble_eq_true h.1⟩
end T21.One
