import T21.EightDeg
import T21.EightNine
import T21.EightMult
import T21.EightEZ
import T21.EightEO
import T21.EightEM

/-! # No vertex of a minimizer has degree 8 or more: five certificates, no search

degree at least 9 (`Nine`); two vertices of degree 8 (`Mult`); one vertex of degree 8 with `n7 = 0` (`EZ`), `n7 = 1` (`EO`), `n7 ≥ 2` (`EM`) -/
namespace T21.C8
open T21.CaseGeometry Finset
open scoped Classical

theorem nd_le {Y : Config} (A : Faceted Y) (h : ℕ) : nd A h ≤ 21 := (card_le_univ _).trans_eq (Fintype.card_fin 21)

/-- not two vertices of degree 8 -/
theorem two (h07 : Known) : Shut8 fun _ _ z => 2 ≤ z := fun Y hY A le q =>
  Mult.top h07 Y hY A le ⟨⟨Nat.zero_le _, nd_le A 4⟩, ⟨Nat.zero_le _, nd_le A 7⟩, q, nd_le A 8⟩

/-- not one vertex of degree 8 -/
theorem one (h07 : Known) : Shut8 fun _ _ z => z = 1 := fun Y hY A le q => by
  have a := nd_le A 4; have b := nd_le A 7
  have z : 1 ≤ nd A 8 ∧ nd A 8 ≤ 1 := ⟨q.ge, q.le⟩
  rcases Nat.lt_or_ge (nd A 7) 1 with c | c
  · exact EZ.top h07 Y hY A le ⟨⟨Nat.zero_le _, a⟩, ⟨Nat.zero_le _, Nat.le_of_lt_succ c⟩, z⟩
  rcases Nat.lt_or_ge (nd A 7) 2 with d | d
  · exact EO.top h07 Y hY A le ⟨⟨Nat.zero_le _, a⟩, ⟨c, Nat.le_of_lt_succ d⟩, z⟩
  · exact EM.top h07 Y hY A le ⟨⟨Nat.zero_le _, a⟩, ⟨d, b⟩, z⟩

/-- **all degrees are at most 7** -/
theorem seven (h07 : Known) : Gen.SDeg :=
  sdeg (L := []) ⟨Nine.top h07, two h07, shut_mono (fun _ _ _ h => h.1) (one h07), fun _ hp => absurd hp List.not_mem_nil⟩
end T21.C8
#print axioms T21.C8.seven
