import T21.Cell126Read
namespace T21.Ref.Cell.K.Block126
open CAP Finset

theorem nested (k n x r s : Nat) (hs : s<n) :
    slot k (slot (k*n) x r) s = slot k x (n*r+s) := by
  rw [slot_eq (k*n), slot_mod k _ n s hs, Nat.mul_assoc, slot_div]

theorem bslot (b r s : Nat) (h : s<126) :
    slot 82 (br b r) s = slot 82 b (126*r+s) := nested 82 126 b r s h
theorem wslot (w r s : Nat) (h : s<64) :
    slot 43 (wr w r) s = slot 43 w (64*r+s) := nested 43 64 w r s h

variable {m w b i j : Nat}
theorem top_cross (h : audit m w b = true) (hi : i<63) (hj : j<63) :
    (i≤j → slot 82 b (126*i+j) = top (mr m i) i j) ∧
    slot 82 b (126*i+(63+j)) = cross i j := by
  have H := al_sound (bt h).1 hi
  simp only [frcN_eq] at H
  have Z := bt (al_sound H hj)
  rw [← bslot _ _ _ (by omega), ← bslot _ _ _ (by omega)]
  refine ⟨fun le => ?_,Nat.eq_of_beq_eq_true Z.2⟩
  have ok := Z.1
  simpa [Nat.ble_eq.mpr le] using ok

theorem inverse_lanes (h : audit m w b = true) (hi : i<63) (hj : j<63) (le : i≤j) :
    slot 82 b (126*(63+i)+(63+j)) = (slot 43 w (64*i+j) <<< 24) ∧
    slot 43 w (64*i+j) = slot 43 w (64*j+i) := by
  have H := al_sound (bt h).2 hi
  simp only [frcN_eq] at H
  have Z := al_sound H hj
  simp [Nat.ble_eq.mpr le,bot,sh,wslot _ _ _ (by omega : j<64)] at Z
  rw [← bslot _ _ _ (by omega)]
  exact Z

end T21.Ref.Cell.K.Block126
