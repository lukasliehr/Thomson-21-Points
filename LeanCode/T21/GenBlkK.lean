module
public import T21.GenCheck

/-! # Long lists of hulls in blocks

A list of more than about 10,000 hulls is too long for one number: every access copies the rest of the number, and the kernel keeps all copies.
Here the list is a tree whose leaves are blocks of 256 hulls. `hullJB` is the test `hullJ` for such a list; the numbers of the hulls have more than
16 bits, `2^16` is added for every 2 in `m`. The hull is not made a numeral before the test: the kernel files its results under the lowest
bits of the numerals, and many hulls have the same first faces, so this would be several times slower. `T21/GenBlk.lean` proves that this is the same as one long list. -/

@[expose] public noncomputable section
namespace T21.Gen
set_option linter.unusedVariables false

/-- the hull with the number `k` -/
def hullB (T : Tr) (k : Nat) : Nat := hullAt (T.get (Nat.shiftRight k 8)) (Nat.land k 255)
/-- the number of the hull in the data of the test -/
def numB (m k : Nat) : Nat := Nat.add k (Nat.shiftLeft (Nat.shiftRight m 1) 16)
def hullJB (T : Tr) (n : Nat) : List Nat → Nat → Bool
  | [m, P, Q, k], w => force (numB m k) fun K => and (Nat.blt K n) (and (perms P Q 21 8)
      (Bool.rec (motive := fun _ => Bool) (facesM w P 38 (hullB T K)) (faces w P 38 (hullB T K)) (Nat.beq (Nat.land m 1) 0)))
  | _, _ => false

end T21.Gen
