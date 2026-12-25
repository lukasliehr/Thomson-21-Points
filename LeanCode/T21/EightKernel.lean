module

public import T21.ClassFace

/-! # The star check for the degrees 8, 9, 10, ... of a class certificate

The letters of the neighbours are 0, 1, 2 for the degrees 4, 5, 6 and 3 for all degrees from 7 on. A potential `P` on the states
`(three consecutive letters, is the edge to the middle one long?)` proves that every corner value is at least `k` up to a difference
of potentials, so a star with `h` corners has at least `h k`, for every `h`. -/

@[expose] public noncomputable section
namespace T21.C8
set_option linter.unusedVariables false
open T21.Cls

def ph (P s y : Nat) : Nat := Nat.land (Nat.shiftRight P (Nat.mul 32 (Nat.add s (Nat.mul 64 y)))) 4294967295
def an (a b : Bool) : Bool := Bool.rec false b a

/-- all windows below `n` of the label `a` are used and satisfy the four inequalities -/
def pot (M A P k a : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => force (Nat.add n (Nat.mul 256 a)) fun i => force (ch M i) fun r =>
    force (Nat.land n 63) fun s => force (Nat.shiftRight n 2) fun t =>
    force (Nat.add k (ph P s 0)) fun p0 => force (Nat.add k (ph P s 1)) fun p1 => force (ph P t 0) fun q0 => force (ph P t 1) fun q1 =>
    an (bit A i) (an (Nat.ble p0 (Nat.add (ent r 0) q0)) (an (Nat.ble p0 (Nat.add (ent r 24) q1))
      (an (Nat.ble p1 (Nat.add (ent r 48) q0)) (an (Nat.ble p1 (Nat.add (ent r 72) q1)) ih)))))

end T21.C8
