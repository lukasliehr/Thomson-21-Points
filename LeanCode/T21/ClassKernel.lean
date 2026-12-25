module

/-! # Checker for the stars of a class certificate

The degrees 4, 5, 6, 7 are the digits 0, 1, 2, 3. A star of degree `h` is the number `P = ∑ c i * 4 ^ i` of its word.
`M` is the table of the corner values of one label: the entry with the number `c (i-1) + 4 c i + 16 c (i+1) + 64 c (i+2)`
has 96 bits, four values with 24 bits for the pairs `2 y i + y (i+1)` (is the edge to the neighbour long?).
`dp` proves that all choices of long edges give at least `th`. The meaning is proved in `T21/ClassStar.lean`. -/

@[expose] public noncomputable section
namespace T21.Cls
set_option linter.unusedVariables false

/-- gives a literal to its argument -/
def force (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun n _ => f n) (Nat.add e 1)
def mn (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b)
def ent (r k : Nat) : Nat := Nat.land (Nat.shiftRight r k) 16777215
def chunk (M Q : Nat) : Nat := Nat.land (Nat.shiftRight M (Nat.mul 96 (Nat.land Q 255))) 79228162514264337593543950335

/-- `a0 b0 a1 b1`: least sums with first bit 0 or 1 (digit) and present bit 0 (a) or 1 (b). -/
def dp (th M : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ a0 _ _ b1 => Bool.rec false (Nat.ble th b1) (Nat.ble th a0))
    (fun _ ih Q a0 b0 a1 b1 => force (chunk M Q) fun r =>
      force (ent r 0) fun r0 => force (ent r 24) fun r1 => force (ent r 48) fun r2 => force (ent r 72) fun r3 =>
      force (mn (Nat.add a0 r0) (Nat.add b0 r2)) fun a0' => force (mn (Nat.add a0 r1) (Nat.add b0 r3)) fun b0' =>
      force (mn (Nat.add a1 r0) (Nat.add b1 r2)) fun a1' => force (mn (Nat.add a1 r1) (Nat.add b1 r3)) fun b1' =>
      ih (Nat.shiftRight Q 2) a0' b0' a1' b1')

/-- the word with its last letter in front and its first two letters at the end -/
def cyc (h P : Nat) : Nat :=
  Nat.add (Nat.add (Nat.shiftRight P (Nat.mul 2 (Nat.sub h 1))) (Nat.mul 4 P)) (Nat.shiftLeft (Nat.land P 15) (Nat.mul 2 (Nat.add h 1)))

/-- the words that continue with the letter `d`, if one more such letter is allowed -/
def letter (ih : Nat → Nat → Nat → Bool) (K P s C d : Nat) : Bool := Bool.rec true
  (force (Nat.add P (Nat.shiftLeft d s)) fun P' => force (Nat.add C (Nat.shiftLeft 1 (Nat.mul 8 d))) fun C' => ih P' (Nat.add s 2) C')
  (Nat.blt (Nat.land (Nat.shiftRight C (Nat.mul 8 d)) 255) (Nat.land (Nat.shiftRight K (Nat.mul 8 d)) 255))

/-- All words with `n` further letters: `f P C` holds, `C` has the numbers of the letters as bytes, `K` the largest allowed ones. -/
def words (f : Nat → Nat → Bool) (K : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun P _ C => f P C) (fun _ ih P s C =>
    Bool.rec false (Bool.rec false (Bool.rec false (letter ih K P s C 3) (letter ih K P s C 2)) (letter ih K P s C 1))
      (letter ih K P s C 0))

end T21.Cls
