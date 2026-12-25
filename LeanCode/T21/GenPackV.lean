module
public import T21.GenNineK

/-! # The test with nine labels with short data

The test `H F D` for a finished state `w` needs the hull `F` as a number and data `D`: the positions of its faces in a table. Both are computed here from the
state and the labels of the vertices, so that only the labels are stored. `Z` has 24 bits for every vertex `x = 1..28`, from bit `24 x` on:
the label `r` and 16 times the colour of `r`; the lowest 24 bits are a running number. The state `w` is used in the form `V = 2^24 w + j` with this
number `j`: the kernel stores its results under the lowest bits of the numbers, and many states of a unit have the same lowest bits.
`IX` has the position of a type: row `qa`, 14 bits at the place `qb + 64 qc`.
Nothing has to be proved about these functions: the hull and the data are checked by `nineJ` as before (`T21/GenPackU.lean`). -/

@[expose] public noncomputable section
namespace T21.Gen
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft

/-- the vertex at the byte `p` of the row `R`; 16 times its colour -/
def col (Z x : Nat) : Nat := Nat.land (Z >>' (3 *' x)) 48
/-- one face `a b c` with the row `R` of `b` and the label `rb` of `b` -/
def pk3 (IX : Tr) (V Z R rb a b c F D : Nat) (k : Nat → Nat → Bool) : Bool :=
  force (Nat.land (Z >>' (3 *' a)) 15 +' col Z (Nat.land (R >>' c) 255)) fun qa =>
  force (rb +' col Z (Nat.land (V >>' (32 *' c +' a +' 24)) 255)) fun qb =>
  force (Nat.land (Z >>' (3 *' c)) 15 +' col Z (Nat.land (V >>' (32 *' a +' b +' 24)) 255)) fun qc =>
  force (F <<' 24 +' (a +' b <<' 8 +' c <<' 16)) fun F =>
  force (D <<' 24 +' (qa >>' 4 +' Nat.land (qb >>' 2) 12 +' Nat.land qc 48 +'
    (Nat.land (IX.get qa >>' (14 *' (qb +' 64 *' qc))) 16383) <<' 10)) fun D => k F D
/-- the faces `a b c` with `a < b` and `a < c`, `a = 8 n, ..., 8` -/
def pk2 (IX : Tr) (V Z R rb b : Nat) (k : Nat → Nat → Bool) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) k (fun n ih F D => force (8 *' n +' 8) fun a => force (Nat.land (R >>' a) 255) fun c =>
    Bool.rec (motive := fun _ => Bool) (ih F D) (pk3 IX V Z R rb a b c F D ih) (Nat.blt a c)) n
/-- all faces, for `b = 8 m, ..., 8` -/
def pk1 (IX : Tr) (V Z : Nat) (k : Nat → Nat → Bool) (m : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) k (fun m ih F D => force (8 *' m +' 8) fun b => force (Nat.land (V >>' (32 *' b +' 24)) low) fun R =>
    force (Nat.land (Z >>' (3 *' b)) 15) fun rb => pk2 IX V Z R rb b ih m F D) m
/-- the labels in the places where the test wants them: 4 bits at `24 v + 6`, `v = 0..27` -/
def labD (Z : Nat) : Nat := Nat.land (Z >>' 24) 46826231045800751126045981245315375438175769402152595021044310890876233697733616286850041687980811935485883931904932793804701291067229831220428815 <<' 6
/-- `nine1` and `nines` of T21/GenNineK.lean for `V` -/
def nineV1 (V f p : Nat) (k : Nat → Bool) : Bool :=
  and (Nat.beq (Nat.land f 460551) 0) (and (Nat.ble 524288 f) (force (Nat.land f 255) fun a => force (Nat.land (f >>' 8) 255) fun b =>
    force (f >>' 16) fun c => and (Nat.blt a b) (and (Nat.blt a c) (force (32 *' b +' a) fun q =>
      and (Nat.blt p q) (and (Nat.beq (Nat.land (V >>' (q +' 24)) 255) c) (k q))))))
def ninesV (V : Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ p => Nat.blt p 5632) (fun _ ih F p =>
    force (Nat.land F 16777215) fun f => nineV1 V f p fun q => force (F >>' 24) fun F' => ih F' q) n
/-- the data are the labels only -/
def nineL (IX : Tr) (H : Nat → Nat → Bool) : List Nat → Nat → Bool
  | [Z], w => force (w <<' 24 +' Nat.land Z 16777215) fun V =>
      pk1 IX V Z (fun F D => force (D +' labD Z) fun D => and (ninesV V 38 F 255) (H F D)) 21 0 0
  | _, _ => false

end T21.Gen
