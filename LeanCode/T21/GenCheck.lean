module
public import T21.GenKernel

/-! # Checks of the data of a class: the slack tables, the first states, the ends of the units, and the words of a stage

The meaning is proved in `T21/GenTab.lean`, `T21/GenStar.lean`, `T21/GenHook.lean` and `T21/GenClass.lean`. -/

@[expose] public noncomputable section
namespace T21.Gen
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255

/-- gives a literal to its argument -/
def force (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun n _ => f n) (Nat.add e 1)

/-! ## Slack tables: an entry with unknown letters is at most every entry that it stands for

A row of the table has 3125 entries of 16 bits. `cat` joins the rows of one degree and status. Numbers with 16 bits are
compared in 32-bit lanes, first the even places, then the odd ones: `E` has 65535 and `H` has 65536 in every lane. -/

def cat (g : Nat → Nat) (k : Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih => ih +' (Nat.land (g (k +' 16 *' j)) (1 <<' 50000 -' 1)) <<' (50000 *' j)) n
def half (E H X Y : Nat) : Bool := Nat.beq (Nat.land ((Nat.land Y E +' H) -' Nat.land X E) H) H
def le16 (E H X Y : Nat) : Bool := and (half E H X Y) (half E H (X >>' 16) (Y >>' 16))
/-- the bits of `s` at the places `0 .. 4`, spread with distance `w` -/
def spread (s w : Nat) : Nat :=
  Nat.land s 1 +' Nat.land (s >>' 1) 1 <<' w +' Nat.land (s >>' 2) 1 <<' (2 *' w) +' Nat.land (s >>' 3) 1 <<' (3 *' w) +'
    Nat.land (s >>' 4) 1 <<' (4 *' w)
/-- 65535 at the words with `n` letters whose digit at the place `j` is in the set `S j`; the last letter has place 0 -/
def msk (S : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 65535 (fun j ih => ih *' spread (S j) (16 *' Nat.pow 5 j)) n
/-- only the digit 0 at the place `j` -/
def zer (j n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 31 1 (Nat.beq n j)

/-- `A` with the digit 0 at the place `j` against the digit `d` -/
def cmpd (E H A M j d : Nat) : Bool := le16 E H (Nat.land A M) (Nat.land (A >>' (16 *' (d *' Nat.pow 5 j))) M)
def cmps (E H A M j st : Nat) : Bool :=
  and (cmpd E H A M j 2) (and (cmpd E H A M j 3) (and (or (Nat.beq (Nat.land st 1) 0) (cmpd E H A M j 1))
    (or (Nat.ble st 1) (cmpd E H A M j 4))))
def places (E H A h st : Nat) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j ih => and (force (msk (zer j) h) fun M => cmps E H A M j st) ih) n
/-- all statuses of the degree `h`; `n` rows -/
def tabSt (t : Tr) (h n st : Nat) (E H K A3 : Nat) : Bool :=
  force (cat t.get (Nat.mod h 4 +' 4 *' st) n) fun A => and (le16 E H (Nat.land A K) (Nat.land A3 K)) (places E H A h st h)
def tabH1 (t : Tr) (h n m : Nat) (O : Nat) : Bool :=
  force (O *' 65535) fun E => force (O *' 65536) fun H => force (msk (fun _ => 30) h) fun K =>
  force (cat t.get (Nat.mod h 4 +' 12) n) fun A3 =>
    and (tabSt t h n 0 E H K A3) (and (tabSt t h n 1 E H K A3) (and (tabSt t h n 2 E H K A3) (tabSt t h n 3 E H K A3)))
/-- `m`: number of 32-bit lanes -/
def tabH (t : Tr) (h n m : Nat) : Bool := force (Nat.div (1 <<' (32 *' m) -' 1) 4294967295) fun O => tabH1 t h n m O
def tabChk (t : Tr) : Bool := and (tabH t 4 1 313) (and (tabH t 5 1 1563) (and (tabH t 6 5 7813) (tabH t 7 25 39063)))

/-! ## The ends of a unit

A unit ends at first states of other units, or at finished states. A finished state `w` is closed by any test `J d w`, where `d` are
data. One such test is `hullJ`: the state is a hull of the list under a labelling, or its mirror image (`m = 1`). The hull with the
number `k` is the number with the 114 bytes `8 a, 8 b, 8 c` for its 38 faces `a b c`; all hulls of a class are one number `HH`.
`P` has the byte `8 p` at `x` if the label `x` of the hull is the label `p` of the state, `Q` is the inverse. -/

inductive End where
  | st (w b : Nat) (hs : List Nat)
  | fin (d : List Nat)

def eqs : List Nat → List Nat → Bool
  | [], [] => true
  | x :: l, y :: m => and (Nat.beq x y) (eqs l m)
  | _, _ => false
def isNil : List Nat → Bool
  | [] => true
  | _ => false

def face1 (w A B C : Nat) : Bool := Nat.beq by(w, 32 *' B +' A) C
/-- the next `n` faces of `F` are faces of the state -/
def faces (w P : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih F => and (face1 w by(P, Nat.land F 255) by(P, by(F, 8)) by(P, by(F, 16))) (ih (F >>' 24))) n
def lab1 (a : Nat) : Bool := and (Nat.beq (Nat.land a 7) 0) (and (Nat.ble 8 a) (Nat.ble a 168))
/-- the same with the mirror images of the faces of `F` -/
def facesM (w P : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih F => and (face1 w by(P, by(F, 8)) by(P, Nat.land F 255) by(P, by(F, 16))) (ih (F >>' 24))) n
def perm1 (Q x a : Nat) : Bool := and (lab1 a) (Nat.beq by(Q, a) x)
def perms (P Q : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih x => and (perm1 Q x by(P, x)) (ih (x +' 8))) n
def hullAt (HH k : Nat) : Nat := Nat.land (HH >>' (912 *' k)) (1 <<' 912 -' 1)
def hullJ (HH n : Nat) : List Nat → Nat → Bool
  | [m, P, Q, k], w => and (Nat.blt k n) (and (perms P Q 21 8)
      (Bool.rec (motive := fun _ => Bool) (facesM w P 38 (hullAt HH k)) (faces w P 38 (hullAt HH k)) (Nat.beq m 0)))
  | _, _ => false
def isEnd (J : List Nat → Nat → Bool) (w b : Nat) (hs : List Nat) : End → Bool
  | .st w' b' hs' => and (Nat.beq w w') (and (Nat.beq b b') (eqs hs hs'))
  | .fin d => and (isNil hs) (J d w)
def hook (J : List Nat → Nat → Bool) (E : List End) (i w b : Nat) (hs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ _ => isEnd J w b hs e) (List.drop i E)
/-- entry of a table for the degree `h`, `l = 192 + 8 h`, if all letters are known -/
def ent3 (T : Tr) (l i : Nat) : Nat :=
  Nat.land (T.get (Nat.land (l >>' 3) 3 +' 12 +' 16 *' Nat.div i 25000) >>' (2 *' Nat.mod i 25000)) 65535
/-- the sum of the entries of `n` stars from the address `v` on. `L`: the codes of the degrees, `U`: a neighbour of every vertex, 5 bits each -/
def sumv (T : Tr) (w L : Nat) (n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ a => a) (fun _ ih v U a => ih (v +' 8) (U >>' 5)
    (a +' wrd L (Nat.land (w >>' (32 *' v)) low) (ent3 T by(L, v)) ((by(L, v) >>' 3) -' 25) (8 *' Nat.land U 31) 0)) n
/-- Test: the slacks of the table with the number `k` have a sum above its budget. The degrees are the bytes `704 + x` of `w`. -/
def sumT (C : Cls) (w U : Nat) : Bool := force (Nat.land (w >>' 5632) low) fun L => Nat.blt C.B (sumv C.t w L 21 8 U 0)
def sumJ (D : List Cls) : List Nat → Nat → Bool
  | [k, U], w => List.rec (motive := fun _ => Bool) false (fun C _ _ => sumT C w U) (List.drop k D)
  | _, _ => false
/-- one of two tests; the first number of the data says which -/
def orJ (J1 J2 : List Nat → Nat → Bool) : List Nat → Nat → Bool
  | c :: d, w => Bool.rec (motive := fun _ => Bool) (J2 d w) (J1 d w) (Nat.beq c 0)
  | _, _ => false

/-- the darts of a hull: the numbers `32 a + b` of all darts `a b` are different, and all labels are in `1 .. 21` -/
def dart1 (a b : Nat) (k : Nat → Bool) (M : Nat) : Bool :=
  and (Nat.beq (Nat.land (M >>' (4 *' a +' (b >>' 3))) 1) 0) (k (M +' 1 <<' (4 *' a +' (b >>' 3))))
def darts (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun _ ih F M =>
    and (lab1 (Nat.land F 255)) (and (lab1 by(F, 8)) (and (lab1 by(F, 16))
      (dart1 (Nat.land F 255) by(F, 8) (dart1 by(F, 8) by(F, 16) (dart1 by(F, 16) (Nat.land F 255) (ih (F >>' 24)))) M)))) n
def goodHulls (HH : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih k => and (darts 38 (hullAt HH k) 0) (ih (k +' 1))) n

/-! ## Words -/

/-- all words with `n` letters `4 .. 7` -/
def words : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun l => [4 :: l, 5 :: l, 6 :: l, 7 :: l]
def turned (r : List Nat) (k : Nat) : List Nat := r.drop k ++ r.take k
/-- the words of the same star, read from another neighbour or in the other direction -/
def imgs (r : List Nat) : List (List Nat) :=
  (List.range r.length).flatMap fun k => [turned r k, turned r.reverse k]
/-- The star needs more vertices of one degree than there are. `N`: numbers of the vertices of degree 4, 5, 6, 7 -/
def excess (N : List Nat) (l : List Nat) : Bool :=
  [4, 5, 6, 7].any fun k => Nat.blt (N.getD (k - 4) 0) ((if l.length = k then 1 else 0) + l.count k)

def entry (t : Tr) (h i : Nat) : Nat := t.get (h % 4 + 12 + 16 * (i / 3125)) / 256 ^ (2 * (i % 3125)) % 65536
def wnm (l : List Nat) : Nat := l.foldl (fun a p => p - 3 + 5 * a) 0
/-- the entries of `t` are at most those of `t0`, except at the words of `K` and at impossible words -/
def lowered (t t0 : Tr) (N : List Nat) (K : List (List Nat)) (h : Nat) : Bool :=
  (words h).all fun l => Nat.ble (entry t h (wnm l)) (entry t0 h (wnm l)) || K.contains l || excess N l
def rows (t t0 : Tr) (h n : Nat) : Bool := (List.range n).all fun j => Nat.beq (t.get (h % 4 + 12 + 16 * j)) (t0.get (h % 4 + 12 + 16 * j))
def lower (t t0 : Tr) (N : List Nat) (K : List (List Nat)) (rh : Nat) : Bool :=
  [(4, 1), (5, 1), (6, 5), (7, 25)].all fun p => if p.1 = rh then lowered t t0 N K rh else rows t t0 p.1 p.2
/-- every possible word with `h` letters and slack at most `B` is a word of the list `R` -/
def complete (t0 : Tr) (B : Nat) (N : List Nat) (R : List (List Nat)) (h : Nat) : Bool :=
  (words h).all fun l => Nat.blt B (entry t0 h (wnm l)) || excess N l || R.any fun r => (imgs r).contains l

end T21.Gen
