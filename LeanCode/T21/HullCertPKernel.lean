module

public import T21.HullCertKernel

/-! # Kernel functions for certificates whose prices do not cancel, and for trees over the set of long edges

A certificate for the hull `F` with arbitrary prices gives one inequality for all sets of long edges. `d e` is the sum of the two prices of the edge `e`,
`C = 2^20 - 1`: `t + sum_(e long) (C - d e)⁺ + sum_(e short) (d e - C)⁺ <= 2^30` for every minimizer with this hull.

**Certificates of a fixed hull.** A function set has its own weight for every vertex (`dd`: 32 bits at `32 v`, `v = 1 .. 21`), its own vector for every side
(`X`: 61 lanes with 32 bits for the first side of every edge; the second side has `2 b` minus this vector) and the bounds of the 38 faces (`V`: 224 bits per face, seven bounds with 32 bits as in `HullCertKernel`).
A certificate `D` has 3528 bits: the 114 prices (20 bits), the values of the 38 faces (32 bits) from the bit 2280 on, and `t` (32 bits) from the bit 3496 on.
* `E`: 16 bits per edge, the two sides `x + 256 x'` of the edge `e < 57`; `W`: a byte per side `x < 114`, the place of `x` in `E`.
* `GG`: 456 bits per automorphism, a byte per edge: its image. `FE`: 24 bits per face, its three edges. -/

@[expose] public noncomputable section
namespace T21.HC1
set_option linter.unusedVariables false
open T21.Cls (force)
open T21.Face.K (Fa)

local macro "and2 " a:term:max b:term:max : term => `(Bool.rec (motive := fun _ => Bool) false $b $a)
local macro "fld " V:term:max s:term:max m:term:max : term => `(Nat.land (Nat.shiftRight $V $s) $m)

/-! ### Loops -/
/-- `f k`, ..., `f (k + m - 1)` -/
def allN (f : Nat → Bool) (m : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih k => and2 (f k) (force (Nat.add k 1) ih)) m
/-- `f i a, f (i + 1) b, ...` for the list `a, b, ...` -/
def allL (f : Nat → Nat → Bool) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ ih i => and2 (f i a) (force (Nat.add i 1) ih)) l
/-- hull `k` of the list `HH` with the data `i` of the list `DD` -/
def hullAt1 (P n dd th HH DD i k : Nat) : Bool := force (block 912 HH k) fun F => force (block 7472 DD i) fun D => hull P n dd th F D

/-! ### Certificates -/
/-- price of the side `x`: the lanes begin at the bit `s` and have `w` bits -/
def pr1 (D s w x : Nat) : Nat := fld D (Nat.add s (Nat.mul w x)) 1048575
/-- sum of the prices of the two sides `r = x + 256 x'` -/
def dd2 (D s w r : Nat) : Nat := Nat.add (pr1 D s w (Nat.land r 255)) (pr1 D s w (Nat.shiftRight r 8))
/-- `k` gets `acc` plus the sum of `(d e - C)⁺` over the edges `e < n` -/
def over (D s w E : Nat) (k : Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) k (fun e ih acc => force (fld E (Nat.mul 16 e) 65535) fun r =>
    force (Nat.add acc (Nat.sub (dd2 D s w r) 1048575)) ih) n
/-- the bounds `v` of a face for the seven choices of long sides with the prices `q` (20 bits each) are at least `y` -/
def rface (v q y : Nat) : Bool := atLeast (Nat.add v (Nat.add 3064988158728503055077010987947742390264746818618261500
  (Nat.add (Nat.mul (Nat.land q 1048575) 25108406941546723055343157692830665664483208754168156127232) (Nat.add (Nat.mul (fld q 20 1048575) 1361129468000666503984342756396086853632)
    (Nat.mul (Nat.shiftRight q 40) 25108406947392729606027898833329158849128052286206941069312))))) y 13479973336713870765757598744263302691024331148677648317163446992896
/-- all faces; `k` gets the sum of the values -/
def rfaces (V D : Nat) (k : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) k (fun i ih S => force (fld V (Nat.mul 224 i) 26959946667150639794667015087019630673637144422540572481103610249215) fun v =>
    force (fld D (Nat.mul 60 i) 1152921504606846975) fun q => force (fld D (Nat.add 2280 (Nat.mul 32 i)) 2147483647) fun y => and2 (rface v q y) (force (Nat.add S y) ih))
/-- `th` contains the energy bound and all angles -/
def rcut (V th E D : Nat) : Bool := rfaces V D (fun S => over D 0 20 E (fun o =>
  Nat.ble (Nat.add th (Nat.mul 4000000 (Nat.add o (Nat.shiftRight D 3496)))) (Nat.add (Nat.mul 1000000 S) 4294967296000000)) 57 0) 38 0

/-! ### Function sets -/
structure RS where
  (F d X V W b : Nat)
/-- 61 lanes of 64 bits with 32 ones each -/
def m61 : Nat := Nat.mul 4294967295 (Nat.div (Nat.sub (Nat.pow 2 3904) 1) 18446744073709551615)
/-- vector of the edge `e`, `k = 2 e` or `2 e + 1`: the lanes of two neighbouring edges are stored in turn, with 32 bits each -/
def ry1 (R : RS) (k : Nat) : Nat :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight R.X (Nat.add (Nat.mul 3904 (Nat.shiftRight k 2)) (Nat.mul 32 (Nat.land (Nat.shiftRight k 1) 1)))) m61) 26
/-- weight of the vertex at the corner `x`, vector of the side `x`, bound `l` of the face `i` -/
def rw1 (R : RS) (x : Nat) : Nat := fld R.d (Nat.mul 4 (fld R.F (Nat.mul 8 x) 255)) 4294967295
def rx1 (R : RS) (x : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (ry1 R (fld R.W (Nat.mul 8 x) 255))
  (fun _ _ => Nat.sub (Nat.mul 2 R.b) (ry1 R (fld R.W (Nat.mul 8 x) 255))) (Nat.land (fld R.W (Nat.mul 8 x) 255) 1)
def rv1 (R : RS) (i l : Nat) : Nat := fld R.V (Nat.add (Nat.mul 224 i) (Nat.mul 32 l)) 67108863
def rall (R : RS) (i : Nat) (g : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  force (rw1 R (Nat.mul 3 i)) fun d0 => force (rw1 R (Nat.add (Nat.mul 3 i) 1)) fun d1 => force (rw1 R (Nat.add (Nat.mul 3 i) 2)) fun d2 =>
  force (rx1 R (Nat.mul 3 i)) fun x0 => force (rx1 R (Nat.add (Nat.mul 3 i) 1)) fun x1 => force (rx1 R (Nat.add (Nat.mul 3 i) 2)) fun x2 => g d0 d1 d2 x0 x1 x2
/-- `k` gets the list of the faces `i, ..., i + n - 1` with short sides -/
def rmkS (R : RS) (n : Nat) : Nat → (List Fa → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → (List Fa → Bool) → Bool) (fun _ k => k []) (fun _ ih i k => rall R i fun d0 d1 d2 x0 x1 x2 =>
    force (kv (rv1 R i 0)) fun s => force (Nat.add i 1) fun i' => ih i' fun l => k (⟨d0, d1, d2, x0, x1, x2, s, 0⟩ :: l)) n
/-- the same with one or two long sides -/
def rmkL (R : RS) (n : Nat) : Nat → (List Fa → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → (List Fa → Bool) → Bool) (fun _ k => k []) (fun _ ih i k => rall R i fun d0 d1 d2 x0 x1 x2 =>
    force (kv (rv1 R i 1)) fun s0 => force (kv (rv1 R i 2)) fun t0 => force (kv (rv1 R i 3)) fun s1 =>
    force (kv (rv1 R i 4)) fun t1 => force (kv (rv1 R i 5)) fun s2 => force (kv (rv1 R i 6)) fun t2 =>
    force (Nat.add i 1) fun i' => ih i' fun l =>
      k (⟨d0, d1, d2, x0, x1, x2, s0, t0⟩ :: ⟨d1, d2, d0, x1, x2, x0, s1, t1⟩ :: ⟨d2, d0, d1, x2, x0, x1, s2, t2⟩ :: l)) n
/-- the bounds have 26 bits -/
def rsmall (V : Nat) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun j ih => and2 (Nat.ble (fld V (Nat.mul 32 j) 4294967295) 67108863) ih) n

/-! ### The edges of a hull -/
/-- the bytes `b + 256 c` of the side `x` of the hull `F`: the two corners after the corner `x` -/
def lab1b (F x : Nat) : Nat := Nat.add (fld F (Nat.mul 8 (Nat.add (Nat.mul 3 (Nat.div x 3)) (Nat.mod (Nat.add x 1) 3))) 255)
  (Nat.mul 256 (fld F (Nat.mul 8 (Nat.add (Nat.mul 3 (Nat.div x 3)) (Nat.mod (Nat.add x 2) 3))) 255))
/-- the two sides of the edges below `n` have the same two labels -/
def sidesE (F E : Nat) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun e ih => and2 (force (fld E (Nat.mul 16 e) 65535) fun r =>
  force (lab1b F (Nat.land r 255)) fun a => force (lab1b F (Nat.shiftRight r 8)) fun b =>
    and2 (Nat.beq (Nat.land a 255) (Nat.shiftRight b 8)) (Nat.beq (Nat.shiftRight a 8) (Nat.land b 255))) ih) n
/-- the sides below `n` occur in `E` -/
def sidesW (E W : Nat) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun x ih => and2 (force (fld W (Nat.mul 8 x) 255) fun i =>
  and2 (Nat.blt i 114) (Nat.beq (fld E (Nat.mul 8 i) 255) x)) ih) n

/-! ### Trees -/
/-- `n e L S`: the edge `e` is long (`L`) or short (`S`). `o e gs L S`: `e` is long, or `e` and its images under the automorphisms `gs` are short.
`c i`: closed by the certificate `i`. `a g h S`: the tree `S` for the images of the path under the automorphism `h`, `g` is its inverse. `t i`: the face `i` has three long edges. `k j`: the entry `j` of the list. -/
inductive Tree where
  | n (e : Nat) (L S : Tree)
  | o (e : Nat) (gs : List Nat) (L S : Tree)
  | c (i : Nat)
  | t (i : Nat)
  | k (j : Nat)
  | a (g h : Nat) (S : Tree)

/-- data for a tree: certificates (`w` bits each, prices from the bit `s` on in lanes of `z` bits, `t` from the bit `u` on), automorphisms, faces and the list
of the entries `(long, short)` -/
structure TD where
  (DD nD w s z u E GG nG FE : Nat)
  (K : List (Nat × Nat))

def bitN (m e : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m e) 1) 1
/-- image of the edge `e` -/
def img (g e : Nat) : Nat := fld g (Nat.mul 8 e) 255
/-- `e` is added to the list and to the mask if it is new -/
def addE (l : List Nat) (m e : Nat) (k : List Nat → Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (force (Nat.add m (Nat.shiftLeft 1 e)) fun m' => k (e :: l) m') (k l m) (bitN m e)
/-- `k` gets `acc` plus the sum of `f` over the edges of `l` -/
def sumE (E : Nat) (f : Nat → Nat) (l : List Nat) (k : Nat → Bool) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) k (fun e _ ih acc => force (fld E (Nat.mul 16 e) 65535) fun r => force (Nat.add acc (f r)) ih) l
def leafC (T : TD) (la lb : List Nat) (i : Nat) : Bool := and2 (Nat.blt i T.nD) (force (block T.w T.DD i) fun D =>
  sumE T.E (fun r => Nat.sub 1048575 (dd2 D T.s T.z r)) la (sumE T.E (fun r => Nat.sub (dd2 D T.s T.z r) 1048575) lb fun s => Nat.blt 1073741824 s) (Nat.shiftRight D T.u))
def leafT (T : TD) (ma i : Nat) : Bool := and2 (Nat.blt i 38) (force (fld T.FE (Nat.mul 24 i) 16777215) fun f =>
  and2 (bitN ma (Nat.land f 255)) (and2 (bitN ma (fld f 8 255)) (bitN ma (Nat.shiftRight f 16))))
def leafK (T : TD) (ma mb j : Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun p _ _ => and2 (Nat.beq (Nat.land p.1 ma) p.1) (Nat.beq (Nat.land p.2 mb) p.2)) (List.drop j T.K)
/-- all images of the edges of `l` are in `m` -/
def stay (g m : Nat) (l : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun e _ ih => and2 (bitN m (img g e)) ih) l
/-- mask with 456 ones -/
def on600 : Nat := Nat.sub (Nat.shiftLeft 1 456) 1
/-- the automorphisms `gs` keep `la` and `lb0`; `k` gets the list `l` with the images of `e` -/
def orb (T : TD) (la lb0 : List Nat) (ma mb0 e : Nat) (k : List Nat → Nat → Bool) (gs : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) k (fun i _ ih l m => and2 (Nat.blt i T.nG) (force (fld T.GG (Nat.mul 456 i) on600) fun g =>
      and2 (stay g ma la) (and2 (stay g mb0 lb0) (force (img g e) fun e' => addE l m e' ih)))) gs
/-- `k` gets the images `h e` of the edges of a list as list and as mask; `g` is the inverse of `h` -/
def mapE (g h : Nat) (k : List Nat → Nat → Bool) (l : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) k (fun e _ ih l' m => force (img h e) fun e' => and2 (Nat.beq (img g e') e) (addE l' m e' ih)) l
/-- `la`, `ma`: long edges as list and as mask; `lb`, `mb`: short edges -/
def tree (T : TD) (tr : Tree) : List Nat → Nat → List Nat → Nat → Bool :=
  Tree.rec (motive := fun _ => List Nat → Nat → List Nat → Nat → Bool)
    (fun e _ _ iL iS la ma lb mb => and2 (Nat.blt e 57) (and2 (addE la ma e fun l m => iL l m lb mb) (addE lb mb e fun l m => iS la ma l m)))
    (fun e gs _ _ iL iS la ma lb mb => and2 (Nat.blt e 57) (and2 (addE la ma e fun l m => iL l m lb mb)
      (addE lb mb e fun l m => orb T la lb ma mb e (fun l m => iS la ma l m) gs l m)))
    (fun i la _ lb _ => leafC T la lb i)
    (fun i _ ma _ _ => leafT T ma i)
    (fun j _ ma _ mb => leafK T ma mb j)
    (fun g h _ iS la _ lb _ => and2 (Nat.blt g T.nG) (and2 (Nat.blt h T.nG) (force (fld T.GG (Nat.mul 456 g) on600) fun g => force (fld T.GG (Nat.mul 456 h) on600) fun h =>
      mapE g h (fun la' ma' => mapE g h (fun lb' mb' => iS la' ma' lb' mb') lb [] 0) la [] 0))) tr
end T21.HC1
