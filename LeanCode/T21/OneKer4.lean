import T21.OneKer3
import T21.OneAxT
import T21.OneOutT
import T21.FaceRaw


/-! # The kernel test for a piece

`RW` holds what depends on the hull only: edges `y < z` with the two opposite vertices, faces with the places of the vectors of their sides
(twice the number of the edge, plus one for the second opposite vertex).
`PC` holds the numbers of one certificate. A face has the sides `s0, s1, s2` (cyclic order). `kS`: bounds for three short sides; `M_r`: only the side `s_r` is long;
`D_r`: `s_r` and `s_(r+1)` are long. `kM` is `M_0`, the other lists are in `kX` (`kX = []`: only first sides can be long). The state `lo + 64 hi` of an edge is an interval of the 61 lanes of a vector: lanes 0 to 20 are the nodes for chords above `con%`, lanes 21 to 60
those for chords up to `con%`, both with increasing inner product. At the nodes outside the interval the vectors are large and give no condition. The vector of the first face at an edge is in the data, the second one is what is left.
The meaning is proved in `T21/OnePiece.lean`. -/

namespace T21.One.K
open T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

def r00 : Row := ⟨0, 0, 0, 0, 0, [], []⟩
def rl00 : RowL := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩
structure Ed where
  (y z x x' : Nat)
structure Fr where
  (x y z ex ey ez : Nat)
structure RW where
  (adj : Nat)
  (es : List Ed)
  (fs : List Fr)
def ad (R : RW) (i j : Nat) : Bool := Nat.testBit R.adj (32 *' i +' j)
structure PC where
  (p : Pr)
  (m n e d st : Nat)
  (h trs : List Nat)
  (Rs : List (List Nat))
  (x : List Nat)
  (kS kM : List Nat)
  (kX : List (List Nat) := [])
/-- number `j` of the five further lists of bounds: `D_0, M_1, D_1, M_2, D_2`; without data they are the weakest bounds -/
def kx (P : PC) (j : Nat) : List Nat := List.getD P.kX j (List.replicate 38 9223372036854775808)
def e00 : Ed := ⟨0, 0, 0, 0⟩
def f00 : Fr := ⟨0, 0, 0, 0, 0, 0⟩

/-- the state of edge `i` -/
def sta (st i : Nat) : Nat := Nat.mod (st >>' (12 *' i)) 4096
def loS (s : Nat) : Nat := Nat.mod s 64
def hiS (s : Nat) : Nat := Nat.div s 64
def stK (s : Nat) : Bool := Nat.ble (hiS s) 60 && Nat.blt (loS s) (hiS s)
/-- ones in the first `n` lanes, and in the lanes of a state -/
def on1 (n : Nat) : Nat := Nat.div (Nat.pow 2 (64 *' n) -' 1) 18446744073709551615
def onS (s : Nat) : Nat := on1 (hiS s +' 1) -' on1 (loS s)
/-- no short chord, no long chord -/
def noS (s : Nat) : Bool := Nat.ble (hiS s) 21
def noL (s : Nat) : Bool := Nat.ble 20 (loS s)

noncomputable def svK {α : Type} (F : FV α) (R : List α) (f : SV → Bool) : Bool :=
  force (pkl F.u R) fun U => force (pkl F.w R) fun W => force (pkl2 F.c R) fun C => force (pkl2 F.e R) fun E => f ⟨U, W, C, E⟩

/-- `x + x' ≤ w` in all lanes -/
def twoOK (h w x x' : Nat) : Bool := Nat.beq (Nat.land h ((w +' h) -' (x +' x'))) h
/-- Data of edge `i`: fields of 32 bits, two edges in one number. -/
def xdt (o : Nat) (x : List Nat) (i : Nat) : Nat := Nat.land (List.getD x (Nat.div i 2) 0 >>' (32 *' Nat.mod i 2)) (4294967295 *' o)

/-- The vectors at one edge: the series `a, b`, state `s`, data `u`; `o` has ones in 61 lanes. -/
noncomputable def edK (mX bX o : Nat) (VS VL : SV) (a b : List Nat) (s u : Nat) (f : Nat → Nat → Bool) : Bool :=
  Bool.rec (sideK axS1 VS a b) (fun g => g 0) (noS s) fun bs => Bool.rec (fun g => sideK axL1 VL a b g) (fun g => g 0) (noL s) fun bl =>
    force (onS s) fun q => force (o -' q) fun r => force (9223372036854775808 *' o) fun h =>
    force (Nat.land (2 *' (bl +' Nat.pow 2 1344 *' bs)) (18446744073709551615 *' q) +' 558446353793941504 *' r) fun w =>
    force (u *' 4194304 +' (135107988821114880 *' o +' 144115188075855872 *' r)) fun x => force (w -' x) fun x' =>
      (xOK mX bX x && xOK mX bX x') && (twoOK h w x x' && f x x')

noncomputable def edsK (mX bX o w61 : Nat) (VS VL : SV) (h : List Nat) (st : Nat) (xd : List Nat) : List Ed → Nat → (Nat → Bool) → Bool
  | [], _, f => f 0
  | e :: E, i, f => force (List.getD h e.z 0) fun r => edK mX bX o VS VL (la r e.y) (lb r e.y) (sta st i) (xdt o xd i) fun x x' =>
      edsK mX bX o w61 VS VL h st xd E (Nat.succ i) fun t => force (x +' w61 *' (x' +' w61 *' t)) f
/-- vector number `i` -/
def blk (w61 X i : Nat) : Nat := Nat.mod (X >>' (3904 *' i)) w61

/-- The side at the place `c` can be short, can be long. -/
def cS (st c : Nat) : Bool := !noS (sta st (Nat.div c 2))
def cL (st c : Nat) : Bool := !noL (sta st (Nat.div c 2))
/-- The other cyclic orders of the sides of a face. -/
def rt1 (F : Fr) : Fr := ⟨F.y, F.z, F.x, F.ey, F.ez, F.ex⟩
def rt2 (F : Fr) : Fr := ⟨F.z, F.x, F.y, F.ez, F.ex, F.ey⟩
/-- What the box allows: three short sides; the first side long and the third one short; only the first side long; the first two sides long. -/
def uS (st : Nat) (F : Fr) : Bool := cS st F.ex && (cS st F.ey && cS st F.ez)
def uL (st : Nat) (F : Fr) : Bool := cL st F.ex && cS st F.ez
def uM (st : Nat) (F : Fr) : Bool := cL st F.ex && (cS st F.ey && cS st F.ez)
def uD (st : Nat) (F : Fr) : Bool := cL st F.ex && (cL st F.ey && cS st F.ez)
/-- The list of the faces with the property `use`; `k'` is the bound for a second side that is long too. -/
noncomputable def fcs (use : Fr → Bool) (w61 X d : Nat) : List Fr → List Nat → List Nat → (List Fa → Bool) → Bool
  | F :: Fs, k :: ks, k' :: ks', f => Bool.rec (fcs use w61 X d Fs ks ks' f)
      (force (blk w61 X F.ex) fun x1 => force (blk w61 X F.ey) fun x2 => force (blk w61 X F.ez) fun x3 =>
        force (fld d F.x) fun d1 => force (fld d F.y) fun d2 => force (fld d F.z) fun d3 =>
          fcs use w61 X d Fs ks ks' fun l => f (⟨d1, d2, d3, x1, x2, x3, k, k'⟩ :: l)) (use F)
  | [], [], [], f => f []
  | _, _, _, _ => false
/-- The number of the bound of a face: the largest one of the cases that the box allows. -/
def or0 (b : Bool) (k : Nat) : Nat := bif b then k else 0
def kmx (st : Nat) (F : Fr) (k m0 d0 m1 d1 m2 d2 : Nat) : Nat :=
  mx (or0 (uS st F) k) (mx (mx (or0 (uM st F) m0) (or0 (uD st F) d0)) (mx (mx (or0 (uM st (rt1 F)) m1) (or0 (uD st (rt1 F)) d1))
    (mx (or0 (uM st (rt2 F)) m2) (or0 (uD st (rt2 F)) d2))))
def kk (R : RW) (P : PC) (i : Nat) : Nat := kmx P.st (List.getD R.fs i f00) (List.getD P.kS i 0) (List.getD P.kM i 0) (List.getD (kx P 0) i 0)
  (List.getD (kx P 1) i 0) (List.getD (kx P 2) i 0) (List.getD (kx P 3) i 0) (List.getD (kx P 4) i 0)

/-- The parameters that a short edge uses at its opposite pair, and those that a long edge uses. -/
def prS (p : Pr) : Pr := ⟨p.k, 0, 0, 0, 0, p.m0, p.m1, p.m2, p.lam⟩
def prL (p : Pr) : Pr := ⟨0, p.a0, p.b0, p.a1, p.b1, p.m0, p.m1, p.m2, p.lam⟩
/-- The pairs opposite to an edge. -/
noncomputable def opps (p : Pr) (h : List Nat) (st : Nat) : List Ed → Nat → Bool
  | [], _ => true
  | e :: E, i => force (List.getD h (Nat.max e.x e.x') 0) (fun r =>
      Bool.rec (oppOK ot (prS p) (la r (Nat.min e.x e.x')) (lb r (Nat.min e.x e.x'))) true (noS (sta st i)) &&
      Bool.rec (oppOK ot (prL p) (la r (Nat.min e.x e.x')) (lb r (Nat.min e.x e.x'))) true (noL (sta st i))) && opps p h st E (Nat.succ i)
/-- The pairs that are not edges. -/
noncomputable def prs (R : RW) (h : List Nat) : Bool :=
  allN (fun i => force (List.getD h i 0) fun r => allN (fun j => Bool.rec (farOK ot (la r j) (lb r j)) true (ad R i j)) i) 21

/-- All edges of the box are short (at most `con%`). -/
def shortK (st : Nat) : Bool := allN (fun i => noL (sta st i)) 57
/-- The bound of the Gram distance to the reference that a piece with `n > 0` proves, in units of `1/100` (summed over `i < j`): it has to be
below the bounds of the comparison theorems of Ref, 2.4 for hulls with all edges at most `con%`, 1.5 for the others. -/
def gR (st : Nat) : Nat := bif shortK st then 239 else 149
/-- The value: energy bound minus `2 U` plus `2 · g/100 · mu` is not negative; `K` is the sum of the numbers of the faces, unit `10^-10 2^-54`. -/
def valOK (g m n e d K : Nat) : Bool :=
  Nat.ble (10000000000 *' (80128 *' 18014398509481984 +' 16 *' K) +' (62831853072 *' 17179869184 *' (21 *' m +' sumN (fun i => fld d i) 21) +'
    3352832448000 *' 18014398509481984)) (10000000000 *' (e +' 16 *' (38 *' 9223372036854775808)) +' 200000000 *' g *' (3 *' n *' 268435456))

noncomputable def pieceK (mX bX : Nat) (R : RW) (t : List Nat) (P : PC) : Bool :=
  ((Nat.ble P.m P.p.lam && allN (fun i => stK (sta P.st i)) 57) && (fvOK (fvS P.p) r00 rowS && fvOK (fvL P.p) rl00 rowL)) &&
  (valOK (gR P.st) P.m P.n P.e P.d (sumN (kk R P) 38) &&
  ((conOK P.n P.h t P.trs P.e && (Nat.beq (List.length P.Rs) 7 && degs P.n P.h t 1 P.Rs P.trs)) &&
  ((prs R P.h && opps P.p P.h P.st R.es 0) &&
  svK (fvS P.p) rowS fun VS => svK (fvL P.p) rowL fun VL => force (on1 61) fun o => force (Nat.pow 2 3904) fun w61 =>
    edsK mX bX o w61 VS VL P.h P.st P.x R.es 0 fun X =>
      fcs (uS P.st) w61 X P.d R.fs P.kS P.kS (fun l => allS P.p P.m rawS cfS c40 mX bX top40 l) &&
      fcs (uL P.st) w61 X P.d R.fs P.kM (kx P 0) fun l0 => fcs (uL P.st) w61 X P.d (List.map rt1 R.fs) (kx P 1) (kx P 2) fun l1 =>
        fcs (uL P.st) w61 X P.d (List.map rt2 R.fs) (kx P 3) (kx P 4) fun l2 =>
          allL' P.p P.m rawL cfL c40 c21 mX bX W0 rp61 top61 (l0 ++ (l1 ++ l2)))))

/-! ### The test of the data of a hull -/
/-- number of the edge `y z` -/
def idx (y z : Nat) : List Ed → Nat → Nat
  | [], _ => 1000
  | e :: E, i => bif Nat.beq e.y y && Nat.beq e.z z then i else idx y z E (i +' 1)
/-- The place `c = 2 i + b` belongs to the side `y z` seen from `x`. -/
def plc (E : List Ed) (x y z c : Nat) : Bool := (fun i => Nat.beq i (Nat.div c 2) &&
  Nat.beq x (bif Nat.beq (Nat.mod c 2) 0 then (List.getD E i e00).x else (List.getD E i e00).x')) (idx (Nat.min y z) (Nat.max y z) E 0)
def cod (F : Fr) : Nat := Nat.pow 2 F.x +' (Nat.pow 2 F.y +' Nat.pow 2 F.z)
def edR (R : RW) (z y i : Nat) : Bool := Nat.blt i 57 && (fun e => (Nat.beq e.y y && Nat.beq e.z z) &&
  allN (fun x => !(ad R x y && ad R x z) || (Nat.beq x e.x || Nat.beq x e.x')) 21) (List.getD R.es i e00)
def isF (R : RW) (c : Nat) : Bool := List.any R.fs fun F => Nat.beq (cod F) c
def esR (R : RW) (e : Ed) : Bool := (Nat.blt e.x 21 && Nat.blt e.x' 21) && (!Nat.beq e.x e.x' && (isF R (cod ⟨e.x, e.y, e.z, 0, 0, 0⟩) && isF R (cod ⟨e.x', e.y, e.z, 0, 0, 0⟩)))
def fsR (R : RW) (F : Fr) : Bool := (Nat.blt F.x 21 && (Nat.blt F.y 21 && Nat.blt F.z 21)) &&
  ((!Nat.beq F.x F.y && (!Nat.beq F.x F.z && !Nat.beq F.y F.z)) && ((ad R F.x F.y && (ad R F.x F.z && ad R F.y F.z)) &&
    (plc R.es F.x F.y F.z F.ex && (plc R.es F.y F.x F.z F.ey && plc R.es F.z F.x F.y F.ez))))
def rowK (R : RW) : Bool :=
  (Nat.beq (List.length R.es) 57 && Nat.beq (List.length R.fs) 38) &&
  (allN (fun z => allN (fun y => !ad R z y || edR R z y (idx y z R.es 0)) z) 21 &&
  (allN (fun i => esR R (List.getD R.es i e00)) 57 && (allN (fun i => fsR R (List.getD R.fs i f00)) 38 &&
  (allN (fun i => allN (fun j => !Nat.beq (cod (List.getD R.fs i f00)) (cod (List.getD R.fs j f00))) i) 38 &&
   allN (fun i => allN (fun j => Bool.xor (ad R i j) (!ad R j i)) 21) 21))))
end T21.One.K
