import T21.OneKer4

/-! # Kernel test for the pieces near the optimum: one frame, many pieces, many conditions for a piece

A frame `FR` belongs to a hull: parameters, the smallest weight, series of all pairs, the seven factor matrices, the constant.
A piece `NP` has its own vectors, weights, bounds of the faces and intervals of the edges. A condition `Cnd` of a piece changes the series of some pairs
(`Pa`: the coefficients of `P_0, P_1, P_2` of the pair `j < i`, unit `2^-26`, a positive and a negative part each). The series of the other pairs, their
tests, the side functions of their edges and the matrices are checked once for the frame, the faces once for the piece.
Result (`T21/OneNP.lean`): a minimizer with this hull and with its edges in the intervals satisfies `∑ (c0 + c1 t + c2 P_2 t) 2^28 < g - g'` for every
condition, the sum over the changed pairs, `t` the product of the pair. -/
namespace T21.One.K
open T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

structure Pa where
  (i j a0 b0 a1 b1 a2 b2 : Nat)
def p00 : Pa := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
structure Cnd where
  (ps : List Pa)
  (g g' : Nat)
structure FR where
  (p : Pr)
  (m e : Nat)
  (h trs : List Nat)
  (Rs : List (List Nat))
  (nl : Nat)
structure NP where
  (cs : List Cnd)
  (d st : Nat)
  (x ks : List Nat)

/-- the change of the pair `j < i` -/
def fnd (i j : Nat) : List Pa → Pa
  | [] => p00
  | P :: L => bif Nat.beq P.i i && Nat.beq P.j j then P else fnd i j L
/-- positive and negative parts of the coefficients of the pair `j` of row `r` with the change `P` -/
def na (r j : Nat) (P : Pa) : List Nat :=
  [(fld r (8 *' j +' 0) +' P.a0) -' (2147483648 +' P.b0), (fld r (8 *' j +' 1) +' P.a1) -' (2147483648 +' P.b1), (fld r (8 *' j +' 2) +' P.a2) -' (2147483648 +' P.b2),
    fld r (8 *' j +' 3) -' 2147483648, fld r (8 *' j +' 4) -' 2147483648, fld r (8 *' j +' 5) -' 2147483648, fld r (8 *' j +' 6) -' 2147483648, fld r (8 *' j +' 7) -' 2147483648]
def nb (r j : Nat) (P : Pa) : List Nat :=
  [(2147483648 +' P.b0) -' (fld r (8 *' j +' 0) +' P.a0), (2147483648 +' P.b1) -' (fld r (8 *' j +' 1) +' P.a1), (2147483648 +' P.b2) -' (fld r (8 *' j +' 2) +' P.a2),
    2147483648 -' fld r (8 *' j +' 3), 2147483648 -' fld r (8 *' j +' 4), 2147483648 -' fld r (8 *' j +' 5), 2147483648 -' fld r (8 *' j +' 6), 2147483648 -' fld r (8 *' j +' 7)]

/-- The table of an edge: the side functions of both axes in one vector with 61 lanes. -/
noncomputable def tbK (VS VL : SV) (a b : List Nat) (f : Nat → Bool) : Bool :=
  sideK axS1 VS a b fun bs => sideK axL1 VL a b fun bl => force (bl +' Nat.pow 2 1344 *' bs) f
/-- The tables of the frame. -/
noncomputable def tbs (VS VL : SV) (h : List Nat) : List Ed → (List Nat → Bool) → Bool
  | [], f => f []
  | e :: E, f => force (List.getD h e.z 0) fun r => tbK VS VL (la r e.y) (lb r e.y) fun B => tbs VS VL h E fun L => f (B :: L)
/-- The tables of the edge `y z` for the conditions; `B` is the table of the frame. -/
noncomputable def tbc (VS VL : SV) (r z y B : Nat) : List Cnd → (List Nat → Bool) → Bool
  | [], f => f []
  | c :: C, f => (fun P => Bool.rec (tbK VS VL (na r y P) (nb r y P) fun B' => tbc VS VL r z y B C fun L => f (B' :: L))
      (tbc VS VL r z y B C fun L => f (B :: L)) (Nat.beq P.i 0)) (fnd z y c.ps)

/-- the smaller number in every lane -/
noncomputable def mnl (h B : Nat) : List Nat → (Nat → Bool) → Bool
  | [], f => f B
  | C :: T, f => force ((B +' C) -' mxp h B C) fun D => mnl h D T f
/-- twice the table at the nodes of the interval, a large number at the others -/
def twB (q r B : Nat) : Nat := Nat.land (2 *' B) (18446744073709551615 *' q) +' 558446353793941504 *' r
/-- The vectors at one edge with the tables `T`: state `s`, data `u`. -/
noncomputable def ndK (mX bX o s u : Nat) (T : List Nat) (f : Nat → Nat → Bool) : Bool :=
  force (onS s) fun q => force (o -' q) fun r => force (9223372036854775808 *' o) fun h => mnl h (List.headD T 0) (List.tail T) fun B =>
    force (u *' 1073741824 +' (135107988821114880 *' o +' 144115188075855872 *' r)) fun x => force (twB q r B -' x) fun x' =>
      (xOK mX bX x && xOK mX bX x') && (List.all T (fun C => twoOK h (twB q r C) x x') && f x x')
/-- Data of edge `i`: fields of 24 bits in lanes of 64 bits, eight edges in three numbers. -/
def ndt (o : Nat) (x : List Nat) (i : Nat) : Nat := (fun k r => bif Nat.blt r 6 then
    Nat.land (List.getD x (k +' Nat.div r 2) 0 >>' (24 *' Nat.mod r 2)) (16777215 *' o)
  else Nat.land (List.getD x (k +' (r -' 6)) 0 >>' 48) (65535 *' o) +'
    65536 *' Nat.land (List.getD x (k +' 2) 0 >>' (48 +' 8 *' (r -' 6))) (255 *' o)) (3 *' Nat.div i 8) (Nat.mod i 8)
noncomputable def nds (mX bX o w61 : Nat) (VS VL : SV) (h : List Nat) (cs : List Cnd) (st : Nat) (x : List Nat) : List Ed → List Nat → Nat → (Nat → Bool) → Bool
  | [], _, _, f => f 0
  | e :: E, Bs, i, f => force (List.getD h e.z 0) fun r => tbc VS VL r e.z e.y (List.headD Bs 0) cs fun T => ndK mX bX o (sta st i) (ndt o x i) T fun x1 x2 =>
      nds mX bX o w61 VS VL h cs st x E (List.tail Bs) (Nat.succ i) fun t => force (x1 +' w61 *' (x2 +' w61 *' t)) f

/-- The pairs opposite to an edge of the frame, with both kinds of charges; not with those of a long (short) edge if the bit `k` (`57 + k`) of `nl` is set (`npK` checks that
the edge `k` is then not long (not short) in a piece). -/
noncomputable def fop (p : Pr) (h : List Nat) (nl : Nat) : List Ed → Nat → Bool
  | [], _ => true
  | e :: E, k => force (List.getD h (Nat.max e.x e.x') 0) (fun r =>
      (Nat.testBit nl (57 +' k) || oppOK ot (prS p) (la r (Nat.min e.x e.x')) (lb r (Nat.min e.x e.x'))) && (Nat.testBit nl k || oppOK ot (prL p) (la r (Nat.min e.x e.x')) (lb r (Nat.min e.x e.x')))) && fop p h nl E (Nat.succ k)
/-- The tests of a changed pair for the edges that it is opposite to, with the mask of `fop`. -/
noncomputable def npo (p : Pr) (nl i j : Nat) (A B : List Nat) : List Ed → Nat → Bool
  | [], _ => true
  | e :: E, k => (!(Nat.beq (Nat.max e.x e.x') i && Nat.beq (Nat.min e.x e.x') j) || ((Nat.testBit nl (57 +' k) || oppOK ot (prS p) A B) && (Nat.testBit nl k || oppOK ot (prL p) A B))) &&
      npo p nl i j A B E (Nat.succ k)
/-- The changed pairs that are not edges. -/
noncomputable def npr (R : RW) (p : Pr) (h : List Nat) (nl : Nat) (ps : List Pa) : Bool :=
  List.all ps fun P => (Nat.blt P.i 21 && Nat.blt P.j P.i) && force (List.getD h P.i 0) fun r =>
    (ad R P.i P.j || farOK ot (na r P.j P) (nb r P.j P)) && npo p nl P.i P.j (na r P.j P) (nb r P.j P) R.es 0
/-- no pair is changed twice -/
def ndp : List Pa → Bool
  | [] => true
  | P :: L => List.all L (fun Q => !(Nat.beq Q.i P.i && Nat.beq Q.j P.j)) && ndp L

/-- The value: `K` is the sum of the numbers of the faces, unit `10^-10 2^-54`. -/
def nval (m e d g g' K : Nat) : Bool :=
  Nat.ble (10000000000 *' (80128 *' 18014398509481984 +' (16 *' K +' 2 *' g')) +' (62831853072 *' 17179869184 *' (21 *' m +' sumN (fun i => fld d i) 21) +'
    3352832448000 *' 18014398509481984)) (10000000000 *' ((e +' 16 *' (38 *' 9223372036854775808)) +' 2 *' g))

/-- The faces of a piece. -/
noncomputable def nfc (R : RW) (p : Pr) (m : Nat) (mX bX w61 : Nat) (P : NP) (X : Nat) : Bool :=
  fcs (uS P.st) w61 X P.d R.fs P.ks P.ks (fun l => allS p m rawS cfS c40 mX bX top40 l) &&
  fcs (uL P.st) w61 X P.d R.fs P.ks P.ks fun l0 => fcs (uL P.st) w61 X P.d (List.map rt1 R.fs) P.ks P.ks fun l1 =>
    fcs (uL P.st) w61 X P.d (List.map rt2 R.fs) P.ks P.ks fun l2 => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 (l0 ++ (l1 ++ l2))
/-- One piece. -/
noncomputable def npK (mX bX : Nat) (R : RW) (F : FR) (VS VL : SV) (o w61 : Nat) (Bs : List Nat) (P : NP) : Bool :=
  (allN (fun i => stK (sta P.st i) && ((!Nat.testBit F.nl i || noL (sta P.st i)) && (!Nat.testBit F.nl (57 +' i) || noS (sta P.st i)))) 57 && force (sumN (fun i => List.getD P.ks i 0) 38) fun K => List.all P.cs fun c =>
      nval F.m F.e P.d c.g c.g' K && (ndp c.ps && npr R F.p F.h F.nl c.ps)) &&
    nds mX bX o w61 VS VL F.h P.cs P.st P.x R.es Bs 0 fun X => nfc R F.p F.m mX bX w61 P X
/-- The frame. -/
noncomputable def frK (R : RW) (F : FR) : Bool :=
  (Nat.ble F.m F.p.lam && (fvOK (fvS F.p) r00 rowS && fvOK (fvL F.p) rl00 rowL)) &&
  ((conOK 0 F.h [] F.trs F.e && (Nat.beq (List.length F.Rs) 7 && degs 0 F.h [] 1 F.Rs F.trs)) && (prs R F.h && fop F.p F.h F.nl R.es 0))
/-- The pieces of a list. -/
noncomputable def npsK (mX bX : Nat) (R : RW) (F : FR) (L : List NP) : Bool :=
  svK (fvS F.p) rowS fun VS => svK (fvL F.p) rowL fun VL => force (on1 61) fun o => force (Nat.pow 2 3904) fun w61 =>
    tbs VS VL F.h R.es fun Bs => List.all L fun P => npK mX bX R F VS VL o w61 Bs P
end T21.One.K
