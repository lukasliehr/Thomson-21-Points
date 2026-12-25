module

/-! # Checker for the node tables of the face functions (kernel arithmetic)

Nodes are `x / 2^14`, angles have the unit `2^-30`. A record `Nd` holds a node, its two neighbours on the axis
(itself at an end), the larger of the two adjacent widths, and the credit for the concavity of the angle sum. The
tables are packed in lanes of 64 bits. The meaning of all tests is proved in `T21/FaceNode.lean`. -/

@[expose] public section
namespace T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

structure Nd where
  (x l h w e : Nat)

/-- lane `i` of a packed table -/
def lane (T i : Nat) : Nat := Nat.mod (T >>' (64 *' i)) 18446744073709551616
def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a

/-! `U = 16384`, `U^2 = 268435456`, `K = 2^120` -/
def K : Nat := 1329227995784915872903807060280344576
def cosE (z : Nat) : Nat :=
  (((((462 *' z +' 53721360 *' K) *' z) +' 2346549004800 *' (K *' K)) *' z +' 27877002177024000 *' (K *' (K *' K))) *' z +'
    46833363657400320000 *' ((K *' K) *' (K *' K))) *' z +' 1124000727777607680000 *' ((K *' K) *' ((K *' K) *' K))
def cosO (z : Nat) : Nat :=
  (((((1 *' z +' 175560 *' K) *' z) +' 12893126400 *' (K *' K)) *' z +' 309744468633600 *' (K *' (K *' K))) *' z +'
    1561112121913344000 *' ((K *' K) *' (K *' K))) *' z +' 562000363888803840000 *' ((K *' K) *' ((K *' K) *' K))
/-- `(22! 2^660)^2` -/
def SQ : Nat := 28915283940797337843875229658056888290800543770768531074021746259566301193392828414908988390998128710812000416583620622209937713866338539255937875667850818529242648428315467885722063868283721753155556615685447722107440983814548246399953650241334621756683177658302082560792192308547958256471025620820600445889397023287397394386902766486938964327091493959534921166051033753170884715131979423695459171123772265274618686164361734940262400000000
/-- the numbers `E, O` with `cos (T / 2^30) ≥ (E - O) / (22! 2^660)` decide whether `T / 2^30` is at most the angle -/
def angCmp (a b P E O : Nat) : Bool :=
  cond (Nat.ble O E)
    (Nat.ble a b || Nat.ble (((a -' b) *' (a -' b)) *' SQ) (((E -' O) *' (E -' O)) *' P))
    (Nat.ble a b && Nat.ble (((O -' E) *' (O -' E)) *' P) (((b -' a) *' (b -' a)) *' SQ))
/-- `T / 2^30` is at most the angle opposite `z` between `x` and `y` -/
def angOK (z x y T : Nat) : Bool :=
  Nat.ble T 3373259426 &&
    angCmp (z *' 16384) (x *' y) ((268435456 -' x *' x) *' (268435456 -' y *' y))
      (cosE ((T *' T) *' (T *' T)) *' 1152921504606846976) (cosO ((T *' T) *' (T *' T)) *' (T *' T))

/-- `x0 y0 ≤ x y ≤ x1 y1`: bound for `|z U - x y|` -/
def dev (z0 z1 x0 x1 y0 y1 : Nat) : Nat := mx (z1 *' 16384 -' x0 *' y0) (x1 *' y1 -' z0 *' 16384)
/-- lower bound of `Δ U^4` around a node, `a` is the reference side -/
def dlow (a b c : Nd) : Nat :=
  (268435456 -' b.h *' b.h) *' (268435456 -' c.h *' c.h) -' (fun m => m *' m) (dev a.l a.h b.l b.h c.l c.h)
/-- corrections: own direction, adjacent side -/
def own (z x y : Nd) (d3 : Nat) : Nat :=
  Nat.div (((x.h *' y.h -' z.l *' 16384) *' (z.w *' z.w)) *' 36028797018963968) d3 +' 1
def off (z x y : Nd) (d d3 : Nat) : Nat :=
  (fun s => Nat.div (((dev y.l y.h x.l x.h z.l z.h *' dev x.l x.h y.l y.h z.l z.h) *' (x.w *' x.w)) *' 36028797018963968) (s *' d3) +'
    Nat.div (((((2 *' x.h) *' (y.h *' 16384 -' x.l *' z.l)) -' z.l *' s) *' (x.w *' x.w)) *' 2199023255552) ((s *' s) *' d) +' 2)
    (268435456 -' x.h *' x.h)
def top (z x y : Nd) (d d3 V : Nat) : Nat := V +' (own z x y d3 +' (off z x y d d3 +' off z y x d d3))

/-- One node: the three angle values plus corrections are at most the angles, and `A` is at most their sum plus credits. -/
def nodeOK (a b c : Nd) (d V1 V2 V3 A : Nat) : Bool :=
  Nat.ble 1 d && (Nat.ble (d *' d) (dlow a b c) &&
    (fun d3 => (fun T1 T2 T3 => angOK a.x b.x c.x T1 && (angOK b.x a.x c.x T2 && (angOK c.x a.x b.x T3 &&
      Nat.ble A ((T1 +' (T2 +' T3)) +' (a.e +' (b.e +' c.e))))))
      (top a b c d d3 V1) (top b a c d d3 V2) (top c a b d d3 V3)) (d *' (d *' d)))

def allL {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, a :: l => f i a && allL f (Nat.succ i) l

/-- Two sides, given by lower bounds of their products, whose squares have a sum of at most `T / 2^13`. With the bound `T` of a long side no
face of the hull has such sides, see `T21/FaceLive.lean`. -/
def dead (x y T : Nat) : Bool := Nat.ble ((16384 -' x) +' (16384 -' y)) T
/-- One slab of the tables, `n` nodes on the third axis; the nodes `dead` for the bound `q` have no entry. -/
def slabOK (q n : Nat) (a : Nd) (L2 L3 : List Nd) (D T1 T2 T3 A : Nat) : Bool :=
  allL (fun j b => allL (fun k c => (fun i => nodeOK a b c (lane D i) (lane T1 i) (lane T2 i) (lane T3 i) (lane A i) || dead b.l c.l q) (n *' j +' k)) 0 L3) 0 L2

/-- The node without the cells before it, and without the cells behind it. -/
def cutL (a : Nd) : Nd := ⟨a.x, a.x, a.h, a.h -' a.x, a.e⟩
def cutH (a : Nd) : Nd := ⟨a.x, a.l, a.x, a.x -' a.l, a.e⟩
/-- One slab with one long side. The angles at a node pay only for the cells that faces of the hull can reach: `q1`, `q` are the bounds
of the cells before and behind the node of the long side. -/
def slabCut (q1 q n : Nat) (a : Nd) (L2 L3 : List Nd) (D T1 T2 T3 A : Nat) : Bool :=
  allL (fun j b => allL (fun k c => (fun i => nodeOK (cond (dead b.l c.l q1) (cutL a) a) (cond (dead b.x c.l q) (cutH b) b)
    (cond (dead b.l c.x q) (cutH c) c) (lane D i) (lane T1 i) (lane T2 i) (lane T3 i) (lane A i) || dead b.l c.l q) (n *' j +' k)) 0 L3) 0 L2

/-! ### Records of an axis and cells -/
def axisOK : List Nd → Bool
  | [] => true
  | a :: l => (Nat.ble 1 a.l && (Nat.ble a.l a.x && (Nat.ble a.x a.h && Nat.ble a.h 16383))) && (match l with
    | [] => true
    | b :: _ => Nat.beq a.h b.x && (Nat.beq b.l a.x && (Nat.ble (Nat.succ a.x) b.x && (Nat.ble (b.x -' a.x) a.w && Nat.ble (b.x -' a.x) b.w)))) && axisOK l

structure Iv where
  (a b e : Nat)
def ivs : List Nd → List Iv
  | [] => []
  | a :: l => match l with
    | [] => []
    | b :: _ => ⟨a.x, b.x, mx a.e b.e⟩ :: ivs l

def hiOK (z x y : Iv) (e : Nat) : Bool :=
  Nat.ble ((268435456 -' x.a *' x.a) *' (268435456 -' y.a *' y.a))
    ((fun g => g *' g) (mx (z.a *' 16384 -' x.b *' y.b) (x.a *' y.a -' z.b *' 16384)) +' e *' e)
def loOK (z x y : Iv) (d : Nat) : Bool :=
  Nat.ble (d *' d +' (fun m => m *' m) (dev z.a z.b x.a x.b y.a y.b)) ((268435456 -' x.b *' x.b) *' (268435456 -' y.b *' y.b))
/-- the credit of `z` is at most `w²/8` times the concavity of the angle sum in `z` -/
def credOK (z x y : Iv) (e d : Nat) : Bool :=
  Nat.ble 1 e && ((hiOK z x y e || hiOK x z y e) &&
  (fun W q s => (Nat.ble (x.b *' y.b) (z.a *' 16384) && (Nat.ble (x.b +' y.b) (16384 +' z.a) &&
      Nat.ble ((z.e *' (e *' (e *' e))) *' q)
        ((s *' (e *' e) +' (16384 *' (((16384 +' z.a) -' (x.b +' y.b)) *' (z.a *' 16384 -' x.b *' y.b))) *' (16384 +' z.a)) *' W))) ||
    ((Nat.ble (z.b *' 16384) (x.a *' y.a) && (Nat.ble (16384 +' z.b) (x.a +' y.a) &&
      Nat.ble ((z.e *' (e *' (e *' e))) *' q)
        ((s *' (e *' e) +' (16384 *' (((x.a +' y.a) -' (16384 +' z.b)) *' (x.a *' y.a -' z.b *' 16384))) *' (16384 +' z.a)) *' W))) ||
    (Nat.ble 1 d && ((loOK z x y d || loOK x z y d) && Nat.ble ((z.e *' (e *' (d *' (d *' d)))) *' q +'
      ((16384 *' (mx ((16384 +' z.b) -' (x.a +' y.a)) ((x.b +' y.b) -' (16384 +' z.a)) *' dev z.a z.b x.a x.b y.a y.b)) *' ((16384 +' z.b) *' e)) *' W)
        ((s *' (d *' (d *' d))) *' W)))))
    ((16384 *' ((z.b -' z.a) *' (z.b -' z.a))) *' 134217728) ((16384 +' z.b) *' (16384 +' z.b)) (x.a +' y.a))
/-- all cells of one interval of the first axis, except those with `dd`; a lane holds `e + 2^32 d` -/
def creditOK (dd : Nat → Iv → Iv → Bool) (n : Nat) (z : Iv) (L2 L3 : List Iv) (T : Nat) : Bool :=
  allL (fun j x => allL (fun k y => (fun t => credOK z x y (Nat.mod t 4294967296) (t >>' 32) || dd j x y) (lane T (n *' j +' k))) 0 L3) 0 L2
end T21.Face.K
