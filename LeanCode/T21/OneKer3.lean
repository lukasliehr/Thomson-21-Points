module

public import T21.OneKer2

/-! # Kernel tests for a piece: the side functions of an edge, all nodes at once

`sideB` is the largest table of the side function that the rules `intS`, `intL` of `T21/FaceKernel3.lean` allow.
The meaning is proved in `T21/OneSide.lean`. -/

@[expose] public section
namespace T21.One.K
open T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- packed values of `f` on a list, and on its consecutive pairs -/
def pkl {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | r :: R => f r +' 18446744073709551616 *' pkl f R
def pkl2 {α : Type} (f : α → α → Nat) : List α → Nat
  | r :: R => (match R with
    | r' :: _ => f r r' +' 18446744073709551616 *' pkl2 f R
    | [] => 0)
  | [] => 0

/-- larger number in every lane; `h` has the highest bits, all lanes below `2^63` -/
def mxp (h x y : Nat) : Nat := (fun d => (fun s => y +' Nat.land d (s -' (s >>' 63))) (Nat.land d h)) ((x +' h) -' y)

/-- An axis: highest bits, ones in all lanes and without the last one, columns of the basis functions and of their corrections. -/
structure AX where
  (h o o' : Nat)
  (pp pn qp qn : List Nat)
/-- The parts of the rules that depend on the parameters only. -/
structure SV where
  (U W C E : Nat)
def sideM (A : AX) (V : SV) (a b : List Nat) : Nat :=
  mxp A.h (V.E +' (16777216 *' (sum a +' sum b)) *' A.o') (V.C +' (dot a A.qp +' dot b A.qn)) -' (16777216 *' (sum a +' sum b)) *' A.o'
def sideR (A : AX) (V : SV) (a b : List Nat) (M : Nat) : Nat := (dot a A.pp +' dot b A.pn) +' (V.W +' mxp A.h M (18446744073709551616 *' M))
def sideL' (A : AX) (V : SV) (a b : List Nat) : Nat := V.U +' (16777216 *' (sum a +' sum b)) *' A.o
def sideB (A : AX) (V : SV) (a b : List Nat) : Nat := sideL' A V a b -' sideR A V a b (sideM A V a b)
/-- The table exists, and it passes the test `f`. -/
noncomputable def sideK (A : AX) (V : SV) (a b : List Nat) (f : Nat → Bool) : Bool :=
  Nat.ble (sum a +' sum b) 2147483648 && force (sideM A V a b) fun M => force (sideL' A V a b) fun L => force (sideR A V a b M) fun R =>
    Nat.beq (Nat.land A.h ((L +' A.h) -' R)) A.h && force (L -' R) f

/-- Values at the nodes and on the intervals that depend on the parameters. -/
structure FV (α : Type) where
  (u w : α → Nat)
  (c e : α → α → Nat)
def svOf {α : Type} (F : FV α) (R : List α) : SV := ⟨pkl F.u R, pkl F.w R, pkl2 F.c R, pkl2 F.e R⟩
def fvS (p : Pr) : FV Row :=
  ⟨fun r => 144115188075855872 +' r.I, fun r => p.k *' (2 *' r.g *' (23148 +' r.x)),
    fun r r' => r.C +' p.k *' (Nat.div ((r.g -' r'.g) *' (r'.x -' r.x)) 2 +' 1), fun r _ => p.lam *' r.e⟩
def fvL (p : Pr) : FV RowL :=
  ⟨fun r => 144115188075855872 +' (r.I +' (p.aa r.s *' 1048576 +' p.kk r.s r.l *' 65536)),
    fun r => p.bb r.s *' 4194304 +' ((Nat.div (p.cc r.s r.l *' (16384 +' r.x)) 128 +' 1) +' (p.kk r.s r.l *' 51328 +' p.mm r.B0 r.B1 r.B2 *' 4194304)),
    fun r r' => r.C +' ((Nat.div ((p.cc r.s r.l -' p.cc r'.s r'.l) *' (r'.x -' r.x)) 512 +' 1) +'
      (Nat.div (((p.mm r.B0 r.B1 r.B2 -' p.mm r'.B0 r'.B1 r'.B2) *' (r'.x -' r.x)) *' 262144) 3251 +' 1)), fun r _ => p.lam *' r.e⟩
/-- All values are below `2^60`. -/
def fvOK {α : Type} (F : FV α) (d : α) (R : List α) : Bool :=
  allN (fun i => (fun r r' => (Nat.blt (F.u r) 1152921504606846976 && Nat.blt (F.w r) 1152921504606846976) &&
    (Nat.blt (F.c r r') 1152921504606846976 && Nat.blt (F.e r r') 1152921504606846976)) (List.getD R i d) (List.getD R (i +' 1) d)) (List.length R)
/-- `x` has `n` lanes, all below `2^28`. -/
def sml (A : AX) (n x : Nat) : Bool := Nat.blt x (Nat.pow 2 (64 *' n)) && Nat.beq (Nat.land x (18446744073441116160 *' A.o)) 0
/-- The columns of an axis agree with the rows; the corrections belong to the intervals. -/
def axOK {α : Type} (A : AX) (n : Nat) (P Q : α → List Nat) (d : α) (R : List α) : Bool :=
  Nat.beq (List.length R) n && (Nat.beq A.h (9223372036854775808 *' A.o) && (Nat.beq (Nat.mul 18446744073709551615 A.o +' 1) (Nat.pow 2 (64 *' n)) &&
  (Nat.beq (Nat.mul 18446744073709551615 A.o' +' 1) (Nat.pow 2 (64 *' (n -' 1))) &&
  ((Nat.beq (List.length A.pp) 8 && Nat.beq (List.length A.pn) 8) && ((Nat.beq (List.length A.qp) 8 && Nat.beq (List.length A.qn) 8) &&
  (List.all (A.pp ++ (A.pn ++ (A.qp ++ A.qn))) (fun x => sml A n x) &&
  allN (fun i => (fun r => Nat.ble 43 (List.length (P r)) && (Nat.ble 43 (List.length (Q r)) && allN (fun l =>
    (Nat.beq (lane (List.getD A.pp l 0) i) (List.getD (P r) l 0) && Nat.beq (lane (List.getD A.pn l 0) i) (List.getD (P r) (35 +' l) 0)) &&
    (Nat.beq (lane (List.getD A.qp l 0) i) (bif Nat.ble (i +' 2) n then List.getD (Q r) l 0 else 0) &&
      Nat.beq (lane (List.getD A.qn l 0) i) (bif Nat.ble (i +' 2) n then List.getD (Q r) (35 +' l) 0 else 0))) 8)) (List.getD R i d)) n))))))
end T21.One.K
