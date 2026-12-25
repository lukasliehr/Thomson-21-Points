module

public import T21.FaceKernel2

/-! # Checkers for the functions of one variable and for whole faces

Units: `H` `2^-26`, values of the polynomials `2^-24`, `k, a, b, μ` and the weights of the angles `2^-20`, angles `2^-30`,
all sums `2^-50`. The number `2^57` is added to the side functions and `2^55` to the transfers.
The meaning is proved in `T21/FaceRow.lean` and `T21/FaceSum.lean`. -/

@[expose] public section
namespace T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-! ### Functions of one variable -/
/-- Data of a node of the short axis and of the interval after it. `I`, `C`: inverse chord and its correction,
`P`, `Q`: basis functions and their corrections. -/
structure Row where
  (x g I C e : Nat)
  (P Q : List Nat)
/-- The same for the long axis, `s`, `l` and `B0, B1, B2` are the fixed functions in the charge and in `μ`. -/
structure RowL where
  (x I C e s l B0 B1 B2 : Nat)
  (P Q : List Nat)
/-- Numbers of a certificate; `lam` is a bound for the weights of the angles. -/
structure Pr where
  (k a0 b0 a1 b1 m0 m1 m2 lam : Nat)

def dot : List Nat → List Nat → Nat
  | h :: H, p :: P => h *' p +' dot H P
  | _, _ => 0
def sum : List Nat → Nat
  | [] => 0
  | h :: H => h +' sum H

/-- `1/r` at a node and its correction on the interval `x, y`. -/
def invOK (x I : Nat) : Bool := Nat.ble ((I *' I) *' (2 *' (16384 -' x))) 20769187434139310514121985316880384
def invC (x y C : Nat) : Bool :=
  Nat.ble 1 C && Nat.ble ((fun v => v *' v *' 16384) (3 *' ((y -' x) *' (y -' x)) *' 140737488355328))
    (C *' C *' (fun r => (r *' r) *' (r *' r) *' r) (2 *' (16384 -' y)))

/-- lower bound `b - 2^57` for the side function at a node, `M` pays the corrections -/
def nodS (k hs : Nat) (H : List Nat) (r : Row) (b M : Nat) : Bool :=
  Nat.ble (b +' (dot H r.P +' (k *' (2 *' r.g *' (23148 +' r.x)) +' M))) (144115188075855872 +' (r.I +' hs *' 16777216))
def intS (p : Pr) (hs : Nat) (H : List Nat) (r r' : Row) (b b' : Nat) : Bool :=
  (fun M => nodS p.k hs H r b M && nodS p.k hs H r' b' M)
    (mx (p.lam *' r.e) ((r.C +' (dot H r.Q +' p.k *' (Nat.div ((r.g -' r'.g) *' (r'.x -' r.x)) 2 +' 1))) -' hs *' 16777216))
/-- all intervals of the short axis -/
def chkS (p : Pr) (hs : Nat) (H : List Nat) : List Row → List Nat → Bool
  | r :: R, b :: B => (match R, B with
    | r' :: _, b' :: _ => intS p hs H r r' b b'
    | [], [] => true
    | _, _ => false) && chkS p hs H R B
  | [], [] => true
  | _, _ => false

def Pr.aa (p : Pr) (s : Nat) : Nat := s *' p.a0 +' (1024 -' s) *' p.a1
def Pr.bb (p : Pr) (s : Nat) : Nat := s *' p.b0 +' (1024 -' s) *' p.b1
def Pr.kk (p : Pr) (s l : Nat) : Nat := p.bb s *' l
def Pr.cc (p : Pr) (s l : Nat) : Nat := p.bb s *' (l *' l)
def Pr.mm (p : Pr) (B0 B1 B2 : Nat) : Nat := B0 *' p.m0 +' (B1 *' p.m1 +' B2 *' p.m2)

def nodL (p : Pr) (hs : Nat) (H : List Nat) (r : RowL) (b M : Nat) : Bool :=
  Nat.ble (b +' (dot H r.P +' (p.bb r.s *' 4194304 +' ((Nat.div (p.cc r.s r.l *' (16384 +' r.x)) 128 +' 1) +'
      (p.kk r.s r.l *' 51328 +' (p.mm r.B0 r.B1 r.B2 *' 4194304 +' M))))))
    (144115188075855872 +' (r.I +' (hs *' 16777216 +' (p.aa r.s *' 1048576 +' p.kk r.s r.l *' 65536))))
def intL (p : Pr) (hs : Nat) (H : List Nat) (r r' : RowL) (b b' : Nat) : Bool :=
  (fun M => nodL p hs H r b M && nodL p hs H r' b' M)
    (mx (p.lam *' r.e) ((r.C +' (dot H r.Q +' ((Nat.div ((p.cc r.s r.l -' p.cc r'.s r'.l) *' (r'.x -' r.x)) 512 +' 1) +'
      (Nat.div (((p.mm r.B0 r.B1 r.B2 -' p.mm r'.B0 r'.B1 r'.B2) *' (r'.x -' r.x)) *' 262144) 3251 +' 1)))) -' hs *' 16777216))
def chkL (p : Pr) (hs : Nat) (H : List Nat) : List RowL → List Nat → Bool
  | r :: R, b :: B => (match R, B with
    | r' :: _, b' :: _ => intL p hs H r r' b b'
    | [], [] => true
    | _, _ => false) && chkL p hs H R B
  | [], [] => true
  | _, _ => false

end T21.Face.K
