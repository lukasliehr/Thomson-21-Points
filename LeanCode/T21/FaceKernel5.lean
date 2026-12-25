module

public import T21.FaceKernel4

/-! # Test of the tables with the products, once for all certificates. The meaning is proved in `T21/FaceProd.lean`. -/

@[expose] public section
namespace T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

def rx (x : Nat) : Nat := x -' 3552
/-- three short sides, node `i`, all lanes `40 j + k` -/
def cSn (r a b : Row) (v : Nat) : Bool :=
  Nat.ble v (4 *' (r.g *' (rx a.x +' rx b.x) +' (rx r.x *' (a.g +' b.g) +' (a.g *' rx b.x +' rx a.x *' b.g))))
def cS1 (r : Row) (R : List Row) (x : Nat) : Bool := allL (fun j a => allL (fun k b => cSn r a b (lane x (40 *' j +' k))) 0 R) 0 R
/-- one long side, `q`: quotient -/
def cMn (r : RowL) (a b : Row) (x y0 y1 z0 z1 z2 q : Nat) : Bool :=
  Nat.ble x (4 *' (rx r.x *' (a.g +' b.g) +' (a.g *' rx b.x +' rx a.x *' b.g))) &&
  (Nat.ble y0 (2 *' ((r.s *' r.l) *' (rx a.x +' rx b.x))) && (Nat.ble y1 (2 *' (((1024 -' r.s) *' r.l) *' (rx a.x +' rx b.x))) &&
  (Nat.ble z0 (r.B0 *' q) && (Nat.ble z1 (r.B1 *' q) && Nat.ble z2 (r.B2 *' q)))))
def cM1 (r : RowL) (R : List Row) (x y0 y1 z0 z1 z2 q : Nat) : Bool :=
  allL (fun j a => allL (fun k b => (fun t => cMn r a b (lane x t) (lane y0 t) (lane y1 t) (lane z0 t) (lane z1 t) (lane z2 t) (lane q (40 *' j +' k)))
    (40 *' (21 +' j) +' k)) 0 R) 0 R
/-- two long sides, `q'`: quotient with the second side as the long one -/
def cDn (r a : RowL) (b : Row) (x y0 y1 z0 z1 z2 q q' : Nat) : Bool :=
  Nat.ble x (4 *' (b.g *' (rx r.x +' rx a.x))) &&
  (Nat.ble y0 (2 *' ((r.s *' r.l) *' (rx a.x +' rx b.x) +' (a.s *' a.l) *' (rx r.x +' rx b.x))) &&
  (Nat.ble y1 (2 *' (((1024 -' r.s) *' r.l) *' (rx a.x +' rx b.x) +' ((1024 -' a.s) *' a.l) *' (rx r.x +' rx b.x))) &&
  (Nat.ble z0 (r.B0 *' q +' a.B0 *' q') && (Nat.ble z1 (r.B1 *' q +' a.B1 *' q') && Nat.ble z2 (r.B2 *' q +' a.B2 *' q')))))
structure RQ where
  (r : RowL)
  (q : Nat)
def cD1 (i : Nat) (r : RowL) (RL : List RQ) (R : List Row) (x y0 y1 z0 z1 z2 q : Nat) : Bool :=
  allL (fun j a => allL (fun k b => (fun t => cDn r a.r b (lane x t) (lane y0 t) (lane y1 t) (lane z0 t) (lane z1 t) (lane z2 t) (lane q t)
    (lane a.q (40 *' i +' k))) (40 *' j +' k)) 0 R) 0 RL
end T21.Face.K
