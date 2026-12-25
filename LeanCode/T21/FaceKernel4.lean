module

public import T21.FaceKernel3

/-! # Checker for the faces of a certificate

A slab is one node `i` of the first axis. Kind S: three short sides, lane `40 j + k`. Kind L: the first side is long; the rows `j < 21` belong
to a long second side, the rows `21 + j` to a short one; the third side is short. All numbers have lanes of 64 bits.
A vector of a side has 61 lanes: the long nodes `0..20`, then the short nodes. The kernel evaluates lazily; `force` gives a literal to its
argument. The meaning is proved in `T21/FacePack.lean`. -/

@[expose] public section
namespace T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

noncomputable def force (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun n _ => f n) (Nat.add e 1)
/-- `∑_{j < n} w^j` and `c ∑_{j < n} w^j` -/
def geo (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.succ (w *' geo w n)

/-- Tables of the slabs: angle sum and three angles. -/
inductive Raw where
  | nil
  | cons (a t1 t2 t3 : Nat) (T : Raw)
/-- Tables of the products, the factors are `k, b0, b1, m0, m1, m2`. -/
inductive Cf where
  | nil
  | cons (x y0 y1 z0 z1 z2 : Nat) (T : Cf)
/-- `c` contains the products and the angle sum with the smallest weight. -/
inductive Slab where
  | nil
  | cons (t1 t2 t3 c : Nat) (T : Slab)

noncomputable def mk (p : Pr) (m : Nat) (R : Raw) : Cf → (Slab → Bool) → Bool :=
  Raw.rec (motive := fun _ => Cf → (Slab → Bool) → Bool) (fun _ f => f .nil) (fun a t1 t2 t3 _ ih C f =>
    Cf.rec (motive := fun _ => Bool) false (fun x y0 y1 z0 z1 z2 C _ =>
      force (m *' a +' (p.k *' x +' (p.b0 *' y0 +' (p.b1 *' y1 +' (p.m0 *' z0 +' (p.m1 *' z1 +' p.m2 *' z2)))))) fun c => ih C fun T => f (.cons t1 t2 t3 c T)) C) R

/-- all slabs of one face -/
noncomputable def go (rp top d1 d2 d3 E : Nat) (T : Slab) : Nat → Bool :=
  Slab.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun t1 t2 t3 c _ ih w =>
    Bool.rec false (ih (w >>' 64)) (Nat.beq (Nat.land top (d1 *' t1 +' (d2 *' t2 +' (d3 *' t3 +' (c +' (E +' rp *' Nat.mod w  18446744073709551616)))))) top)) T

/-- Constants: `r = ∑ B^i` (40), and for `n` rows `R = ∑ B^(39 j)`, `M = (B - 1) ∑ B^(40 j)`, `s = ∑ B^(40 j)`, `rp`, `top` for all lanes. -/
structure Cn where
  (r R M s rp : Nat)
/-- row `j`, lane `k` : `y_j + z_k + k` -/
def EE (c : Cn) (y z k : Nat) : Nat := Nat.land (y *' c.R) c.M *' c.r +' (c.s *' z +' c.rp *' k)

/-- Weights `m + d1, m + d2, m + d3` of the angles, `m` is common to all faces, vectors of the sides,
and the bound `(2^63 - k) / 2^50 - 384` of the face; `k'` is used instead of `k` when the second side is long too. -/
structure Fa where
  (d1 d2 d3 x1 x2 x3 k k' : Nat)
noncomputable def allF (g : Fa → Bool) (l : List Fa) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun f _ ih => Bool.rec false ih (g f)) l
/-- `x ≤ bX = B^61 - 1` and all lanes are below `2^58`; `mX` has the higher bits of all lanes. -/
def xOK (mX bX x : Nat) : Bool := Nat.ble x bX && Nat.beq (Nat.land x mX) 0
def lt4 (x : Nat) : Bool := Nat.ble x 4194303
def faOK (mX bX : Nat) (f : Fa) : Bool :=
  (lt4 f.d1 && (lt4 f.d2 && (lt4 f.d3 && (Nat.ble f.k 9223372036854775808 && Nat.ble f.k' 9223372036854775808)))) &&
    (xOK mX bX f.x1 && (xOK mX bX f.x2 && xOK mX bX f.x3))
def prOK (p : Pr) (m : Nat) : Bool := lt4 m && (lt4 p.k && (lt4 p.b0 && (lt4 p.b1 && (lt4 p.m0 && (lt4 p.m1 && lt4 p.m2)))))
/-- `c`: 40 rows, `c'`: 21 rows; `W = B^840`; `rp`, `top`: all 61 rows -/
noncomputable def oneS (c : Cn) (top : Nat) (T : Slab) (f : Fa) : Bool :=
  force (EE c (f.x2 >>' 1344) (f.x3 >>' 1344) f.k) fun E => go c.rp top f.d1 f.d2 f.d3 E T (f.x1 >>' 1344)
noncomputable def oneL (c c' : Cn) (W rp top : Nat) (T : Slab) (f : Fa) : Bool :=
  force (EE c' (Nat.mod f.x2 (Nat.pow 2 1344)) (f.x3 >>' 1344) f.k' +' W *' EE c (f.x2 >>' 1344) (f.x3 >>' 1344) f.k) fun E =>
    go rp top f.d1 f.d2 f.d3 E T f.x1
noncomputable def allS (p : Pr) (m : Nat) (R : Raw) (C : Cf) (c : Cn) (mX bX top : Nat) (l : List Fa) : Bool :=
  prOK p m && mk p m R C fun T => allF (fun f => faOK mX bX f && oneS c top T f) l
noncomputable def allL' (p : Pr) (m : Nat) (R : Raw) (C : Cf) (c c' : Cn) (mX bX W rp top : Nat) (l : List Fa) : Bool :=
  prOK p m && mk p m R C fun T => allF (fun f => faOK mX bX f && oneL c c' W rp top T f) l

/-! ### Test of the tables, once for all certificates: lanes below `2^36` -/
def tOK (mT bT : Nat) (x : Nat) : Bool := Nat.ble x bT && Nat.beq (Nat.land x mT) 0
def rawOK (mT bT : Nat) : Raw → Bool
  | .nil => true
  | .cons a t1 t2 t3 T => (tOK mT bT a && (tOK mT bT t1 && (tOK mT bT t2 && tOK mT bT t3))) && rawOK mT bT T
def cfOK (mT bT : Nat) : Cf → Bool
  | .nil => true
  | .cons x y0 y1 z0 z1 z2 T => (tOK mT bT x && (tOK mT bT y0 && (tOK mT bT y1 && (tOK mT bT z0 && (tOK mT bT z1 && tOK mT bT z2))))) && cfOK mT bT T
end T21.Face.K
