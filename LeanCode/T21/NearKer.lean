import T21.OneNK
import T21.CovKer

/-! # Kernel test: from the pieces of a hull to bounds of all products

All bounds have the unit `10^-6` and are bounds of `10^6 (1 + t)`, `t` the product of a pair `j < i`. A table `TB` holds a lower and an upper bound for each
pair (fields of 32 bits, number `pix i j`). A claim `Fc` says that one product is at most (`s = true`) or at least (`s = false`) `b`; a claim with `i = 0` says
that the hull is impossible. It is proved by a tree `Nt`, whose leaves are the conditions of the pieces and whose nodes divide the interval of an edge,
under the assumption that the claim is false and that the table holds. `chK` goes through a list of claims: every claim may use the table made by the
claims before it, and it is put into the table together with its images under the automorphisms of the hull.
The meaning is proved in `T21/NearTr.lean`. -/
namespace T21.Near.K
open T21.Face.K T21.One.K T21.Cov.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

structure TB where
  (lo hi : Nat)
structure Fc where
  (i j : Nat)
  (s : Bool)
  (b : Nat)
inductive Nt where
  | lf (p c : Nat)
  | nd (k m : Nat) (x y : Nt)
/-- a claim, the intervals of the edges at the start, and the tree -/
structure Cl where
  (f : Fc)
  (st : Nat)
  (T : Nt)

def pix (i j : Nat) : Nat := Nat.div (i *' (i -' 1)) 2 +' j
def lw (K : TB) (i j : Nat) : Nat := fld K.lo (pix i j)
def up (K : TB) (i j : Nat) : Nat := fld K.hi (pix i j)
/-- the bounds of a pair if the claim is false -/
def lwA (K : TB) (f : Fc) (i j : Nat) : Nat := bif f.s && (Nat.beq f.i i && Nat.beq f.j j) then f.b else lw K i j
def upA (K : TB) (f : Fc) (i j : Nat) : Nat := bif !f.s && (Nat.beq f.i i && Nat.beq f.j j) then f.b else up K i j

/-- The condition contradicts the bounds. -/
def ps1 (K : TB) (f : Fc) (P : Pa) : Nat := 1000000 *' (P.a0 +' P.b1) +' P.a1 *' lwA K f P.i P.j
def ng1 (K : TB) (f : Fc) (P : Pa) : Nat := 1000000 *' (P.b0 +' P.a1) +' P.b1 *' upA K f P.i P.j
def psS (K : TB) (f : Fc) : List Pa → Nat
  | [] => 0
  | P :: L => ps1 K f P +' psS K f L
def ngS (K : TB) (f : Fc) : List Pa → Nat
  | [] => 0
  | P :: L => ng1 K f P +' ngS K f L
def cdK (K : TB) (f : Fc) (c : Cnd) : Bool :=
  List.all c.ps (fun P => Nat.beq P.a2 0 && Nat.beq P.b2 0) &&
    Nat.ble (268435456 *' ngS K f c.ps +' 1000000 *' c.g) (268435456 *' psS K f c.ps +' 1000000 *' c.g')

def c00 : Cnd := ⟨[], 0, 0⟩
def n00 : NP := ⟨[], 0, 0, [], []⟩
def ntK (L : List NP) (K : TB) (f : Fc) : Nt → Nat → Bool
  | .lf p c, s => Nat.blt p (List.length L) && (fun P => Nat.blt c (List.length P.cs) && (cdK K f (List.getD P.cs c c00) &&
      allN (fun k => (Nat.blt (loS (sta s k)) (hiS (sta s k)) && Nat.ble (hiS (sta P.st k)) 60) && leS (sta s k) (sta P.st k)) 57)) (List.getD L p n00)
  | .nd k m a b, s => (Nat.blt k 57 && (Nat.blt (loS (sta s k)) m && (Nat.blt m (hiS (sta s k)) && Nat.ble (hiS (sta s k)) 60))) &&
      (ntK L K f a (put s k (loS (sta s k) +' 64 *' m)) && ntK L K f b (put s k (m +' 64 *' hiS (sta s k))))

/-- the inner products of the 61 nodes, unit `2^-14` -/
def ndx : List Nat := [3552, 4318, 4798, 5070, 5343, 5616, 5883, 6150, 6379, 6607, 6733, 6830, 6922, 7005, 7089, 7173, 7266, 7379, 7499, 7616, 7862, 7861, 8182, 8503, 8823, 9181, 9445, 9667, 9881, 10080, 10230, 10350, 10455, 10553, 10644, 10735, 10821, 10896, 10971, 11043, 11115, 11187, 11256, 11323, 11389, 11456, 11518, 11581, 11644, 11707, 11772, 11837, 11904, 11971, 12041, 12131, 12250, 12388, 12526, 12828, 13133]
/-- The interval `s` contains every product between `l` and `u`. -/
def ivK (s l u : Nat) : Bool :=
  (Nat.beq (loS s) 0 || (Nat.ble ((List.getD ndx (loS s) 0 +' 16384) *' 1000000) (16384 *' l) && (Nat.blt (loS s) 20 || Nat.ble 1479800 l))) &&
  (Nat.beq (hiS s) 60 || (Nat.ble (16384 *' u) ((List.getD ndx (hiS s) 0 +' 16384) *' 1000000) && (Nat.blt 21 (hiS s) || Nat.blt u 1479800)))
/-- The start intervals follow from the table and from the assumption. -/
def stT (R : RW) (K : TB) (f : Fc) (s : Nat) : Bool :=
  allN (fun k => (fun e => ((Nat.blt e.y e.z && Nat.blt e.z 21) && (Nat.ble (loS (sta s k)) 60 && Nat.ble (hiS (sta s k)) 60)) &&
    ivK (sta s k) (lwA K f e.z e.y) (upA K f e.z e.y)) (List.getD R.es k e00)) 57
def clK (R : RW) (L : List NP) (K : TB) (c : Cl) : Bool :=
  (Nat.beq c.f.i 0 || (Nat.blt c.f.i 21 && Nat.blt c.f.j c.f.i)) && (stT R K c.f c.st && ntK L K c.f c.T c.st)

/-- field `p` (below 210) of `T` is replaced by `v` -/
def pt (T p v : Nat) : Nat :=
  Nat.lor (Nat.land T (Nat.xor (Nat.sub (Nat.pow 2 6720) 1) (Nat.shiftLeft 4294967295 (32 *' p)))) (Nat.shiftLeft v (32 *' p))
/-- The claim `f`, moved by the automorphism `m`, is put into the table. -/
def nlo (f : Fc) (m : Au) (lo : Nat) : Nat := (fun p => bif !f.s && Nat.blt (fld lo p) f.b then pt lo p f.b else lo) (pix (Nat.max (gg m f.i) (gg m f.j)) (Nat.min (gg m f.i) (gg m f.j)))
def nhi (f : Fc) (m : Au) (hi : Nat) : Nat := (fun p => bif f.s && Nat.blt f.b (fld hi p) then pt hi p f.b else hi) (pix (Nat.max (gg m f.i) (gg m f.j)) (Nat.min (gg m f.i) (gg m f.j)))
noncomputable def upM (f : Fc) : List Au → Nat → Nat → (Nat → Nat → Bool) → Bool
  | [], lo, hi, k => k lo hi
  | m :: M, lo, hi, k => force (nlo f m lo) fun lo' => force (nhi f m hi) fun hi' => upM f M lo' hi' k
/-- The claims in their order, from the table `lo, hi` to the table `K'`. -/
noncomputable def chK (R : RW) (L : List NP) (M : List Au) (K' : TB) : List Cl → Nat → Nat → Bool
  | [], lo, hi => Nat.beq lo K'.lo && Nat.beq hi K'.hi
  | c :: C, lo, hi => (Nat.blt c.f.b 4294967296 && (Nat.blt 0 c.f.i && clK R L ⟨lo, hi⟩ c)) && upM c.f M lo hi fun lo hi => chK R L M K' C lo hi
/-- The edge `j i` is one of the edges `k` with a bit in `b`. -/
def shE (b i j : Nat) : List Ed → Nat → Bool
  | [], _ => false
  | e :: E, k => ((Nat.beq e.y j && Nat.beq e.z i) && Nat.testBit b k) || shE b i j E (Nat.succ k)
/-- The table at the start: `-1 ≤ t`, or `0.4798 ≤ t` for an edge in `b` (they are not long), and `t ≤ 0.4798` for a pair that is not an edge. -/
def tb0 (R : RW) (b : Nat) (K : TB) : Bool :=
  allN (fun i => allN (fun j => (Nat.beq (lw K i j) 0 || (Nat.ble (lw K i j) 1479800 && shE b i j R.es 0)) && Nat.ble (bif ad R i j then 2000000 else 1479800) (up K i j)) i) 21
/-- The relabelling `m` is injective, and the bounds of the table are inside the box `B` (pairs `i < j` in lexicographic order, unit `10^-6`, values `10^6 (1 + t)`). -/
def boxK (K : TB) (m : Au) (B : List (Nat × Nat)) : Bool :=
  allN (fun i => Nat.blt (gg m i) 21 && allN (fun j => (!Nat.beq (gg m i) (gg m j)) && ((fun p q => Nat.ble p.1 (fld K.lo q) && Nat.ble (fld K.hi q) p.2)
    (List.getD B (Nat.div (j *' (41 -' j)) 2 +' (i -' j -' 1)) (0, 0)) (pix (Nat.max (gg m i) (gg m j)) (Nat.min (gg m i) (gg m j))))) i) 21
end T21.Near.K
