module
public import T21.CellStepK
@[expose] public section
namespace T21.Ref.Cell.K
open CAP T21.Pd
/-- Coordinates use the CellStepK encoding. Coefficients l are 2^-40, a,b and nu
are 2^-32. The triangle is in the CellStepK order. Inverse rows have 45-bit
lanes with offset 2^44 and unit 2^-36. Only upper entries are read. -/
structure RegDat where
  g : Nat
  l : Nat
  a : Nat
  bp : Nat
  bn : Nat
  nu : Nat
  metric : Nat
  inv : Array Nat

abbrev Sg := Nat × Nat
def red (p n : Nat) : Sg := (Nat.sub p n, Nat.sub n p)
def times (x y : Sg) : Sg :=
  (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2), Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1))
def pls (x y : Sg) : Sg := (Nat.add x.1 y.1, Nat.add x.2 y.2)
def sc (a : Nat) (x : Sg) : Sg := (Nat.mul a x.1,Nat.mul a x.2)
def sw (x : Sg) : Sg := (x.2,x.1)
noncomputable def forceS (x : Sg) (f : Sg → Bool) : Bool :=
  frcN x.1 fun p => frcN x.2 fun n => f (p,n)
def sh (x k : Nat) : Nat := Nat.shiftLeft x k
def mh (i j : Nat) : Nat :=
  Nat.add (Nat.sub (Nat.mul 63 i) (Nat.div (Nat.mul i (Nat.sub i 1)) 2)) (Nat.sub j i)
def wij (D : RegDat) (i j : Nat) : Nat :=
  slot 45 (D.inv[(min i j)]?.getD 0) (max i j)
def lane : Nat := 352
def wp (i a b : Nat) : Nat := 9*i+3*a+b
/-- All point rows of one inverse block column, already spaced for nine output coordinates. -/
noncomputable def column (D : RegDat) (i a b : Nat) : Nat :=
  sm (fun p => sh (wij D (3*p+a) (3*i+b)) (lane*9*p)) 21
noncomputable def buildCols (D : RegDat) (f : Array Nat → Bool) : Bool :=
  ((List.range 189).foldr (fun k next arr =>
    frcN (column D (k/9) ((k/3)%3) (k%3)) fun v => next (arr.push v)) f) #[]
def dx (D : RegDat) (i j a : Nat) : Sg :=
  red (slot 22 D.g (3*i+a)) (slot 22 D.g (3*j+a))
def n2 (x : Sg) : Nat := (x.1+x.2)*(x.1+x.2)
noncomputable def coefficient (D : RegDat) (s i j a b : Nat) : Sg :=
  if i=j then (if a=b then sh (slot 40 D.nu i) 80 else 0,0)
  else
    let v := sc (slot 40 D.a s) (times (dx D i j a) (dx D i j b))
    let n := if a=b then sm (fun p => n2 (dx D i j p)) 3 else 0
    let u := pls v (sc n (slot 40 D.bn s,slot 40 D.bp s))
    sc (slot 48 D.l s) (red u.1 u.2)

structure FRow where
  i : Nat
  j : Nat
  rev : Sg
  wf : Sg
/-- A complete 63 by 3 inverse strip, evaluated as one polynomial. Each row
uses 15 digits; after multiplication the dot products are at 2,7,12. -/
noncomputable def strip (D : RegDat) (i : Nat) : Nat :=
  sm (fun r => sh
    (Nat.add (wij D r (3*i)) (Nat.add (sh (wij D r (3*i+1)) lane) (sh (wij D r (3*i+2)) (2*lane))))
    (r*(15*lane))) 63
noncomputable def strips (D : RegDat) (f : List Nat → Bool) : Bool :=
  (List.range 21).foldr (fun i next l => frcN (strip D i) fun x => next (x::l)) (fun l => f l.reverse) []
noncomputable def mkRow (D : RegDat) (cols : List Nat) (off s i j : Nat)
    (f : FRow → Bool) : Bool :=
  let loop := (List.range 9).foldr (fun k (next : Sg → Sg → Bool) a b =>
    forceS (coefficient D s i j (k/3) (k%3)) fun v =>
      let l := lane*(2-k/3+5*(k%3))
      let m := lane*(42-15*(k/3)-5*(k%3))
      next (pls a (sh v.1 l, sh v.2 l)) (pls b (sh v.1 m, sh v.2 m)))
  loop (fun a b => forceS a fun c => forceS b fun r =>
    frcN (cols.getD i 0) fun x =>
    frcN (if i=j then off else cols.getD j 0) fun y =>
      forceS (times (x,y) c) fun wf => f ⟨i,j,r,wf⟩) (0,0) (0,0)
def pairs : List (Nat × Nat) :=
  ((List.range 21).flatMap fun i => (List.range (20-i)).map fun k => (i,i+k+1)) ++
    ((List.range 21).map fun i => (i,i))
noncomputable def rows (D : RegDat) (cols : List Nat) (f : List FRow → Bool) : Bool :=
  frcN (sh ((ones (15*lane) 63)*(ones lane 3)) 44) fun off =>
  (pairs.foldr (fun ij (next : Nat → List FRow → Bool) k acc =>
    mkRow D cols off k ij.1 ij.2 fun z => next (k+1) (z::acc))
    (fun _ acc => f acc.reverse)) 0 []
def ind (a b : Nat) : Nat := if a=b then 1 else 0
def incidence (x y : FRow) : Sg :=
  red (ind x.i y.i + (if x.i != x.j && y.i != y.j then ind x.j y.j else 0))
    ((if x.i != x.j then ind x.j y.i else 0)+(if y.i != y.j then ind x.i y.j else 0))
def block9 (v i : Nat) : Nat := slot (45*lane) v i
noncomputable def gram (x y : FRow) : Sg :=
  let k := incidence x y
  if k.1+k.2=0 then (0,0) else
    let p := (block9 x.wf.1 y.i,block9 x.wf.2 y.i)
    let q := if y.i=y.j then p else pls p (block9 x.wf.2 y.j,block9 x.wf.1 y.j)
    let v := times q y.rev
    times k (slot lane v.1 44,slot lane v.2 44)

def par (n : Nat) : Par := ⟨n,82,66,34,78,35,100,1073741824,12⟩
def blockEntry (D : RegDat) (i j : Nat) : Nat :=
  let z := 2^66
  if i>j then z else if j<63 then
    z + (sh (slot 36 D.metric (mh i j)) 29) - 2^64
  else if i<63 then (if j=i+63 then z-2^60 else z)
  else z + (sh (wij D (i-63) (j-63)) 24) - 2^68
noncomputable def packN (n w : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun k v => Nat.add v (sh (f k) (k*w))) n
noncomputable def firstK (D : RegDat) : Bool :=
  -- Reject inverse entries that would be truncated at zero or carry at the input scale.
  al (fun i => al (fun j => let w := wij D i j
    Nat.ble (3*2^42) w && Nat.blt w (5*2^42)) 63) 63 &&
  pd (par 126) (packN 126 (82*126) fun i => packN 126 82 (blockEntry D i))

/-- With the 260-bit product denominator, the rounded residual is in units 2^-60. -/
noncomputable def traceRow (i : Nat) (x : FRow) (ys : List FRow) (f : Nat → Bool) : Bool :=
  (ys.foldr (fun y (next : Nat → Nat → Bool) j row =>
    forceS (gram x y) fun v =>
      let base := if i=j then 2^66+32*2^60-231 else 2^66
      frcN ((sh base 200)+v.2+2^199-1) fun b =>
      (Nat.ble v.1 b && (frcN ((b-v.1) >>> 200) fun a =>
        Nat.blt a (2^67) && next (j+1) (Nat.lor row (sh a (82*j))))))
    (fun _ row => f row)) i (Nat.mul (2^66) (ones 82 i))
noncomputable def traceRows (l : List FRow) (i acc : Nat) (f : Nat → Bool) : Bool :=
  match l with
  | [] => f acc
  | x :: xs => traceRow i x (x::xs) fun row =>
      traceRows xs (i+1) (Nat.lor acc (sh row (82*231*i))) f
noncomputable def regK (D : RegDat) : Bool :=
  firstK D && strips D fun cs => rows D cs fun l => traceRows l 0 0 (pd (par 231))
end T21.Ref.Cell.K
