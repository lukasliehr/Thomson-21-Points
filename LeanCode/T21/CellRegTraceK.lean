module
public import T21.CellRegFastK
@[expose] public section
namespace T21.Ref.Cell.K.T
open CAP T21.Pd
abbrev V := Sg
structure ProofData where
  W : Nat
  Q : Nat
def pos (z : V) := z.1
def neg (z : V) := z.2
def zero : V := (0,0)
def sum3 (f : Nat → V) : V := pls (f 0) (pls (f 1) (f 2))
def loc (s : Nat) : Nat × Nat := pairs.getD s (0,0)
def wpv (w i j : Nat) : Nat := slot 43 w (64*i+j)
noncomputable def column (w r : Nat) : Nat :=
  packN 63 lane fun j => wpv w r j
noncomputable def col (w s b : Nat) : V :=
  let ij := loc s
  (column w (3*ij.1+b), if ij.1=ij.2 then sh (ones lane 63) 42 else column w (3*ij.2+b))
noncomputable def af (D : RegDat) (s a b : Nat) : V :=
  let ij := loc s
  coefficient D s ij.1 ij.2 a b
/-- Three products of a coefficient with an entire packed inverse row. -/
noncomputable def whole (D : RegDat) (w s a : Nat) : V :=
  sum3 fun b => times (col w s b) (af D s b a)
def part (v : V) (i : Nat) : V := (slot (3*lane) v.1 i, slot (3*lane) v.2 i)
def apart (v : V) (i j : Nat) : V :=
  if i=j then part v i else pls (part v i) (sw (part v j))
def threeBlocks (x y z : V) : V :=
  (x.1 + sh y.1 (3*lane) + sh z.1 (6*lane),x.2 + sh y.2 (3*lane) + sh z.2 (6*lane))
noncomputable def reverseF (D : RegDat) (t : Nat) : V :=
  (packN 9 lane (fun k => (af D t ((8-k)/3) ((8-k)%3)).1),
   packN 9 lane (fun k => (af D t ((8-k)/3) ((8-k)%3)).2))
def inc (i j k l : Nat) : V :=
  red (ind i k + (if i != j && k != l then ind j l else 0))
    ((if i != j then ind j k else 0)+(if k != l then ind i l else 0))
noncomputable def bind (x y z : V) (D : RegDat) (s t : Nat) : V :=
  let p := loc s
  let q := loc t
  let m := inc p.1 p.2 q.1 q.2
  if m.1+m.2=0 then zero else
    let a := threeBlocks (apart x q.1 q.2) (apart y q.1 q.2) (apart z q.1 q.2)
    let b := reverseF D t
    let get := fun x y => slot lane (Nat.mul x y) 8
    times m (get a.1 b.1 + get a.2 b.2, get a.1 b.2 + get a.2 b.1)
/-- Upper triangle in the format of PackPsd. Test a one-tick absolute error
after subtracting 231 extra ticks on the diagonal. -/
def near (v : V) (s t q : Nat) : Bool :=
  let left := (sh ((if s=t then 32*2^60-231 else 0)+2^66) 200) + v.2
  let right := sh q 200 + v.1
  Nat.ble left (right+2^200) && Nat.ble right (left+2^200)
noncomputable def rowOK (D : RegDat) (A : ProofData) (s : Nat) : Bool :=
  forceS (whole D A.W s 0) fun x => forceS (whole D A.W s 1) fun y =>
  forceS (whole D A.W s 2) fun z => frcN (Nat.shiftRight A.Q (18942*s)) fun q =>
  al (fun k => let t := s+k
               near (bind x y z D s t) s t (slot 82 q t)) (231-s)
noncomputable def traces (D : RegDat) (A : ProofData) : Bool :=
  pd (par 231) A.Q && al (rowOK D A) 231
def data (R : Rg) (l a b nu : Nat) : RegDat := ⟨R.g,l,a,b,0,nu,R.M,#[]⟩
noncomputable def sqK (R : Rg) (l a b nu : Nat) (A : ProofData) : Bool :=
  Fast.first24 R.M A.W && traces (data R l a b nu) A
end T21.Ref.Cell.K.T
