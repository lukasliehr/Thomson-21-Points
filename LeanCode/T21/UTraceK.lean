module
public import T21.CellRegTraceK
public meta import CAPNumeral.Unroll
@[expose] public section
namespace T21.Ref.Cell.K.UTrace
open CAP T21.Pd
abbrev V := Sg
noncomputable def columnI (w r : Nat) := frcN (slot 2752 w r) fun x => packN 63 lane fun j => slot 43 x j
noncomputable def wholeI (D : RegDat) (w s i j a : Nat) : V :=
  T.sum3 fun b => times (frcN (3*i+b) (columnI w), if i=j then sh (ones lane 63) 42 else frcN (3*j+b) (columnI w)) (coefficient D s i j b a)
noncomputable def packRev (f : Nat → Nat → V) : V :=
  (packN 9 lane (fun k => (f ((8-k)/3) ((8-k)%3)).1),
   packN 9 lane (fun k => (f ((8-k)/3) ((8-k)%3)).2))
noncomputable def packRevU (f : Nat → Nat → V) := unroll% [packRev,packN] (packRev f)
theorem packRevU_eq (f : Nat → Nat → V) : packRevU f = packRev f := rfl
noncomputable def revI (D : RegDat) (t i j : Nat) : V := packRevU (coefficient D t i j)
def dotI (x y z rev : V) (i j : Nat) : V :=
  let a := T.threeBlocks (T.apart x i j) (T.apart y i j) (T.apart z i j)
  let get := fun x y => slot lane (Nat.mul x y) 8
  (get a.1 rev.1 + get a.2 rev.2, get a.1 rev.2 + get a.2 rev.1)
noncomputable def nz (D : RegDat) (s : Nat) (x y z : V) (q t i j p n : Nat) :=
  T.near (times (p,n) (dotI x y z (revI D t i j) i j)) s t (slot 82 q t)
def gap (q off mask neutral : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight q off) mask) neutral
noncomputable def gapExact (s q len off mask neutral : Nat) : Bool :=
  gap q off mask neutral || al (fun j => T.near T.zero s (off/82+j) (slot 82 q (off/82+j))) len
inductive Item where
  | run (length off mask neutral : Nat)
  | hit (t i j p n : Nat)
noncomputable def scan (D : RegDat) (s : Nat) (x y z : V) (q : Nat) (L : List Item) : Bool :=
  L.rec true fun it _ v =>
    (match it with
    | .run len off mask n => gapExact s q len off mask n
    | .hit t i j p n => nz D s x y z q t i j p n) && v
noncomputable def withRow (D : RegDat) (A : T.ProofData) (s i j : Nat) (f : V → V → V → Nat → Bool) :=
  forceS (wholeI D A.W s i j 0) fun x => forceS (wholeI D A.W s i j 1) fun y =>
  forceS (wholeI D A.W s i j 2) fun z => frcN (slot 18942 A.Q s) (f x y z)
end T21.Ref.Cell.K.UTrace
