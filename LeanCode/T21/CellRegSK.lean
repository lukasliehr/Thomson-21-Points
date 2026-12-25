module

public import T21.CellStepK

/-! **The scalar part of a region** in the kernel (`Init` only): the windows of the admission belong to classes of pairs that pass the test `K`,
and every point pays the charges of its pairs. Meaning: `T21/CellRegS.lean`. -/

@[expose] public section
namespace T21.Ref.Cell
open CAP T21.Pd

/-- The classes of the 210 pairs `i < j` (index `i (41 - i) / 2 + j - i - 1`), lanes of 40 bits, unit `2 ^ -32`: the least cosine between the chord of
the centre and the direction of the region, the least and the largest chord, the charge; `E` bounds `|d i - d j|`. -/
structure Cs where
  E : Nat
  c : Nat
  s1 : Nat
  s2 : Nat
  t : Nat

/-- The index of the pair `i < j`. -/
noncomputable def ix (i j : Nat) : Nat := Nat.sub (Nat.sub (Nat.add (Nat.div (Nat.mul i (Nat.sub 41 i)) 2) j) i) 1
/-- The square of a difference. -/
noncomputable def df (a b : Nat) : Nat := frcN (Nat.add (Nat.sub a b) (Nat.sub b a)) fun d => Nat.mul d d
/-- The square of the chord of the direction. -/
noncomputable def gg (g i j : Nat) : Nat :=
  Nat.add (df (slot 22 g (Nat.mul 3 i)) (slot 22 g (Nat.mul 3 j)))
    (Nat.add (df (slot 22 g (Nat.add (Nat.mul 3 i) 1)) (slot 22 g (Nat.add (Nat.mul 3 j) 1)))
      (df (slot 22 g (Nat.add (Nat.mul 3 i) 2)) (slot 22 g (Nat.add (Nat.mul 3 j) 2))))

/-- The pair `j < i`. `K c s1 s2 E t a b` is the test of a class, units `2 ^ -32`, `a, b` in `2 ^ -112`. -/
noncomputable def prK (K : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (R : Rg) (l a b : Nat) (C : Cs) (i j : Nat) : Bool :=
  frcN (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j) fun e => frcN (ix j i) fun e' =>
  frcN (gg R.g i j) fun G => frcN (Nat.mul (slot 48 l e') G) fun w =>
  frcN (slot 40 C.c e') fun c => frcN (slot 40 C.s1 e') fun s1 => frcN (slot 40 C.s2 e') fun s2 =>
  frcN (Nat.mul w (slot 40 a e')) fun a => frcN (Nat.mul w (slot 40 b e')) fun b => frcN (slot 40 C.t e') fun t =>
  and (and (and (Nat.ble 395824186000 (slot 44 R.s1 e)) (Nat.ble 1 G))
    (and (and (Nat.ble (Nat.mul s1 s1) (Nat.shiftLeft (slot 44 R.s1 e) 24)) (Nat.ble (Nat.shiftLeft (slot 44 R.s2 e) 24) (Nat.mul s2 s2)))
      (Nat.ble (Nat.mul (Nat.mul c c) G) (Nat.shiftLeft (slot 44 R.kg e) 64)))) (K c s1 s2 C.E t a b)

/-- The charges of the point `i`. -/
noncomputable def ndK (R : Rg) (nu : Nat) (C : Cs) (i : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.shiftLeft (sm (fun j => cond (Nat.ble i j) (cond (Nat.ble j i) 0 (slot 40 C.t (ix i j))) (slot 40 C.t (ix j i))) 21) 32) (Nat.shiftLeft R.m 60))
    (Nat.mul (slot 40 nu i) (slot 40 nu i))

noncomputable def rgK (K : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (R : Rg) (l a b nu : Nat) (C : Cs) : Bool :=
  and (and (Nat.ble R.m 1024) (Nat.ble (Nat.shiftLeft R.q 25) (Nat.mul C.E C.E)))
    (and (al (ndK R nu C) 21) (al (fun i => al (prK K R l a b C i) i) 21))

/-- The regions by their number; the default is a region that admits no centre. -/
noncomputable def rgs (l : List (Nat × Rg)) : Nat → Rg :=
  List.rec (motive := fun _ => Nat → Rg) (fun _ => ⟨0, 0, 0, 0, 0, 0, 0⟩) (fun p _ ih r => cond (Nat.beq r p.1) p.2 (ih r)) l
end T21.Ref.Cell
