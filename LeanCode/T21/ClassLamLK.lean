module

public import T21.ClassLamK

/-! # Lists of tested classes and the search in them -/

@[expose] public section
namespace T21.Ref.Lam

/-- the data of a class, units as in `clsK` -/
structure Cl where
  (c s1 s2 E t a b : Nat)
/-- all classes of a chunk pass the test; at most 40 classes for one theorem (44 MB for each) -/
noncomputable def allK (V : TV) : List Cl → Bool
  | [] => true
  | x :: L => clsK V x.c x.s1 x.s2 x.E x.t x.a x.b && allK V L
/-- search in a chunk, `s1` first -/
def memK : List Cl → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _ => false
  | x :: L, c, s1, s2, E, t, a, b =>
    (Nat.beq x.s1 s1 && (Nat.beq x.c c && Nat.beq x.s2 s2 && Nat.beq x.E E && Nat.beq x.t t && Nat.beq x.a a && Nat.beq x.b b)) || memK L c s1 s2 E t a b
/-- search in several chunks -/
def anyK : List (List Cl) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _ => false
  | L :: M, c, s1, s2, E, t, a, b => memK L c s1 s2 E t a b || anyK M c s1 s2 E t a b
end T21.Ref.Lam
