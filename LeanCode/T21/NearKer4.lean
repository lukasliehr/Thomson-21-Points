import T21.NearKer3

/-! # Kernel test: a piece moved by an automorphism of the hull -/
namespace T21.Near.K
open T21.Face.K T21.One.K T21.Cov.K

def mvP (m : Au) (p q : Pa) : Bool :=
  (((Nat.blt q.j q.i && Nat.blt q.i 21) && (Nat.blt p.j p.i && Nat.blt p.i 21)) &&
    ((Nat.beq (gg m p.i) q.i && Nat.beq (gg m p.j) q.j) || (Nat.beq (gg m p.i) q.j && Nat.beq (gg m p.j) q.i))) &&
  ((Nat.beq q.a0 p.a0 && Nat.beq q.b0 p.b0) && ((Nat.beq q.a1 p.a1 && Nat.beq q.b1 p.b1) && (Nat.beq q.a2 p.a2 && Nat.beq q.b2 p.b2)))
def mvL (m : Au) : List Pa → List Pa → Bool
  | [], [] => true
  | p :: P, q :: Q => mvP m p q && mvL m P Q
  | _, _ => false
def mvC (m : Au) : List Cnd → List Cnd → Bool
  | [], [] => true
  | c :: C, d :: D => (mvL m c.ps d.ps && (Nat.beq d.g c.g && Nat.beq d.g' c.g')) && mvC m C D
  | _, _ => false
/-- `Q` is the piece `P`, moved by the automorphism `m` (only the intervals and the conditions of `Q` are used) -/
def mvK (m : Au) (P Q : NP) : Bool := allN (fun k => Nat.beq (sta Q.st (ge m k)) (sta P.st k)) 57 && mvC m P.cs Q.cs
/-- The pieces `Qs` are the pieces of `L` with the numbers `I.1`, moved by the automorphisms of `M` with the numbers `I.2`. -/
def mvsK (L : List NP) (M : List Au) : List (Nat × Nat) → List NP → Bool
  | [], [] => true
  | a :: I, Q :: Qs => ((Nat.blt a.1 (List.length L) && Nat.blt a.2 (List.length M)) && mvK (List.getD M a.2 ⟨0, 0⟩) (List.getD L a.1 n00) Q) && mvsK L M I Qs
  | _, _ => false
end T21.Near.K
