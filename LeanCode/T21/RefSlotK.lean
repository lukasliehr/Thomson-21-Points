module

public import T21.RefCertK

/-! Kernel part of the scalar inequalities of the stationary comparison (`Init` only): on a box, the difference of the
two sides is a quotient of polynomials in three nonnegative variables, and the numerator has no negative coefficient. -/

@[expose] public section
namespace T21.Ref.Cert
open CAP

/-- Quantities of a box for which the kernel computes numerals. -/
structure Bx (α : Type) where
  Ns : α
  Nr : α
  D : α
  X : α
  H : α
  P : α
  Q : α

section
variable {α : Type} (A : Ar α)

def num (n : Nat) : α := A.int (Int.ofNat n)

/-- With `s = Ns / D`, `r = Nr / (D X)`, `p = P / H`, `q = Q / H`: the difference of the two sides for `L = 0`, times a
positive number. `g` is `100 γ`, and the coefficients have the factor `2 ^ 34`. -/
def dif0 (g b : Nat) (B : Bx α) : α :=
  A.bind (A.mul B.Nr B.Nr) fun r2 => A.bind (A.mul B.Ns B.Ns) fun s2 =>
  A.bind (A.mul r2 B.Nr) fun r3 => A.bind (A.mul s2 B.Ns) fun s3 =>
  A.bind (A.mul (A.mul B.D B.D) B.D) fun d3 => A.bind (A.mul (A.mul B.X B.X) B.X) fun x3 =>
  A.bind (A.mul (A.mul r2 s3) (A.mul B.D B.X)) fun a => A.bind (A.mul (A.mul r3 s2) B.D) fun c =>
  A.bind (A.mul B.H B.H) fun h2 => A.bind (A.mul B.P B.P) fun p2 =>
  A.sub
    (A.mul (A.mul (num A 34359738368) (A.mul h2 B.H))
      (A.sub (A.add (A.mul (A.mul (num A (Nat.mul 8 (Nat.add 100 (Nat.mul 2 g)))) B.H) (A.sub a c))
          (A.mul (num A (Nat.add 100 g)) (A.add (A.mul B.Q c) (A.mul (num A 8) (A.mul B.P (A.mul r3 d3))))))
        (A.mul (num A g) (A.sub (A.mul B.Q a) (A.mul (num A 8) (A.mul (A.add B.P B.Q) (A.mul (A.mul d3 x3) s3)))))))
    (A.mul (A.mul (num A 1600) (A.mul r3 s3))
      (A.add (A.mul B.Q (A.add (A.mul h2 (A.add (A.add (A.mul (A.int (dec 44 44 b 0)) B.H) (A.mul (A.int (dec 44 44 b 2)) B.P))
            (A.mul (A.int (dec 44 44 b 4)) B.Q))) (A.mul (A.int (dec 44 44 b 5)) (A.mul p2 B.H))))
        (A.mul p2 (A.add (A.add (A.mul (A.int (dec 44 44 b 1)) h2) (A.mul (A.int (dec 44 44 b 3)) (A.mul B.P B.H)))
          (A.mul (A.int (dec 44 44 b 6)) p2)))))

/-- The factor of `L`, times the same positive number. -/
def dif1 (g b : Nat) (B : Bx α) : α :=
  A.bind (A.mul B.Nr B.Nr) fun r2 => A.bind (A.mul B.Ns B.Ns) fun s2 =>
  A.bind (A.mul r2 B.Nr) fun r3 => A.bind (A.mul s2 B.Ns) fun s3 =>
  A.bind (A.mul (A.mul r2 s3) (A.mul B.D B.X)) fun a => A.bind (A.mul (A.mul r3 s2) B.D) fun c =>
  A.bind (A.mul B.H B.H) fun h2 =>
  A.sub
    (A.mul (A.mul (num A 34359738368) (A.mul h2 B.H)) (A.sub (A.mul (num A (Nat.add 100 g)) c) (A.mul (num A g) a)))
    (A.mul (A.mul (num A 800) (A.mul r3 s3))
      (A.mul B.H (A.add (A.mul B.H (A.add (A.add (A.mul (A.int (dec 44 44 b 7)) B.H) (A.mul (A.int (dec 44 44 b 8)) B.P))
          (A.mul (A.int (dec 44 44 b 9)) B.Q))) (A.mul (A.int (dec 44 44 b 10)) (A.mul B.P B.P)))))

/-- The quantities of the box `s ∈ [S, S + 2)`, `ρ = r - s ∈ [P0, P1)` (both with the factor `2 ^ 20`),
`64 t / (V - ρ ^ 2) ∈ [w0, w1)`, where `V / 2 ^ 40` bounds `q`, in the variables `x`, `y`, `v`. The last argument
receives also the largest value of `2 L`, times `H`. -/
def boxB (V S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) (k : Bx α → α → α) : α :=
  A.bind (A.add (num A 1) v) fun ds => A.bind (A.add (num A 1) x) fun dx => A.bind (A.mul (num A 64) (A.add (num A 1) y)) fun dy =>
  A.bind (A.add (num A S) (A.mul (num A (Nat.add S 2)) v)) fun ns => A.bind (A.add (A.int P0) (A.mul (A.int P1) x)) fun nr =>
  A.bind (A.add (num A w0) (A.mul (num A w1) y)) fun nw =>
  A.bind (A.mul dx dx) fun dx2 => A.bind (A.mul nr nr) fun ρ2 => A.bind (A.mul (num A V) dx2) fun vd =>
  A.bind (A.mul nw (A.sub vd ρ2)) fun nt => A.bind (A.add (A.mul ρ2 dy) nt) fun nq =>
  A.bind (A.mul dx2 dy) fun xy =>
  A.bind (A.add (A.mul ns dx) (A.mul nr ds)) fun r =>
  A.bind (A.mul (num A 1048576) ds) fun d =>
  A.bind (A.mul (num A 2199023255552) (A.mul ds xy)) fun h =>
  A.bind (A.sub (A.mul (num A 2) (A.mul (A.mul ns nr) (A.mul dx dy))) (A.mul ds nt)) fun p =>
  A.bind (A.mul (A.mul (num A 2) ds) nq) fun q =>
  A.bind (A.mul (A.mul (num A 2) ds) (A.sub (A.mul (num A V) xy) nq)) fun l =>
  k ⟨ns, r, d, dx, h, p, q⟩ l

/-- The two numerators, one after the other: `D₀` and `D₀ + 2 L_max D₁`. -/
def box0 (V g b S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) : α := boxB A V S w0 w1 P0 P1 x y v fun B _ => dif0 A g b B
def box1 (V g b S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) : α :=
  boxB A V S w0 w1 P0 P1 x y v fun B l => A.add (dif0 A g b B) (A.mul l (dif1 A g b B))
end

/-- `z` is a natural number, and all its `N` digits of width `w` are below `2 ^ (w - 1)`. -/
noncomputable def nonneg (w N : Nat) (z : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun n => frcN n fun n => Nat.beq (Nat.land n (Nat.mul (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub w 1))) (ones w N))) 0 &&
      Nat.beq (Nat.shiftRight n (Nat.mul w N)) 0)
    (fun _ => false) z

/-- A subdivision: in `ρ`, in the second variable, or none. -/
inductive Tr where
  | l : Tr
  | r (m : Int) (a b : Tr) : Tr
  | w (m : Nat) (a b : Tr) : Tr

/-- Every box of the subdivision is accepted. -/
noncomputable def cover (wd V g b S : Nat) (t : Tr) : Nat → Nat → Int → Int → Bool :=
  Tr.rec (motive := fun _ => Nat → Nat → Int → Int → Bool)
    (fun w0 w1 P0 P1 =>
      Nat.ble w1 64 && (decide (Int.natAbs P0 ≤ 1048576) && decide (Int.natAbs P1 ≤ 1048576)) && (Nat.ble w0 64) &&
      nonneg wd 660 (box0 intAr V g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) &&
      nonneg wd 660 (box1 intAr V g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))))
    (fun m _ _ ia ib w0 w1 P0 P1 => ia w0 w1 P0 m && ib w0 w1 m P1)
    (fun m _ _ ia ib w0 w1 P0 P1 => ia w0 m P0 P1 && ib m w1 P0 P1) t

/-- The range `[l, h)` of `ρ` contains all values for chords in `[lo, hi] / 10 ^ 4` and `ρ ^ 2 < V / 2 ^ 40`. -/
noncomputable def rangeOk (V S lo hi : Nat) (l h : Int) : Bool :=
  (decide (10000 * (l + S + 2) ≤ lo * 1048576) || (decide (l ≤ 0) && decide ((V : Int) ≤ l * l))) &&
  (decide ((hi : Int) * 1048576 < 10000 * (h + S)) || (decide (0 ≤ h) && decide ((V : Int) ≤ h * h)))

/-- The scalar inequality for the class `c`: the table `T` of the coefficients, the table `C` of the chords. -/
noncomputable def slotClass (C T V g c lo hi : Nat) (t : Tr) (l h : Int) : Bool :=
  frcN (slot 484 T c) fun b => frcN (slot 24 C c) fun S =>
    Nat.ble 1 S && Nat.ble S 2097152 && rangeOk V S lo hi l h && cover 417 V g b S t 0 64 l h
end T21.Ref.Cert
