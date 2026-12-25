module

/-! # Kernel arithmetic of the four-point certificates

A polynomial in the local variables `x_i` with integer coefficients is evaluated at `x_i = 2^(L g_i)` (Kronecker substitution); the meaning
of all functions is proved in `T21/QuadP.lean` and later files. The kernel evaluates lazily; `frc`, `frcZ` give literals to their argument. -/

@[expose] public section
namespace T21.Quad.K
set_option linter.unusedVariables false

noncomputable def frc (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun n _ => f n) (Nat.add e 1)
noncomputable def frcZ (z : Int) (f : Int → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => frc n fun n => f (Int.ofNat n)) (fun n => frc n fun n => f (Int.negSucc n)) z

/-- Polynomials with the coefficients in the lanes of a number: `lf k` is the lane `k`, `nd i g a b = a + x_i b`, `mu i g b = x_i b`;
`g` is the shift of the variable `i`. -/
inductive Ht where
  | lf (k : Nat)
  | nd (i g : Nat) (a b : Ht)
  | mu (i g : Nat) (b : Ht)

noncomputable def ex (w m D : Nat) (t : Ht) : Nat :=
  Ht.rec (motive := fun _ => Nat) (fun k => Nat.land (Nat.shiftRight D (Nat.mul w k)) m) (fun _ g _ _ x y => Nat.add x (Nat.shiftLeft y g))
    (fun _ g _ y => Nat.shiftLeft y g) t
noncomputable def one (t : Ht) : Nat :=
  Ht.rec (motive := fun _ => Nat) (fun _ => 1) (fun _ g _ _ x y => Nat.add x (Nat.shiftLeft y g)) (fun _ g _ y => Nat.shiftLeft y g) t
/-- the same with the shift `s i` for the variable `i` -/
noncomputable def exv (s : Nat → Nat) (w m D : Nat) (t : Ht) : Nat :=
  Ht.rec (motive := fun _ => Nat) (fun k => Nat.land (Nat.shiftRight D (Nat.mul w k)) m) (fun i _ _ _ x y => Nat.add x (Nat.shiftLeft y (s i)))
    (fun i _ _ y => Nat.shiftLeft y (s i)) t
noncomputable def onev (s : Nat → Nat) (t : Ht) : Nat :=
  Ht.rec (motive := fun _ => Nat) (fun _ => 1) (fun i _ _ _ x y => Nat.add x (Nat.shiftLeft y (s i))) (fun i _ _ y => Nat.shiftLeft y (s i)) t

noncomputable def ones (Ts : List Ht) (f : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f []) (fun t _ ih f => frc (one t) fun o => ih fun l => f (o :: l)) Ts f

/-- `s + ∑ (row_j)^2`, the digits of the rows have the offset `h` -/
noncomputable def sqs (w m h : Nat) (Ds : List Nat) (f : Nat → Bool) : List Ht → List Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Ht → List Nat → Nat → Bool) (fun _ _ s => f s)
    (fun D _ ih Ts os s => List.rec (motive := fun _ => Bool) false (fun t Ts' _ => List.rec (motive := fun _ => Bool) false (fun o os' _ =>
      frc (ex w m D t) fun X => frc (Nat.mul h o) fun O => frc (Nat.add (Nat.sub X O) (Nat.sub O X)) fun N =>
        frc (Nat.add s (Nat.mul N N)) fun s' => ih Ts' os' s') os) Ts) Ds

/-- A block: width of the digits, factor `2^s`, rows. -/
structure Blk where
  (w s : Nat) (D : List Nat)
/-- The trees of a block, their values at `1`, and the value of the weight. -/
structure Wt where
  (T : List Ht) (o : List Nat) (W : Int)

/-- `Z + ∑ W 2^s ∑ (row)^2` over the blocks -/
noncomputable def blks (f : Int → Bool) (l : List Blk) : List Wt → Int → Bool :=
  List.rec (motive := fun _ => List Wt → Int → Bool) (fun _ Z => f Z)
    (fun b _ ih ws Z => List.rec (motive := fun _ => Bool) false (fun w ws' _ =>
      sqs b.w (Nat.pred (Nat.pow 2 b.w)) (Nat.pow 2 (Nat.pred b.w)) b.D (fun S => frc (Nat.shiftLeft S b.s) fun S =>
        frcZ (Int.add Z (Int.mul w.W (Int.ofNat S))) fun Z' => ih ws' Z') w.T w.o 0) ws) l

/-- lanes with only the top bit: `2^(L-1) ∑_{q<W} 2^(L q)` -/
noncomputable def top (L W : Nat) : Nat := Nat.mul (Nat.pow 2 (Nat.pred L)) (Nat.div (Nat.pred (Nat.pow 2 (Nat.mul L W))) (Nat.pred (Nat.pow 2 L)))
/-- sum of the positive lanes of `D - top` -/
noncomputable def pos (L H D : Nat) (f : Nat → Bool) : Bool :=
  frc (Nat.land D H) fun S => frc (Nat.sub S (Nat.shiftRight S (Nat.pred L))) fun M => frc (Nat.mod (Nat.land D M) (Nat.pred (Nat.pow 2 L))) f
/-- sum of the absolute values of the lanes of `Z` is at most `e` -/
noncomputable def absK (L H : Nat) (Z : Int) (e : Nat) : Bool :=
  frc (Int.toNat (Int.add (Int.ofNat H) Z)) fun a => frc (Int.toNat (Int.sub (Int.ofNat H) Z)) fun b =>
    pos L H a fun p => pos L H b fun n => Nat.ble (Nat.add p n) e

/-- position of the pair `i < j` in the list of windows -/
def pno (i j : Nat) : Nat := Nat.add (Nat.div (Nat.mul i (Nat.sub 41 i)) 2) (Nat.sub (Nat.sub j i) 1)
/-- `2 10^6 t` as a function of the local variable, with the shift `s`; the windows are those of `10^6 (1 + t)` -/
def tZ (p : Nat × Nat) (s : Nat) : Int := Int.sub (Int.ofNat (Nat.add (Nat.add p.1 p.2) (Nat.shiftLeft (Nat.sub p.2 p.1) s))) 2000000

def det3Z (u v w : Int) : Int := 8000000000000000000 + 2 * (u * v * w) - 2000000 * (u * u + v * v + w * w)
def det4Z (a b c d e f : Int) : Int :=
  16000000000000000000000000 - 4000000000000 * (a * a + b * b + c * c + d * d + e * e + f * f)
    + 4000000 * (a * b * d + a * c * e + b * c * f + d * e * f)
    + ((a * f) * (a * f) + (b * e) * (b * e) + (c * d) * (c * d) - 2 * ((a * f) * (c * d) + (a * f) * (b * e) + (b * e) * (c * d)))

/-- A quadruple: labels, eleven blocks, multiplier of the determinant, messages of the four faces, bound of the rest. -/
structure QD where
  (v0 v1 v2 v3 : Nat) (B : List Blk) (qw qs qD M0 M1 M2 M3 e : Nat)
/-- the messages with their faces -/
def QD.m (q : QD) : List (Nat × Nat × Nat × Nat) := [(q.M0, 0, 1, 2), (q.M1, 0, 1, 3), (q.M2, 0, 2, 3), (q.M3, 1, 2, 3)]

def tri {α : Type} (a b c : α) (i : Nat) : α := Nat.rec (motive := fun _ => α) a (fun n _ => Nat.rec (motive := fun _ => α) b (fun _ _ => c) n) i
/-- three different numbers below 4 -/
def ok3 (a b c : Nat) : Bool := and (and (Nat.blt a 4) (and (Nat.blt b 4) (Nat.blt c 4))) (and (not (Nat.beq a b)) (and (not (Nat.beq a c)) (not (Nat.beq b c))))
/-- the digits of the rows are small enough -/
def okB (b : Blk) : Bool := and (Nat.ble 1 b.w) (Nat.ble (Nat.add (Nat.mul 2 b.w) b.s) 78)
/-- the pair of two of four vertices -/
def p4 (a b : Nat) : Nat := List.getD [0, 0, 1, 2, 0, 0, 3, 4, 1, 3, 0, 5, 2, 4, 5, 0] (Nat.add (Nat.mul 4 a) b) 0
def g6 (i : Nat) : Nat := List.getD [6, 271, 973, 1197, 1260, 1401] i 0
def v4 (q : QD) (i : Nat) : Nat := List.getD [q.v0, q.v1, q.v2, q.v3] i 0

/-- `Z - 2^r B^3 ∑ messages` -/
noncomputable def msgs (L r : Nat) (TM : Ht) (f : Int → Bool) : List (Nat × Nat × Nat × Nat) → Int → Bool :=
  List.rec (motive := fun _ => Int → Bool) (fun Z => f Z) (fun x _ ih Z =>
    (fun s : Nat → Nat => and (ok3 x.2.1 x.2.2.1 x.2.2.2)
        (frc (exv s 64 18446744073709551615 x.1 TM) fun X => frc (Nat.mul 9223372036854775808 (onev s TM)) fun O =>
          frcZ (Int.add Z (Int.mul (Int.ofNat (Nat.mul 8000000000000000000 (Nat.pow 2 r))) (Int.sub (Int.ofNat O) (Int.ofNat X)))) ih))
      (tri (Nat.mul L (g6 (p4 x.2.1 x.2.2.1))) (Nat.mul L (g6 (p4 x.2.1 x.2.2.2))) (Nat.mul L (g6 (p4 x.2.2.1 x.2.2.2)))))

/-- Tables of the trees for six variables: rows of degree 3, 2, 1, and the tree of degree 2 for `q`. -/
structure Tb where
  (T3 T2 T1 : List Ht) (q : Ht)

/-- `L`: lanes; `H = top L 8407`; `o3 o2 o1`: values of the trees at 1. -/
noncomputable def quadK (L r : Nat) (Bx : List (Nat × Nat)) (tb : Tb) (TM : Ht) (H : Nat) (o3 o2 o1 : List Nat) (q : QD) : Bool :=
  and (and (and (Nat.blt q.v0 q.v1) (and (Nat.blt q.v1 q.v2) (and (Nat.blt q.v2 q.v3) (Nat.blt q.v3 21))))
    (and (List.all q.B okB) (and (Nat.ble 1 q.qw) (Nat.ble (Nat.add q.qw q.qs) 62))))
  (frcZ (tZ (List.getD Bx (pno q.v0 q.v1) (0, 0)) (Nat.mul L 6)) fun a =>
  frcZ (tZ (List.getD Bx (pno q.v0 q.v2) (0, 0)) (Nat.mul L 271)) fun b =>
  frcZ (tZ (List.getD Bx (pno q.v0 q.v3) (0, 0)) (Nat.mul L 973)) fun c =>
  frcZ (tZ (List.getD Bx (pno q.v1 q.v2) (0, 0)) (Nat.mul L 1197)) fun d =>
  frcZ (tZ (List.getD Bx (pno q.v1 q.v3) (0, 0)) (Nat.mul L 1260)) fun e =>
  frcZ (tZ (List.getD Bx (pno q.v2 q.v3) (0, 0)) (Nat.mul L 1401)) fun f =>
  frcZ (det4Z a b c d e f) fun D4 =>
  frcZ (det3Z a b d) fun m0 => frcZ (det3Z a c e) fun m1 => frcZ (det3Z b c f) fun m2 => frcZ (det3Z d e f) fun m3 =>
  frc (ex q.qw (Nat.pred (Nat.pow 2 q.qw)) q.qD tb.q) fun X => frc (Nat.mul (Nat.pow 2 (Nat.pred q.qw)) (one tb.q)) fun O =>
  frcZ (Int.mul (Int.mul (Int.sub (Int.ofNat X) (Int.ofNat O)) (Int.ofNat (Nat.pow 2 q.qs))) D4) fun Z =>
  (fun bx : Nat → Wt => blks (fun Z => msgs L r TM (fun Z => absK L H Z q.e) q.m Z) q.B
    [⟨tb.T3, o3, 8000000000000000000⟩, bx 6, bx 271, bx 973, bx 1197, bx 1260, bx 1401, ⟨tb.T1, o1, m0⟩, ⟨tb.T1, o1, m1⟩, ⟨tb.T1, o1, m2⟩, ⟨tb.T1, o1, m3⟩] Z)
    (fun g => ⟨tb.T2, o2, Int.mul 8000000000000000000 (Int.sub 1 (Int.ofNat (Nat.pow 2 (Nat.mul 2 (Nat.mul L g)))))⟩))

noncomputable def allQ (l : List QD) (g : QD → Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun q _ ih => and (g q) ih) l
noncomputable def quadsK (L r : Nat) (Bx : List (Nat × Nat)) (tb : Tb) (TM : Ht) (l : List QD) : Bool :=
  frc (top L 8407) fun H => ones tb.T3 fun o3 => ones tb.T2 fun o2 => ones tb.T1 fun o1 => allQ l (quadK L r Bx tb TM H o3 o2 o1)
end T21.Quad.K
