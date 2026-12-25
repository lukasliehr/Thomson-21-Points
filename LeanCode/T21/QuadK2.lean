module
public import T21.QuadK

/-! # Kernel arithmetic of the triples and roots of the four-point certificates -/

@[expose] public section
namespace T21.Quad.K
set_option linter.unusedVariables false

noncomputable def frcN (e : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun n _ => f n) (Nat.add e 1)
noncomputable def sumN (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun d ih => Nat.add (f d) ih) n

/-- A column of a factor: number of entries, digits. -/
structure Col where
  (n D : Nat)
/-- A block of a root (one order `k`): width of the digits, factor `2^s`, columns of the labels `j`. -/
structure RB where
  (w s : Nat) (C : List (List Col))
/-- A root: number of images under the group, column of the constant, the blocks of the orders 0 to 3. -/
structure RD where
  (m : Nat) (g : Col) (K0 K1 K2 K3 : RB)

/-- `∑_{i<n} (a_i b_i + (H - h (a_i + b_i)))` for the digits `a_i, b_i` -/
noncomputable def dotP (w m h H A B n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => frcN (Nat.land (Nat.shiftRight A (Nat.mul w i)) m) fun a => frcN (Nat.land (Nat.shiftRight B (Nat.mul w i)) m) fun b =>
    Nat.add (Nat.add (Nat.mul a b) (Nat.sub H (Nat.mul h (Nat.add a b)))) ih) n
/-- `2^90` + scalar product of two columns; `c = H - h^2` -/
noncomputable def dotQ (w m h H c : Nat) (C C' : Col) : Nat :=
  frcN (cond (Nat.ble C.n C'.n) C.n C'.n) fun n => Nat.add (dotP w m h H C.D C'.D n) (Nat.sub 1237940039285380274899124224 (Nat.mul n c))

/-- the polynomial `∑ (C_jd . C_le) x^(d+a) y^(e+a)`, `d, e < nd`, at `x = 2^sx`, `y = 2^sy` -/
noncomputable def blkA (K : RB) (nd a j l sx sy : Nat) (f : Int → Bool) : Bool :=
  frc (Nat.pred (Nat.pow 2 K.w)) fun m => frc (Nat.pow 2 (Nat.pred K.w)) fun h => frc (Nat.pow 2 (Nat.mul 2 K.w)) fun H => frc (Nat.sub H (Nat.mul h h)) fun c =>
  frc (sumN nd fun d => sumN nd fun e => Nat.shiftLeft (dotQ K.w m h H c (List.getD (List.getD K.C j []) d ⟨0, 0⟩) (List.getD (List.getD K.C l []) e ⟨0, 0⟩))
    (Nat.add (Nat.mul sx (Nat.add d a)) (Nat.mul sy (Nat.add e a)))) fun P =>
  frc (Nat.mul 1237940039285380274899124224 (Nat.mul (sumN nd fun d => Nat.pow 2 (Nat.mul sx (Nat.add d a))) (sumN nd fun e => Nat.pow 2 (Nat.mul sy (Nat.add e a))))) fun O =>
  frcZ (Int.sub (Int.ofNat P) (Int.ofNat O)) f

/-- `Z +` message of the root `R` at the labels `j, l`; `u, v, w`: products `r j`, `r l`, `j l` times `2 10^6` -/
noncomputable def rootK (R : RD) (j l sx sy : Nat) (u v w Z : Int) (f : Int → Bool) : Bool :=
  frcZ (Int.sub (Int.mul 2000000 w) (Int.mul u v)) fun h =>
  frcZ (Int.mul (Int.sub 4000000000000 (Int.mul u u)) (Int.sub 4000000000000 (Int.mul v v))) fun r =>
  frcZ (Int.sub (Int.mul 2 (Int.mul h h)) r) fun q2 => frcZ (Int.sub (Int.mul 2 (Int.mul h q2)) (Int.mul r h)) fun q3 =>
  frc (Nat.mul 2 R.m) fun m =>
  blkA R.K0 3 1 j l sx sy fun a => frcZ (Int.add Z (Int.mul (Int.ofNat (Nat.mul m (Nat.mul (Nat.pow 2 (Nat.mul 2 R.K0.s)) 64000000000000000000000000000000000000))) a)) fun Z =>
  blkA R.K1 3 0 j l sx sy fun a => frcZ (Int.mul a h) fun a => frcZ (Int.add Z (Int.mul (Int.ofNat (Nat.mul m (Nat.mul (Nat.pow 2 (Nat.mul 2 R.K1.s)) 16000000000000000000000000))) a)) fun Z =>
  blkA R.K2 2 0 j l sx sy fun a => frcZ (Int.mul a q2) fun a => frcZ (Int.add Z (Int.mul (Int.ofNat (Nat.mul m (Nat.mul (Nat.pow 2 (Nat.mul 2 R.K2.s)) 4000000000000))) a)) fun Z =>
  blkA R.K3 1 0 j l sx sy fun a => frcZ (Int.mul a q3) fun a => frcZ (Int.add Z (Int.mul (Int.ofNat (Nat.mul m (Nat.pow 2 (Nat.mul 2 R.K3.s)))) a)) f

/-- An incoming message: its number, a relabelling of the group, the order of the vertices. -/
structure It where
  (k g a b c : Nat)
/-- A triple `v0 < v1 < v2`: the five blocks, the messages of quadruples and roots, messages of sum zero, the unary polynomials and the constant, the bound of the rest. -/
structure TD where
  (v0 v1 v2 : Nat) (B : List Blk) (Q R : List It) (N : List (Nat × It)) (u e : Nat)
/-- tables of the trees for three variables: rows of degree 3, 2, 1, messages, unary part -/
structure Tc where
  (T3 T2 T1 : List Ht) (M U : Ht)

/-- the relabelling `P` (digits of five bits) at the label `i` -/
def pl (P i : Nat) : Nat := Nat.land (Nat.shiftRight P (Nat.mul 5 i)) 31
def v3 (t : TD) (i : Nat) : Nat := List.getD [t.v0, t.v1, t.v2] i 0
/-- the pair of two of three vertices -/
def p3 (a b : Nat) : Nat := List.getD [0, 0, 1, 0, 0, 2, 1, 2, 0] (Nat.add (Nat.mul 3 a) b) 0
def g3 (i : Nat) : Nat := List.getD [1, 22, 28] i 0
def okS (a b c : Nat) : Bool := and (and (Nat.blt a 3) (and (Nat.blt b 3) (Nat.blt c 3))) (and (not (Nat.beq a b)) (and (not (Nat.beq a c)) (not (Nat.beq b c))))
def qf (f i : Nat) : Nat := List.getD [0, 1, 2, 0, 1, 3, 0, 2, 3, 1, 2, 3] (Nat.add (Nat.mul 3 f) i) 0
def QD.M (q : QD) (f : Nat) : Nat := List.getD [q.M0, q.M1, q.M2, q.M3] f 0

noncomputable def frcQ (q : QD) (f : QD → Bool) : Bool :=
  QD.rec (motive := fun _ => Bool) (fun v0 v1 v2 v3 B qw qs qD M0 M1 M2 M3 e => f ⟨v0, v1, v2, v3, B, qw, qs, qD, M0, M1, M2, M3, e⟩) q
noncomputable def frcR (R : RD) (f : RD → Bool) : Bool := RD.rec (motive := fun _ => Bool) (fun m g K0 K1 K2 K3 => f ⟨m, g, K0, K1, K2, K3⟩) R
/-- the quadruple of the message `k = 4 (64 i + j) + face` -/
def getQ (Qs : List (List QD)) (k : Nat) : QD := List.getD (List.getD Qs (Nat.div k 256) []) (Nat.mod (Nat.div k 4) 64) ⟨0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0⟩
def getR (Rt : List RD) (r : Nat) : RD := List.getD Rt r ⟨0, ⟨0, 0⟩, ⟨1, 0, []⟩, ⟨1, 0, []⟩, ⟨1, 0, []⟩, ⟨1, 0, []⟩⟩

/-- shift of the variable `i` of a message in the order `a, b, c` -/
def sh3 (L a b c : Nat) : Nat → Nat := tri (Nat.mul L (g3 (p3 a b))) (Nat.mul L (g3 (p3 a c))) (Nat.mul L (g3 (p3 b c)))
/-- `Z + 2^16 B^6 (message D)` -/
noncomputable def addM (s : Nat → Nat) (M : Ht) (D : Nat) (Z : Int) (f : Int → Bool) : Bool :=
  frc (exv s 64 18446744073709551615 D M) fun X => frc (Nat.mul 9223372036854775808 (onev s M)) fun O =>
    frcZ (Int.add Z (Int.mul 4194304000000000000000000000000000000000000 (Int.sub (Int.ofNat X) (Int.ofNat O)))) f

noncomputable def qIt (L : Nat) (G : List Nat) (Qs : List (List QD)) (M : Ht) (t : TD) (f : Int → Bool) : List It → Int → Bool :=
  List.rec (motive := fun _ => Int → Bool) (fun Z => f Z) (fun x _ ih Z => frcQ (getQ Qs x.k) fun q => frc (List.getD G x.g 0) fun P =>
    and (and (and (okS x.a x.b x.c) (Nat.blt x.g (List.length G))) (and (Nat.beq (pl P (v3 t x.a)) (v4 q (qf (Nat.mod x.k 4) 0)))
      (and (Nat.beq (pl P (v3 t x.b)) (v4 q (qf (Nat.mod x.k 4) 1))) (Nat.beq (pl P (v3 t x.c)) (v4 q (qf (Nat.mod x.k 4) 2))))))
      (addM (sh3 L x.a x.b x.c) M (q.M (Nat.mod x.k 4)) Z ih))

noncomputable def rIt (L : Nat) (G : List Nat) (Rt : List RD) (t : TD) (T : Nat → Int) (f : Int → Bool) : List It → Int → Bool :=
  List.rec (motive := fun _ => Int → Bool) (fun Z => f Z) (fun x _ ih Z => frc (List.getD G x.g 0) fun P => frc (pl P (v3 t x.a)) fun r => frc (pl P (v3 t x.b)) fun j => frc (pl P (v3 t x.c)) fun l =>
    and (and (and (okS x.a x.b x.c) (Nat.blt x.g (List.length G))) (Nat.beq x.k (Nat.add (Nat.mul 21 (Nat.add (Nat.mul 21 r) j)) l)))
      (frcR (getR Rt r) fun R => rootK R j l (sh3 L x.a x.b x.c 0) (sh3 L x.a x.b x.c 1) (T (p3 x.a x.b)) (T (p3 x.a x.c)) (T (p3 x.b x.c)) Z ih))

/-- messages of sum zero: `N(order) - N` with a relabelling that fixes the triple -/
noncomputable def nIt (L : Nat) (G : List Nat) (M : Ht) (t : TD) (f : Int → Bool) : List (Nat × It) → Int → Bool :=
  List.rec (motive := fun _ => Int → Bool) (fun Z => f Z) (fun x _ ih Z => frc (List.getD G x.2.g 0) fun P =>
    and (and (and (okS x.2.a x.2.b x.2.c) (Nat.blt x.2.g (List.length G))) (and (Nat.beq (pl P (v3 t x.2.a)) t.v0) (and (Nat.beq (pl P (v3 t x.2.b)) t.v1) (Nat.beq (pl P (v3 t x.2.c)) t.v2))))
      (addM (sh3 L x.2.a x.2.b x.2.c) M x.1 Z fun Z1 => addM (sh3 L 0 1 2) M x.1 (Int.neg Z1) fun Z2 => frcZ (Int.neg Z2) ih))

/-- `H = top L 169`; `o3 o2 o1`: values of the trees at 1. -/
noncomputable def tripK (L : Nat) (Bx : List (Nat × Nat)) (G : List Nat) (Qs : List (List QD)) (Rt : List RD) (tb : Tc) (H : Nat) (o3 o2 o1 : List Nat) (t : TD) : Bool :=
  and (and (and (Nat.blt t.v0 t.v1) (and (Nat.blt t.v1 t.v2) (Nat.blt t.v2 21))) (and (List.all t.B okB) (and (Nat.ble (List.length t.Q) 1024) (and (Nat.ble (List.length t.R) 1024) (Nat.ble (List.length t.N) 1024)))))
  (frcZ (tZ (List.getD Bx (pno t.v0 t.v1) (0, 0)) (Nat.mul L 1)) fun x => frcZ (tZ (List.getD Bx (pno t.v0 t.v2) (0, 0)) (Nat.mul L 22)) fun y =>
  frcZ (tZ (List.getD Bx (pno t.v1 t.v2) (0, 0)) (Nat.mul L 28)) fun z => frcZ (Int.mul 8000000000000000000 (det3Z x y z)) fun D3 =>
  addM (sh3 L 0 1 2) tb.U t.u 0 fun Z => frcZ (Int.neg Z) fun Z =>
  qIt L G Qs tb.M t (fun Z => rIt L G Rt t (tri x y z) (fun Z => nIt L G tb.M t (fun Z =>
    (fun bx : Nat → Wt => blks (fun Z => absK L H Z t.e) t.B [⟨tb.T3, o3, 64000000000000000000000000000000000000⟩, bx 1, bx 22, bx 28, ⟨tb.T1, o1, D3⟩] Z)
      (fun g => ⟨tb.T2, o2, Int.mul 64000000000000000000000000000000000000 (Int.sub 1 (Int.ofNat (Nat.pow 2 (Nat.mul 2 (Nat.mul L g)))))⟩)) t.N Z) t.R Z) t.Q Z)

noncomputable def allT (l : List TD) (g : TD → Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun q _ ih => and (g q) ih) l
noncomputable def tripsK (L : Nat) (Bx : List (Nat × Nat)) (G : List Nat) (Qs : List (List QD)) (Rt : List RD) (tb : Tc) (l : List TD) : Bool :=
  frc (top L 169) fun H => ones tb.T3 fun o3 => ones tb.T2 fun o2 => ones tb.T1 fun o1 => allT l (tripK L Bx G Qs Rt tb H o3 o2 o1)
end T21.Quad.K
