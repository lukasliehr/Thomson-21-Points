module

public import T21.QuadRootK
public import T21.QuadScalK
public import T21.BallTabK

/-! # Four-point certificates: kernel tests of the pair classes and of the final inequality

All unary terms of a class (triples, roots, zonal sums, balls) are added as one polynomial in the variable of the window, with integer coefficients
in the unit `2^(-120) (2 10^6)^(-6)`; then the coefficients are rounded to the unit `2^(-60)` for `scalK`. -/

@[expose] public section
namespace T21.Quad.K

/-- A class of pairs: representative `i < j`; the pairs `a < b` with the number of a relabelling; the numbers `192 i + 3 j + f` of the edges of the triples; lower bound and witness. -/
structure Cls where
  (i j : Nat) (E : List (Nat × Nat × Nat)) (K : List Nat) (low : Int) (w : Nat × List (Int × Nat × Nat))
/-- A ball: number of the table, order of its points (digits of five bits), multiplier times `2^40`. -/
structure BD where
  (t s L : Nat)

/-- accumulator `+ ∑ f a` -/
noncomputable def sumL {α : Type} (f : α → (List Int → Bool) → Bool) (l : List α) : (List Int → Bool) → List Int → Bool :=
  List.rec (motive := fun _ => (List Int → Bool) → List Int → Bool) (fun k acc => k acc) (fun a _ ih k acc => f a fun m => frcL (adL m acc) (ih k)) l
noncomputable def sumI {α : Type} (f : α → Int) (l : List α) : (Int → Bool) → Int → Bool :=
  List.rec (motive := fun _ => (Int → Bool) → Int → Bool) (fun k z => k z) (fun a _ ih k z => frcZ (Int.add z (f a)) (ih k)) l

def getT (Ts : List (List TD)) (k : Nat) : TD := List.getD (List.getD Ts (Nat.div k 192) []) (Nat.mod (Nat.div k 3) 64) ⟨0, 0, 0, [], [], [], [], 0, 0⟩
/-- the digit `n` of the unary part of a triple -/
def udg (u n : Nat) : Int := Int.sub (Int.ofNat (Nat.land (Nat.shiftRight u (Nat.mul 64 n)) 18446744073709551615)) 9223372036854775808
/-- unary part at the edge `f` -/
noncomputable def uL (u f : Nat) (k : List Int → Bool) : Bool :=
  frcL [0, udg u (Nat.mul 6 f), udg u (Nat.add (Nat.mul 6 f) 1), udg u (Nat.add (Nat.mul 6 f) 2), udg u (Nat.add (Nat.mul 6 f) 3), udg u (Nat.add (Nat.mul 6 f) 4), udg u (Nat.add (Nat.mul 6 f) 5)] k
/-- the ball term of the pair `a, b`: `L B^4 (2^40 (p + q x) - B c)^2` -/
noncomputable def baK (D : BD) (p q : Int) (a b : Nat) (k : List Int → Bool) : Bool :=
  frcZ (Int.sub (Int.mul 1099511627776 p) (Int.mul 2000000 (T21.Glue.tcZ D.t (pl D.s a) (pl D.s b)))) fun u => frcZ (Int.mul 1099511627776 q) fun h =>
  frcZ (Int.ofNat (Nat.mul D.L 16000000000000000000000000)) fun c => frcL [Int.mul c (Int.mul u u), Int.mul c (Int.mul 2 (Int.mul u h)), Int.mul c (Int.mul h h)] k
/-- coefficients in the unit `2^(-60)`, rounded down -/
noncomputable def dvL (l : List Int) : List Int := List.rec (motive := fun _ => List Int) [] (fun a _ ih => Int.ediv a 73786976294838206464000000000000000000000000000000000000 :: ih) l

def eOk (G : List Nat) (c : Cls) (e : Nat × Nat × Nat) : Bool :=
  and (and (Nat.blt e.1 e.2.1) (and (Nat.blt e.2.1 21) (Nat.blt e.2.2 (List.length G)))) ((fun x y => or (and (Nat.beq x e.1) (Nat.beq y e.2.1)) (and (Nat.beq x e.2.1) (Nat.beq y e.1)))
    (pl (List.getD G e.2.2 0) c.i) (pl (List.getD G e.2.2 0) c.j))
/-- the two vertices of the edge `f` of a triple -/
def ed1 (t : TD) (f : Nat) : Nat := v3 t (List.getD [0, 0, 1] f 0)
def ed2 (t : TD) (f : Nat) : Nat := v3 t (List.getD [1, 2, 2] f 0)
def kOk (Ts : List (List TD)) (c : Cls) (k : Nat) : Bool := (fun x y => List.any c.E fun e => and (Nat.beq e.1 x) (Nat.beq e.2.1 y)) (ed1 (getT Ts k) (Nat.mod k 3)) (ed2 (getT Ts k) (Nat.mod k 3))

noncomputable def clsK (Bx : List (Nat × Nat)) (G : List Nat) (Rt : List RD) (Zs : List ZD) (Bs : List BD) (Ts : List (List TD)) (c : Cls) : Bool :=
  and (and (and (Nat.blt c.i c.j) (Nat.blt c.j 21)) (and (List.all c.E (eOk G c)) (List.all c.K (kOk Ts c))))
  (frc (List.getD Bx (pno c.i c.j) (0, 0)).1 fun lo => frc (List.getD Bx (pno c.i c.j) (0, 0)).2 fun hi => frcZ (Int.sub (Int.ofNat (Nat.add lo hi)) 2000000) fun p => frcZ (Int.ofNat (Nat.sub hi lo)) fun q =>
  sumL (fun k => uL (getT Ts k).u (Nat.mod k 3)) c.K (fun A =>
  sumL (fun e => rtUK (getR Rt e.1) e.2.1 p q) c.E (fun D => sumL (fun e => rtUK (getR Rt e.2.1) e.1 p q) c.E (fun D =>
  sumL (fun Z k => sumL (fun e => znUK Z e.1 e.2.1 p q) c.E k []) Zs (fun D =>
  frcL (adL (smL 281474976710656 D) (smL 1180591620717411303424000000000000000000000000000000000000 A)) fun A =>
  sumL (fun b k => sumL (fun e => baK b p q e.1 e.2.1) c.E k []) Bs (fun A => and (Nat.ble (List.length A) 7) (frcL (dvL A) fun R => scalK lo hi (List.length c.E) c.low R c.w)) A) D) D) []) [])
noncomputable def allC (g : Cls → Bool) (l : List Cls) : Bool := List.rec (motive := fun _ => Bool) true (fun q _ ih => and (g q) ih) l

/-! ### Global tests -/
def keysE : List Nat := (List.range 21).flatMap fun b => (List.range b).map fun a => 21 * a + b
def keysT (Ts : List (List TD)) : List Nat := (List.range (List.length Ts)).flatMap fun i => (List.range (List.length (List.getD Ts i []))).flatMap fun j => (List.range 3).map fun f => 192 * i + 3 * j + f
/-- the label `r` has no columns in the root `r` -/
def emK (R : RD) (r : Nat) : Bool := and (List.isEmpty (List.getD R.K0.C r [])) (and (List.isEmpty (List.getD R.K1.C r [])) (and (List.isEmpty (List.getD R.K2.C r [])) (List.isEmpty (List.getD R.K3.C r []))))
/-- sum of the bounds of the quadruples -/
def eQK (Qs : List (List QD)) : Nat := ((List.range (List.length Qs)).map fun i => ((List.range (List.length (List.getD Qs i []))).map fun j => (getQ Qs (256 * i + 4 * j)).e).sum).sum
/-- the final inequality, in the unit `2^(-120) B^(-6) 10^(-8)`; `U = 167.6416224` -/
noncomputable def finK (Qs : List (List QD)) (Rt : List RD) (Zs : List ZD) (Bs : List BD) (Ts : List (List TD)) (Cs : List Cls) : Bool :=
  sumI (fun c => Int.sub c.low 7) Cs (fun sL => sumI (fun b => Int.ofNat (Nat.mul b.L (Nat.mul (T21.Glue.tr b.t) (T21.Glue.tr b.t)))) Bs (fun sB => frc (eQK Qs) fun q =>
  sumI (fun t => Int.ofNat t.e) (List.flatten Ts) (fun sT => sumI (fun r => rtCK (getR Rt r)) (List.range 21) (fun sT => sumI (fun Z => Int.mul (cfK Z.m Z.s 1024000000000000000000000000000000000000) (List.sum ((List.range 21).map fun i => dotI Z.w (zcl Z i) (zcl Z i)))) Zs (fun sT =>
  sumI (fun t => udg t.u 18) (List.flatten Ts) (fun sU =>
    (fun a b => nng (Int.sub (Int.sub b a) 1)) (Int.add (Int.mul 16764162240 (Int.mul 1329227995784915872903807060280344576 64000000000000000000000000000000000000))
      (Int.add (Int.mul (Int.ofNat q) (Int.mul 281474976710656 800000000000000000000000000)) (Int.add (Int.mul sT (Int.mul 281474976710656 100000000)) (Int.mul sU (Int.mul 18446744073709551616 6400000000000000000000000000000000000000000000)))))
      (Int.add (Int.mul sL (Int.mul 1152921504606846976 6400000000000000000000000000000000000000000000)) (Int.mul sB (Int.mul 1208925819614629174706176 64000000000000000000000000000000000000)))) 0) sT) sT) 0) 0) 0
end T21.Quad.K
