module

public import T21.QuadK2
public import T21.QuadScalK

/-! # Four-point certificates, roots and zonal sums: kernel computation of the unary parts

`rtUK R j p q k`: the unary polynomial of the root `R` at the label `j` in the variable `x` of the window (`2 10^6 t = p + q x`), seven integers in the unit
`2^72 (2 10^6)^6`. `znUK`: the same for a zonal sum. The meaning is proved in `T21/QuadRoot.lean`. -/

@[expose] public section
namespace T21.Quad.K

noncomputable def frcL (l : List Int) : (List Int → Bool) → Bool :=
  List.rec (motive := fun _ => (List Int → Bool) → Bool) (fun k => k []) (fun a _ ih k => frcZ a fun a => ih fun l => k (a :: l)) l
/-- sum of two polynomials -/
noncomputable def adL (l : List Int) : List Int → List Int :=
  List.rec (motive := fun _ => List Int → List Int) (fun m => m)
    (fun a l' ih m => List.rec (motive := fun _ => List Int) (a :: l') (fun b m' _ => Int.add a b :: ih m') m) l
noncomputable def smL (c : Int) (l : List Int) : List Int := List.rec (motive := fun _ => List Int) [] (fun a _ ih => Int.mul c a :: ih) l
/-- `(a + b x + c x^2) l` -/
noncomputable def m3L (a b c : Int) (l : List Int) (k : List Int → Bool) : Bool :=
  frcL (adL (smL a l) (0 :: adL (smL b l) (0 :: smL c l))) k
/-- scalar product of two columns -/
noncomputable def dotI (w : Nat) (C C' : Col) : Int :=
  Int.sub (Int.ofNat (dotQ w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.mul 2 w)) (Nat.sub (Nat.pow 2 (Nat.mul 2 w)) (Nat.mul (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.pred w)))) C C')) 1237940039285380274899124224
noncomputable def clK (K : RB) (j d : Nat) : Col := List.getD (List.getD K.C j []) d ⟨0, 0⟩
/-- `c` times the diagonal polynomial of the degrees below 3 and 2 -/
noncomputable def dg3 (K : RB) (j : Nat) (c : Int) (k : List Int → Bool) : Bool :=
  frcZ (dotI K.w (clK K j 0) (clK K j 0)) fun a => frcZ (dotI K.w (clK K j 0) (clK K j 1)) fun b => frcZ (dotI K.w (clK K j 0) (clK K j 2)) fun d => frcZ (dotI K.w (clK K j 1) (clK K j 1)) fun e =>
  frcZ (dotI K.w (clK K j 1) (clK K j 2)) fun f => frcZ (dotI K.w (clK K j 2) (clK K j 2)) fun g =>
  frcL [Int.mul c a, Int.mul c (Int.mul 2 b), Int.mul c (Int.add (Int.mul 2 d) e), Int.mul c (Int.mul 2 f), Int.mul c g] k
noncomputable def dg2 (K : RB) (j : Nat) (c : Int) (k : List Int → Bool) : Bool :=
  frcL [Int.mul c (dotI K.w (clK K j 0) (clK K j 0)), Int.mul c (Int.mul 2 (dotI K.w (clK K j 0) (clK K j 1))), Int.mul c (dotI K.w (clK K j 1) (clK K j 1))] k
noncomputable def cfK (m s c : Nat) : Int := Int.ofNat (Nat.mul m (Nat.mul (Nat.pow 2 (Nat.mul 2 s)) c))
noncomputable def rtUK (R : RD) (j : Nat) (p q : Int) (k : List Int → Bool) : Bool :=
  frcZ (Int.sub 4000000000000 (Int.mul p p)) fun a => frcZ (Int.neg (Int.mul 2 (Int.mul p q))) fun b => frcZ (Int.neg (Int.mul q q)) fun c =>
  frcL [Int.mul (cfK R.m R.K3.s 1) (dotI R.K3.w (clK R.K3 j 0) (clK R.K3 j 0))] fun l => m3L a b c l fun l =>
  dg2 R.K2 j (cfK R.m R.K2.s 4000000000000) fun l2 => frcL (adL l2 l) fun l => m3L a b c l fun l =>
  dg3 R.K1 j (cfK R.m R.K1.s 16000000000000000000000000) fun l1 => frcL (adL l1 l) fun l => m3L a b c l fun l =>
  dg3 R.K0 j (cfK R.m R.K0.s 64000000000000000000000000000000000000) fun l0 =>
  frcZ (Int.mul 2 (cfK R.m R.K0.s 64000000000000000000000000000000000000)) fun h =>
  frcL (adL [0, Int.mul h (dotI R.K0.w R.g (clK R.K0 j 0)), Int.mul h (dotI R.K0.w R.g (clK R.K0 j 1)), Int.mul h (dotI R.K0.w R.g (clK R.K0 j 2))] (adL (0 :: 0 :: l0) l)) k
/-- the constant of a root -/
noncomputable def rtCK (R : RD) : Int := Int.mul (cfK R.m R.K0.s 64000000000000000000000000000000000000) (dotI R.K0.w R.g R.g)
/-- test of a root, together with `rdOk` -/
noncomputable def rgO (R : RD) : Bool := Nat.ble R.g.n 64

/-- A zonal sum: number of images under the group, order `n`, width of the digits, factor `16 4^s`, one column for each label. -/
structure ZD where
  (m n w s : Nat) (C : List Col)
/-- `16 (2 10^6)^6 P_n(u / (2 10^6))`, coefficients of the powers of `u` -/
noncomputable def zpo (n : Nat) : List Int :=
  List.getD [[], [0, 512000000000000000000000000000000], [-512000000000000000000000000000000000000, 0, 384000000000000000000000000],
    [0, -768000000000000000000000000000000, 0, 320000000000000000000], [384000000000000000000000000000000000000, 0, -960000000000000000000000000, 0, 280000000000000],
    [0, 960000000000000000000000000000000, 0, -1120000000000000000000, 0, 252000000], [-320000000000000000000000000000000000000, 0, 1680000000000000000000000000, 0, -1260000000000000, 0, 231]] n []
noncomputable def zcl (Z : ZD) (j : Nat) : Col := List.getD Z.C j ⟨0, 0⟩
/-- `p` at `A + H x` -/
noncomputable def cmL (A H : Int) (p : List Int) : (List Int → Bool) → Bool :=
  List.rec (motive := fun _ => (List Int → Bool) → Bool) (fun k => k []) (fun a _ ih k => ih fun l => mA A H l a k) p
noncomputable def znUK (Z : ZD) (i j : Nat) (p q : Int) (k : List Int → Bool) : Bool :=
  frcZ (Int.mul (Int.mul 2 (cfK Z.m Z.s 1)) (dotI Z.w (zcl Z i) (zcl Z j))) fun c => cmL p q (zpo Z.n) fun l => frcL (smL c l) k
noncomputable def sumZ (n : Nat) (f : Nat → Int) (k : Int → Bool) : Bool :=
  Nat.rec (motive := fun _ => Int → Bool) (fun z => k z) (fun i ih z => frcZ (Int.add z (f i)) ih) n 0
noncomputable def znCK (Z : ZD) (k : Int → Bool) : Bool :=
  sumZ 21 (fun i => dotI Z.w (zcl Z i) (zcl Z i)) fun z => frcZ (Int.mul (cfK Z.m Z.s 1024000000000000000000000000000000000000) z) k
/-- test of a zonal sum -/
noncomputable def znO (Z : ZD) : Bool := and (and (Nat.ble 1 Z.n) (Nat.ble Z.n 6)) (and (and (Nat.ble 1 Z.w) (Nat.ble Z.w 40)) (List.all Z.C fun x => Nat.ble x.n 64))
end T21.Quad.K
