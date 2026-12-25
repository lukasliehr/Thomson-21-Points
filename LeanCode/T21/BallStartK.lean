module

public import CAP.Core.Force
public import T21.RefCertK

/-! **The aligned start of a table**: the kernel test (`Init` only). The numbers of a table `x` (unit `2 ^ (-34)`), of its rounded centre `c`, of the
force of the table `f`, of the soft rows and of the gauge rows (all unit `2 ^ (-20)`), and the scalars that bound the roundings.
Meaning: `T21/BallStart.lean`. -/

@[expose] public section
namespace T21.Start
open CAP T21.Ref.Cert

noncomputable def sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (f k)) n
noncomputable def smZ (f : Nat → Int) (n : Nat) : Int := Nat.rec (motive := fun _ => Int) 0 (fun k ih => Int.add ih (f k)) n
noncomputable def al (f : Nat → Bool) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => and (f k) ih) n

/-- A square, and a sum of squares. -/
noncomputable def sqA (z : Int) : Nat := frcN (Int.natAbs z) fun a => Nat.mul a a
noncomputable def ssq (t : Nat → Int) (n : Nat) : Nat := sm (fun r => sqA (t r)) n

/-- Lanes of 22 bits with the offset `2 ^ 21`; coordinates of a table, 37 bits. -/
noncomputable def lz (C r : Nat) : Int := Int.sub (Int.ofNat (slot 22 C r)) 2097152
noncomputable def xr (x r : Nat) : Int := dec 37 37 x r

/-- A soft row, a bound of its norm, a bound of its product with the rounding of the centre. -/
structure Rw where
  s : Nat
  n : Nat
  b : Nat

/-- The data. `m` are the lengths `‖x i - x j‖` rounded up, slot `21 i + j` of 36 bits. -/
structure SD where
  x : Nat
  m : Nat
  c : Nat
  f : Nat
  r0 : Rw
  r1 : Rw
  r2 : Rw
  g0 : Nat
  g1 : Nat
  g2 : Nat
  lo : Nat
  hi : Nat
  rn : Nat
  q : Nat
  lam : Nat
  pen : Nat
  K : Nat
  k : Nat
  e : Nat
  dn : Nat
  phi : Nat
  gam : Int
  G : Nat
  E : Nat
  r : Nat

/-- Bounds of `1 / c` and `1 / c ^ 3`, unit `2 ^ (-40)`. -/
noncomputable def w1 (M : Nat) : Nat := Nat.div 18889465931478580854784 (Nat.add M 2)
noncomputable def w3 (M : Nat) : Nat := Nat.div 5575186299632655785383929568162090376495104 (frcN (Nat.add M 2) fun a => Nat.mul a (Nat.mul a a))
noncomputable def v1 (M : Nat) : Nat := Nat.add (Nat.div 18889465931478580854784 (Nat.sub M 3)) 1
noncomputable def v3 (M : Nat) : Nat := Nat.add (Nat.div 5575186299632655785383929568162090376495104 (frcN (Nat.sub M 3) fun a => Nat.mul a (Nat.mul a a))) 1

noncomputable def dsq (x i j : Nat) : Nat := sm (fun k => sqA (Int.sub (xr x (Nat.add (Nat.mul 3 i) k)) (xr x (Nat.add (Nat.mul 3 j) k)))) 3
noncomputable def lM (m i j : Nat) : Nat := slot 36 m (Nat.add (Nat.mul 21 i) j)

/-- The lengths. -/
noncomputable def pairOk (x m i j : Nat) : Bool :=
  cond (Nat.beq i j) true (frcN (lM m i j) fun M => frcN (dsq x i j) fun D =>
    and (Nat.ble 4 M) (and (Nat.ble (Nat.mul (Nat.sub M 1) (Nat.sub M 1)) D) (Nat.ble D (Nat.mul M M))))

/-- The force of the table, unit `2 ^ (-75)`, coordinate `k` of the point `i`; its error; twice the energy, unit `2 ^ (-40)`. -/
noncomputable def hr (x m i k : Nat) : Int :=
  smZ (fun j => cond (Nat.beq i j) 0 (frcN (lM m i j) fun M =>
    Int.add (Int.mul (Int.ofNat (Nat.mul 2 (w3 M))) (Int.sub (xr x (Nat.add (Nat.mul 3 j) k)) (xr x (Nat.add (Nat.mul 3 i) k))))
      (Int.mul (Int.ofNat (w1 M)) (xr x (Nat.add (Nat.mul 3 i) k))))) 21
noncomputable def er (m i : Nat) : Nat :=
  sm (fun j => cond (Nat.beq i j) 0 (frcN (lM m i j) fun M => frcN (w1 M) fun a => frcN (w3 M) fun b =>
    Nat.add (Nat.add (Nat.mul (Nat.mul 2 (Nat.sub (v3 M) b)) (Nat.add M 2)) (Nat.mul 4 b)) (Nat.add (Nat.mul (Nat.sub (v1 M) a) 17179869184) a))) 21
noncomputable def en (m : Nat) : Nat := sm (fun i => sm (fun j => cond (Nat.beq i j) 0 (w1 (lM m i j))) 21) 21

/-- The coordinates of the rotation generators at the table. -/
noncomputable def gen (x a r : Nat) : Int :=
  cond (Nat.beq (Nat.mod r 3) (Nat.mod (Nat.add a 2) 3)) (xr x (Nat.add (Nat.mul 3 (Nat.div r 3)) (Nat.mod (Nat.add a 1) 3)))
    (cond (Nat.beq (Nat.mod r 3) (Nat.mod (Nat.add a 1) 3)) (Int.neg (xr x (Nat.add (Nat.mul 3 (Nat.div r 3)) (Nat.mod (Nat.add a 2) 3)))) 0)

noncomputable def dl (x c r : Nat) : Int := Int.sub (xr x r) (Int.mul 16384 (lz c r))

/-- A soft row: norm, product with the rounding, the root box. -/
noncomputable def softOk (S : SD) (R : Rw) (a : Nat) : Bool :=
  and (and (Nat.ble (ssq (lz R.s) 63) (Nat.mul R.n R.n)) (Nat.ble (Int.natAbs (smZ (fun r => Int.mul (lz R.s r) (dl S.x S.c r)) 63)) R.b))
    (and (decide (Int.add (Int.mul (Int.sub (Int.ofNat (slot 48 S.lo a)) 140737488355328) 1638400000) (Int.ofNat (Nat.mul R.n (Nat.add 500000 (Nat.mul S.rn 17179869184))))
        ≤ Int.mul (smZ (fun r => Int.mul (lz R.s r) (xr S.x r)) 63) 100000))
      (decide (Int.add (Int.mul (smZ (fun r => Int.mul (lz R.s r) (xr S.x r)) 63) 100000) (Int.ofNat (Nat.mul R.n (Nat.add 500000 (Nat.mul S.rn 17179869184))))
        ≤ Int.mul (Int.sub (Int.ofNat (slot 48 S.hi a)) 140737488355328) 1638400000)))

/-- A gauge row: close to the generator, and its interval. -/
noncomputable def gauOk (S : SD) (g a : Nat) : Bool :=
  and (Nat.ble (ssq (fun r => Int.sub (Int.mul 16384 (lz g r)) (gen S.x a r)) 63) (Nat.mul S.r S.r))
    (and (Nat.ble (Nat.add (slot 48 S.lo (Nat.add 3 a)) (Nat.mul 64 (Nat.add (Nat.mul 5 S.r) 21))) 140737488355328)
      (Nat.ble (Nat.add 140737488355328 (Nat.mul 64 (Nat.add (Nat.mul 5 S.r) 21))) (slot 48 S.hi (Nat.add 3 a))))

/-- The soft rows are those of the packet. -/
noncomputable def rowOk (v s a : Nat) : Bool := al (fun r => decide (dec 37 37 v (Nat.add (Nat.mul 63 a) r) = Int.mul 16384 (lz s r))) 63

/-- The constants: everything over `2 ^ 95 * 10 ^ 7`. -/
noncomputable def scaOk (S : SD) : Bool :=
  and (decide (Int.add (Int.ofNat (Nat.add (Nat.add
      (Nat.mul (Nat.mul S.lam (Nat.add S.dn 5)) (Nat.add (Nat.mul S.rn 439804651110400) (Nat.mul (Nat.add S.dn 5) 1280000000)))
      (Nat.mul (Nat.mul (Nat.mul 400 S.pen) S.rn) (Nat.add (Nat.mul S.r0.n (Nat.add S.r0.b (Nat.mul 5 S.r0.n)))
        (Nat.add (Nat.mul S.r1.n (Nat.add S.r1.b (Nat.mul 5 S.r1.n))) (Nat.mul S.r2.n (Nat.add S.r2.b (Nat.mul 5 S.r2.n)))))))
      (Nat.add (Nat.add (Nat.mul (Nat.mul S.phi S.rn) 1048576) (Nat.mul (Nat.mul S.e S.rn) 917504000))
        166024221295776708708037745000400814080)))
      (Int.mul (Int.add S.gam (Int.ofNat (Nat.mul 5 S.G))) 21990232555520000000)
    ≤ Int.add (Int.mul (Int.sub (Int.ofNat S.K) (Int.ofNat S.k)) 360287970189639680000000) (Int.ofNat (Nat.mul S.E 450359962737049600000000))))
  (Nat.ble (frcN (Nat.add (Nat.mul S.rn 17179869184) (Nat.mul (Nat.add S.dn 5) 100000)) fun a => Nat.mul a a) (Nat.mul S.q 2684354560000000000))

/-- **The test of a table.** `v` are the soft rows of the packet. -/
noncomputable def startK (S : SD) (v : Nat) : Bool :=
  and (and (and (al (fun i => al (pairOk S.x S.m i) 21) 21) (al (fun i => Nat.ble (er S.m i) S.e) 21)) (and (Nat.ble S.E (en S.m))
    (and (Nat.ble (ssq (fun r => Int.sub (Int.mul 175 (hr S.x S.m (Nat.div r 3) (Nat.mod r 3))) (Int.mul 3602879701896396800 (lz S.f r))) 63) (Nat.mul S.phi S.phi))
      (Nat.ble (ssq (dl S.x S.c) 63) (Nat.mul S.dn S.dn)))))
  (and (and (and (softOk S S.r0 0) (and (softOk S S.r1 1) (softOk S S.r2 2))) (and (rowOk v S.r0.s 0) (and (rowOk v S.r1.s 1) (rowOk v S.r2.s 2))))
    (and (and (gauOk S S.g0 0) (and (gauOk S S.g1 1) (gauOk S S.g2 2)))
      (and (and (decide (smZ (fun r => Int.mul (lz S.f r) (dl S.x S.c r)) 63 ≤ S.gam)) (Nat.ble (ssq (lz S.f) 63) (Nat.mul S.G S.G))) (scaOk S))))
end T21.Start
