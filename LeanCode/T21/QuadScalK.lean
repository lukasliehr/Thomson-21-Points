module

public import T21.QuadK

/-! # Four-point certificates, pair classes: kernel test of one inequality in one variable

`scalK lo hi n low R w`: `low + R(x) ≤ 2^60 n (2 - 2 t)^(-1/2)` for all `x` in `[-1, 1]`, where `10^6 (1 + t)` runs from `lo` to `hi`.
The witness is a number `K` and a list of intervals `(A, H, P)`: centre `A / 2^K`, half width `H / 2^K`, and `P / 2^60` a lower bound of the energy at the
centre. On an interval the energy is replaced by its Taylor polynomial of degree 5 in the squared distance (a lower bound), and the coefficients of the
difference decide. The meaning is proved in `T21/QuadScal.lean`. -/

@[expose] public section
namespace T21.Quad.K

/-- `c + (A + H v) p(v)`, coefficients from the constant one on -/
noncomputable def mA (A H : Int) (p : List Int) : Int → (List Int → Bool) → Bool :=
  List.rec (motive := fun _ => Int → (List Int → Bool) → Bool) (fun c k => k [c])
    (fun a _ ih c k => frcZ (Int.add c (Int.mul A a)) fun x => frcZ (Int.mul H a) fun y => ih y fun l => k (x :: l)) p
/-- `K^(length R)` and `K^(length R) R((A + H v) / K)` -/
noncomputable def shR (A H K : Int) (R : List Int) : (Int → List Int → Bool) → Bool :=
  List.rec (motive := fun _ => (Int → List Int → Bool) → Bool) (fun k => k 1 [])
    (fun r _ ih k => ih fun s l => frcZ (Int.mul s K) fun s => frcZ (Int.mul r s) fun c => mA A H l c fun l => k s l) R
noncomputable def nng (z : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) z
noncomputable def ab (z : Int) : Int := Int.ofNat (Int.natAbs z)
/-- coefficients `f0, …, f6` of a polynomial that is nonnegative on `[-1, 1]` -/
noncomputable def posK (f0 f1 f2 f3 f4 f5 f6 : Int) : Bool :=
  frcZ (Int.sub f0 (ab f1)) fun a => and (nng a) (nng (Int.sub (Int.add a f2) (Int.add (Int.add (ab f3) (ab f4)) (Int.add (ab f5) (ab f6)))))
/-- one interval; `W = hi - lo`, `C = 4000000 - lo - hi`, `K = 2^k` -/
noncomputable def segK (W C n low K : Int) (R : List Int) (A H P : Int) : Bool :=
  frcZ (Int.sub (Int.mul C K) (Int.mul W A)) fun V => frcZ (Int.mul W H) fun B =>
  and (and (nng (Int.sub V 1)) (nng (Int.sub V (Int.mul 2 B)))) (and (nng (Int.sub (Int.mul 1329227995784915872903807060280344576000000 K) (Int.mul (Int.mul P P) V)))
  (shR A H K R fun s l => and (Nat.ble (List.length l) 7)
    (frcZ (Int.mul (Int.mul n P) s) fun N => frcZ (Int.mul V V) fun V2 => frcZ (Int.mul V2 V) fun V3 => frcZ (Int.mul V2 V2) fun V4 => frcZ (Int.mul B B) fun B2 =>
     frcZ (Int.mul B2 B) fun B3 => frcZ (Int.mul B2 B2) fun B4 => frcZ (Int.mul 256 (Int.mul V4 V)) fun D =>
     frcZ (Int.sub (Int.mul N D) (Int.mul D (Int.add (List.getD l 0 0) (Int.mul low s)))) fun f0 =>
     frcZ (Int.sub (Int.mul N (Int.mul 128 (Int.mul V4 B))) (Int.mul D (List.getD l 1 0))) fun f1 =>
     frcZ (Int.sub (Int.mul N (Int.mul 96 (Int.mul V3 B2))) (Int.mul D (List.getD l 2 0))) fun f2 =>
     frcZ (Int.sub (Int.mul N (Int.mul 80 (Int.mul V2 B3))) (Int.mul D (List.getD l 3 0))) fun f3 =>
     frcZ (Int.sub (Int.mul N (Int.mul 70 (Int.mul V B4))) (Int.mul D (List.getD l 4 0))) fun f4 =>
     frcZ (Int.sub (Int.mul N (Int.mul 63 (Int.mul B4 B))) (Int.mul D (List.getD l 5 0))) fun f5 =>
     frcZ (Int.neg (Int.mul D (List.getD l 6 0))) fun f6 => posK f0 f1 f2 f3 f4 f5 f6)))
/-- the intervals cover everything from `b` to `K` -/
noncomputable def segs (W C n low K : Int) (R : List Int) (L : List (Int × Nat × Nat)) : Int → Bool :=
  List.rec (motive := fun _ => Int → Bool) (fun b => nng (Int.sub b K))
    (fun a _ ih b => and (nng (Int.sub b (Int.sub a.1 (Int.ofNat a.2.1)))) (and (segK W C n low K R a.1 (Int.ofNat a.2.1) (Int.ofNat a.2.2))
      (frcZ (Int.add a.1 (Int.ofNat a.2.1)) ih))) L
noncomputable def scalK (lo hi n : Nat) (low : Int) (R : List Int) (w : Nat × List (Int × Nat × Nat)) : Bool :=
  and (and (Nat.blt lo hi) (Nat.blt hi 2000000)) (frc (Nat.sub hi lo) fun W => frc (Nat.sub 4000000 (Nat.add lo hi)) fun C => frc (Nat.pow 2 w.1) fun K =>
    segs (Int.ofNat W) (Int.ofNat C) (Int.ofNat n) low (Int.ofNat K) R w.2 (Int.neg (Int.ofNat K)))
end T21.Quad.K
