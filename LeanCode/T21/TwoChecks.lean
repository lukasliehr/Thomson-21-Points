module

public import T21.TwoRadialTable

/-! Checkers with one mark: the cap inequality C06 for the height `t / 1000`. -/

@[expose] public section
namespace T21.Two

/-- `2^42 (S - r H(1 - r^2/2))`. -/
def residO {α : Type} (o : Ops α) (S : Int) (h : List Int) : α :=
  o.add (o.of [4398046511104 * S]) (o.smul (-1) (o.mul (o.of [0, 1]) (linO o h rad0)))

def sumI : List Int → Int
  | [] => 0
  | a :: l => a + sumI l

/-- `rho` bounds the inverses of the weights `h`; shifts at vanishing weights vanish. -/
def payOk (T : Int) : List Int → List Int → List Int → Bool
  | h :: hs, q :: qs, r :: rs =>
    decide (0 ≤ h) && ((decide (T ≤ h * r) || q == 0) && payOk T hs qs rs)
  | [], [], [] => true
  | _, _, _ => false

/-- `∑ rho q^2`. -/
def costI : List Int → List Int → Int
  | r :: rs, q :: qs => r * (q * q) + costI rs qs
  | _, _ => 0

structure CapData where
  t : Int
  X : Int
  H : Int
  S : Int
  R : Int
  h : List Int
  q : List Int
  rho : List Int
  m : Int
  cutsR : List Int
  cutsQ : List Int

def capCheck (D : CapData) : Bool :=
  D.X == 2 * D.H && (decide (0 < D.S) && (decide (0 < D.R) && (D.h.length == 16 && (D.q.length == 15 &&
  (payOk (D.S * D.R) D.h.tail D.q D.rho &&
  (posOn D.X D.H 33 (residO (pk D.X) D.S D.h) 1024 0 D.cutsR && (last 0 D.cutsR == 2048 &&
  (posOn D.X D.H 17 (linO (pk D.X) (-D.m :: D.q) leg) 1000 (-1000) D.cutsQ && (last (-1000) D.cutsQ == D.t &&
  decide (2 * 167641623 * (D.S * D.S * D.R) <
    1000000 * ((441 * D.h.headD 0 - 21 * sumI D.h + 42 * D.m) * (D.S * D.R) - costI D.rho D.q)))))))))))

end T21.Two
