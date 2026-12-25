module

public import T21.TwoRadialTable
public import T21.TwoGramTable
public import T21.TwoTable

/-! The checker for a marked pair whose product `t` lies in `[a, b] / Dt`. The shifts and the force
coefficient are affine in `t`, and `kap` are the Bernstein coefficients of a polynomial of degree four in
`t`. The free-point inequality is tested in its five Bernstein layers in `t`. -/

@[expose] public section
namespace T21.Two

/-- One degree `l`: weight, bound of its inverse, shifts of order `0, …, 3` at `t = a` and `t = b`. -/
structure PairRow where
  p : Int
  rho : Int
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  b0 : Int
  b1 : Int
  b2 : Int
  b3 : Int

structure PairData where
  S : Int
  R : Int
  p0 : Int
  rows : List PairRow
  cA : Int
  cB : Int
  Dt : Int
  a : Int
  b : Int
  mu : Int
  E : Int
  kap : List Int

structure Quad (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α

section generic
variable {α : Type} (o : Ops α)

/-- The four coefficients of `s^0, s^2, s^4, s^6`, times `8 * 2^42 * S * C0`; `E1/C0, E2/C0, E3/C0` stand for
the powers of `t`, and `Hk` is `2^42 S` times the sum of the shifts of order `k`. -/
def zO (S : Int) (H0 H1 H2 H3 : Poly) (c C0 E1 E2 E3 : Int) : Quad α :=
  match o.of [2, 0, -1], o.of [0, 0, 0, 1], o.of H1, o.of H2, o.of H3 with
  | U, r3, h1, h2, h3 =>
    match o.mul U U, o.add (o.of [8 * C0]) (o.smul (-4 * E1) U) with
    | U2, L1 => match o.add (o.of [4]) (o.smul (-1) U2) with
      | V =>
        ⟨o.add (o.add (o.of [0, 0, 8 * 4398046511104 * S * C0]) (o.smul (c * 4398046511104) L1))
          (o.mul r3 (o.add (o.add (o.smul (8 * C0) (o.of H0)) (o.mul h1 L1))
            (o.add (o.mul h2 (o.add (o.smul (C0 + E2) (o.add (o.of [8]) (o.smul 2 U2))) (o.smul (-16 * E1) U)))
              (o.mul h3 (o.add (o.add (o.of [32 * C0]) (o.smul (-48 * E1) U))
                (o.add (o.add (o.smul (24 * E2) U2) (o.smul (-4 * E3) (o.mul U2 U)))
                  (o.smul (-3) (o.mul V (o.add (o.of [2 * C0 - 2 * E2]) (o.smul (E3 - E1) U)))))))))),
        o.add (o.of [-4 * c * 4398046511104 * C0]) (o.mul r3 (o.add (o.smul (-4 * C0) h1)
          (o.add (o.mul h2 (o.add (o.of [-16 * C0]) (o.smul (8 * E1) U)))
            (o.mul h3 (o.add (o.add (o.of [-48 * C0]) (o.smul (48 * E1) U))
              (o.add (o.smul (-12 * E2) U2) (o.smul (3 * (C0 - E2)) V))))))),
        o.mul r3 (o.add (o.smul (4 * C0) h2) (o.smul 3 (o.mul h3 L1))),
        o.smul (-4 * C0) (o.mul r3 h3)⟩

def qadd (x y : Quad α) (i j : Int) (k : α) : Quad α :=
  ⟨o.add (o.add (o.smul i x.a0) (o.smul j y.a0)) k, o.add (o.smul i x.a1) (o.smul j y.a1),
    o.add (o.smul i x.a2) (o.smul j y.a2), o.add (o.smul i x.a3) (o.smul j y.a3)⟩

/-- `ρ` times the quadratic form of the Gram matrix of degree `l`. -/
def costRow (r : PairRow) (g : GramRow) (xa xb : α) : α :=
  match o.add (o.smul r.a0 xb) (o.smul r.b0 xa), o.add (o.smul r.a1 xb) (o.smul r.b1 xa),
      o.add (o.smul r.a2 xb) (o.smul r.b2 xa), o.add (o.smul r.a3 xb) (o.smul r.b3 xa) with
  | h0, h1, h2, h3 =>
    o.smul r.rho (o.add
      (o.add (o.mul h0 (o.add (o.mul h0 (o.of g.g00)) (o.smul 2 (o.mul h1 (o.of g.g01)))))
        (o.mul h1 (o.add (o.mul h1 (o.of g.g11)) (o.smul 2 (o.mul h2 (o.of g.g12))))))
      (o.add (o.mul h2 (o.add (o.mul h2 (o.of g.g22)) (o.smul 2 (o.mul h0 (o.of g.g02)))))
        (o.mul h3 (o.add (o.mul h3 (o.of g.g33)) (o.smul 2 (o.add (o.mul h0 (o.of g.g03))
          (o.add (o.mul h1 (o.of g.g13)) (o.mul h2 (o.of g.g23)))))))))

def costO (xa xb : α) : List PairRow → List GramRow → α
  | r :: rs, g :: gs => o.add (costRow o r g xa xb) (costO xa xb rs gs)
  | _, _ => o.of []

def sumP : List PairRow → Int
  | [] => 0
  | r :: rs => r.p + sumP rs

def kapO (xa xb : α) (k : List Int) : α :=
  match o.mul xa xa, o.mul xb xb with
  | a2, b2 => o.add (o.add (o.smul (k.getD 0 0) (o.mul b2 b2)) (o.smul (4 * k.getD 1 0) (o.mul xa (o.mul xb b2))))
      (o.add (o.smul (6 * k.getD 2 0) (o.mul a2 b2)) (o.add (o.smul (4 * k.getD 3 0) (o.mul (o.mul xa a2) xb))
        (o.smul (k.getD 4 0) (o.mul a2 a2))))

/-- The scalar inequality in `t`. -/
def scalO (D : PairData) (g : List GramRow) : α :=
  match o.of [-D.a, D.Dt], o.of [D.b, -D.Dt], D.b - D.a, D.mu ^ 3 with
  | xa, xb, L, m3 =>
    o.add (o.add
      (o.smul (D.R * D.S * L ^ 3 * 2097152 * 1000000)
        (o.mul (o.add (o.of [D.S * L]) (o.mul (o.add (o.smul D.cA xb) (o.smul D.cB xa)) (o.of [1, 1])))
          (o.of [D.E * (3 * D.mu ^ 2 - 2 * D.E ^ 2), 2 * D.E ^ 3])))
      (o.of [(19 * (18 * D.p0 - sumP D.rows)) * m3 * D.R * D.S * L ^ 4 * 2097152 * 1000000 -
        2 * 167641623 * m3 * D.R * D.S ^ 2 * L ^ 4 * 2097152]))
      (o.add (o.smul (-(m3 * L ^ 2 * 1000000)) (costO o xa xb D.rows g))
        (o.smul (-(38 * m3 * D.R * D.S * 2097152 * 1000000)) (kapO o xa xb D.kap)))

end generic

/-- Powers of `t` in the four cubic layers. -/
def e1 (Dt a b : Int) : Nat → Int
  | 0 => Dt ^ 2 * (3 * a)
  | 1 => Dt ^ 2 * (2 * a + b)
  | 2 => Dt ^ 2 * (a + 2 * b)
  | _ => Dt ^ 2 * (3 * b)
def e2 (Dt a b : Int) : Nat → Int
  | 0 => Dt * (3 * a ^ 2)
  | 1 => Dt * (a ^ 2 + 2 * a * b)
  | 2 => Dt * (b ^ 2 + 2 * a * b)
  | _ => Dt * (3 * b ^ 2)
def e3 (a b : Int) : Nat → Int
  | 0 => 3 * a ^ 3
  | 1 => 3 * (a ^ 2 * b)
  | 2 => 3 * (a * b ^ 2)
  | _ => 3 * b ^ 3

/-- Coefficients of a packed polynomial, extended to the length `n`. -/
def read (X H : Int) (n : Nat) (a : PK) : Poly × Bool :=
  match unp X H n a.v with
  | (l, ok) => (l, small H a && ok)

def rowOkP (T : Int) (r : PairRow) : Bool :=
  decide (0 ≤ r.p) && (decide (T ≤ r.p * r.rho) || (r.a0 == 0 && (r.a1 == 0 && (r.a2 == 0 && (r.a3 == 0 &&
    (r.b0 == 0 && (r.b1 == 0 && (r.b2 == 0 && r.b3 == 0))))))))

/-- The scalar part of the certificate. -/
def pairScal (X H : Int) (n : Nat) (D : PairData) (cuts : List Int) : Bool :=
  X == 2 * H && (decide (0 < D.S) && (decide (0 < D.R) && (decide (0 < D.Dt) && (decide (D.a < D.b) &&
  (decide (0 < D.mu) && (decide (0 < D.E) && (decide (-D.S ≤ 2 * D.cA) && (decide (-D.S ≤ 2 * D.cB) &&
  (D.rows.length == 15 && (D.rows.all (rowOkP (D.S * D.R)) &&
  (posOn X H n (scalO (pk X) D gramTab) D.Dt D.a cuts && last D.a cuts == D.b)))))))))))

structure Grid where
  X : Int
  H : Int
  Ht : Nat
  M : Nat
  d : Nat
  q1 : Nat
  q2 : Nat
  K : Nat
  v : Nat
  e : Nat
  a1 : Nat
  l1 : List Nat
  a2 : Nat
  l2 : List Nat

/-- The coefficient polynomials of layer `m`. -/
def layer (G : Grid) (D : PairData) (m : Nat) : Quad (Poly × Bool) :=
  match read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.a0) rad0), read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.a1) rad1),
    read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.a2) rad2), read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.a3) rad3),
    read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.b0) rad0), read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.b1) rad1),
    read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.b2) rad2), read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map PairRow.b3) rad3) with
  | A0, A1, A2, A3, B0, B1, B2, B3 =>
    match qadd (pk G.X)
      (zO (pk G.X) D.S A0.1 A1.1 A2.1 A3.1 D.cA (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m))
      (zO (pk G.X) D.S B0.1 B1.1 B2.1 B3.1 D.cB (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)))
      (4 - m) m ((pk G.X).of [0, 0, 0, 16 * 4398046511104 * (3 * D.Dt ^ 3) * D.kap.getD m 0]) with
    | Q => match A0.2 && (A1.2 && (A2.2 && (A3.2 && (B0.2 && (B1.2 && (B2.2 && B3.2)))))) with
      | ok => ⟨match read G.X G.H 34 Q.a0 with | (l, k) => (l, ok && k), read G.X G.H 34 Q.a1, read G.X G.H 34 Q.a2,
          read G.X G.H 34 Q.a3⟩

/-- The free-point inequality in layer `m`. -/
def pairFree (G : Grid) (D : PairData) (m : Nat) : Bool :=
  G.X == 2 * G.H && match layer G D m with
  | Q => (Q.a0.2 && (Q.a1.2 && (Q.a2.2 && Q.a3.2))) &&
    tableOk G.Ht G.M G.d 34 G.q1 G.q2 G.K G.v G.e G.a1 G.l1 G.a2 G.l2 Q.a0.1 Q.a1.1 Q.a2.1 Q.a3.1

end T21.Two
