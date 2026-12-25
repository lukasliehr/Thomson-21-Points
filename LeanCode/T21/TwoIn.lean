module

public import T21.TwoFour

/-! Checker for the certificate of S15: one point inside a 3-cycle, the three corners and the three planes over the edges.
`A = 1000 s` or `1000 t` and `B` run through a box, the third variable is `1 - r^2 / 2`. All functions have the common
unit `1 / K`, `K = 2^42 D₀`. -/

@[expose] public section
namespace T21.Two

/-! ### Expressions -/

inductive Ex where
  | of (p : Poly)
  | A
  | B
  | ser (k : Nat) (c : List Int)
  | plus (x y : Ex)
  | times (x y : Ex)
  | scal (c : Int) (x : Ex)

namespace Ex
def run {α : Type} (o : Ops α) (s : Nat → List Int → α) (a b : α) : Ex → α
  | of p => o.of p
  | A => a
  | B => b
  | ser k c => s k c
  | plus x y => o.add (run o s a b x) (run o s a b y)
  | times x y => o.mul (run o s a b x) (run o s a b y)
  | scal c x => o.smul c (run o s a b x)

/-- A polynomial of one expression, and of two expressions. -/
def pol (x : Ex) : List Int → Ex
  | [] => of []
  | c :: l => plus (of [c]) (times x (pol x l))
def pol2 (x y : Ex) : List (List Int) → Ex
  | [] => of []
  | c :: l => plus (pol y c) (times x (pol2 x y l))
def opp (x : Ex) : Ex := scal (-1) x
def minus (x y : Ex) : Ex := plus x (opp y)
end Ex

def radT : Nat → List Poly
  | 0 => rad0
  | 1 => rad1
  | _ => rad2

def boxOk (X H : Int) (n : Nat) (x₀ : Int) (cuts : List Int) (a a' b b' : Int) (e : Ex) : Bool :=
  posGrid X H n 1000 x₀ cuts (e.run (up (up (pk X))) (fun k c => [[linO (pk X) c (radT k)]])
    [[(pk X).of [a]], [(pk X).of [a' - a]]] [[(pk X).of [b], (pk X).of [b' - b]]])

/-! ### Subdivisions of a box -/

structure InCell where
  x₀ : Int
  cuts : List Int
  m₁ : Int
  m₂ : Int
  cuts' : List Int

inductive Tree where
  | leaf (c : InCell)
  | none
  | sA (m : Int) (l r : Tree)
  | sB (m : Int) (l r : Tree)

/-- `f` holds for all leaves; an empty leaf lies in the part `b < a`. -/
def Tree.ok (f : Int → Int → Int → Int → InCell → Bool) : Tree → Int → Int → Int → Int → Bool
  | .leaf c, a, a', b, b' => f a a' b b' c
  | .none, a, _, _, b' => decide (b' ≤ a)
  | .sA m l r, a, a', b, b' => l.ok f a m b b' && r.ok f m a' b b'
  | .sB m l r, a, a', b, b' => l.ok f a a' b m && r.ok f a a' m b'

/-! ### The certificate -/

/-- `f, g` are the series of a plane in units `1 / T`, `l0` the series of the inner point in units `1 / S`, `zL` its constant
in units `1 / S`. The lower functions have the unit `1 / K`: `psi` of the height of a plane, `psi'` of the product with the
opposite corner, `chi0 + (1000 + B) chi1` for two planes at a common corner, `phi` for two corners, `tau` for the inner point and
a corner, `y ≤ 2 c x` for the cosine `x` of an incidence. -/
structure Inn where
  D : Four
  T : Int
  qP : Int
  q6 : Int
  l0 : List Int
  zL : Int
  f : List Int
  g : List Int
  psi : List Int
  psi' : List Int
  chi0 : List Int
  chi1 : List Int
  phi : Int
  tau : List Int
  c : Int
  y : List (List Int)
  cutsL : List Int
  cutsQ : List Int
  cutsT : List Int

def Inn.K (E : Inn) : Int := 4398046511104 * E.D.D₀
def Inn.W (E : Inn) : Int := 10 * E.D.ph
def Inn.v4 (E : Inn) : Int := 5000 * E.D.ph

namespace Ex
def sR : Ex := of [1000, 0, -500]
def eR : Ex := of [2, 0, -1]
/-- `4 - η^2`. -/
def k4 (η : Ex) : Ex := minus (of [4]) (times η η)
def n6 (b : Ex) : Ex := minus (of [1000000]) (times b b)
end Ex

section exprs
open Ex
variable (E : Inn)

def linE (k : Nat) (h : List Int) (a : Ex) : Ex :=
  minus (times a (ser k (fcof E.D E.f h))) (scal 1000 (ser k (fcof E.D E.g h)))

/-- `-K` times the product of a corner at `b = 1000 t` and a plane of height `a = 1000 s`; `η / 2` is the product of the normal
and the corner. -/
def nPE (a b η : Ex) : Ex :=
  plus (linE E 0 E.D.b0 a) (plus (times (scal E.W (minus (scal 2 a) (times b η))) (linE E 1 E.D.b1 a))
    (times (minus (scal 2 (times (scal E.W (minus (scal 2 a) (times b η))) (scal E.W (minus (scal 2 a) (times b η)))))
      (scal (E.W * E.W) (times (n6 b) (k4 η)))) (linE E 2 E.D.b2 a)))

def hsum (k : Nat) (h : List Int) : Int :=
  sumI (tab 16 fun l => E.D.rho.getD l 0 * (h.getD l 0 * h.getD l 0) * ((radT k).getD l []).headD 0)

/-- `4 K r` times half of the contribution of the inner point and a corner, minus `4 r tau`. -/
def tlE (b : Ex) : Ex :=
  plus (of [2 * E.K + 8 * (4398046511104 * E.D.c * E.v4), 0, -(2 * (4398046511104 * E.D.c * E.v4))])
    (times (of [0, -1]) (plus (scal 2 (plus (ser 0 (fcof E.D E.l0 E.D.b0)) (times (of [0, 0, 4 * E.v4, 0, -E.v4])
        (plus (ser 1 (fcof E.D E.l0 E.D.b1)) (times (of [0, 0, 4 * E.v4, 0, -E.v4]) (ser 2 (fcof E.D E.l0 E.D.b2)))))))
      (plus (of [hsum E 0 E.D.b0]) (plus (scal (4 * (E.v4 * E.v4) * hsum E 1 E.D.b1) (of [0, 0, 4, 0, -1]))
        (plus (scal (64 * (E.v4 * E.v4) * (E.v4 * E.v4) * hsum E 2 E.D.b2) (times (of [0, 0, 4, 0, -1]) (of [0, 0, 4, 0, -1])))
          (scal 4 (pol b E.tau)))))))

def base12 : Int :=
  4398046511104 * (E.qP * (289 * E.D.m.getD 0 0 - 17 * sumI E.D.m) - 335283245 * E.q6 + 34 * (E.D.R * E.D.S * E.zL) + 102 * E.D.mu -
    sumI (fcof E.D E.l0 E.l0))

/-- `12 K` times the share of an incidence of a plane of height `a = 1000 s` and a corner `b = 1000 t`. -/
def gE (a b : Ex) : Ex :=
  minus (plus (of [base12 E + 12 * E.phi - 12 * E.c]) (plus (scal 6 (plus (pol a E.psi) (pol b E.psi')))
      (scal 12 (plus (plus (pol a E.chi0) (times (plus (of [1000]) b) (pol a E.chi1))) (plus (pol b E.tau) (pol2 a b E.y))))))
    (plus (scal 12 (nPE E a b eR)) (plus (scal (102 * (4398046511104 * (E.D.R * E.D.S))) (minus (scal (E.f.getD 0 0) a) (of [1000 * E.g.getD 0 0])))
      (plus (scal (3 * 4398046511104) (minus (scal (sumI (fcof E.D E.f E.f)) (times a a)) (minus (scal (2000 * sumI (fcof E.D E.f E.g)) a)
        (of [1000000 * sumI (fcof E.D E.g E.g)])))) (scal 6 (minus (times a (ser 0 (fcof E.D E.l0 E.f))) (scal 1000 (ser 0 (fcof E.D E.l0 E.g))))))))

/-- `y ≤ 2 c x`, squared. -/
def yE (a b : Ex) : Ex :=
  minus (scal (4 * (E.c * E.c)) (times (times a a) (minus (of [1000]) b)))
    (times (times (pol2 a b E.y) (pol2 a b E.y)) (times (n6 a) (plus (of [1000]) b)))

/-- A plane of height `a` and the opposite corner `b`. -/
def npE (m₁ m₂ : Int) (a b : Ex) : Ex :=
  minus (opp (plus (nPE E a b eR) (plus (pol a E.psi) (pol b E.psi'))))
    (plus (scal m₁ (minus (times (n6 a) (n6 b)) (times (minus (times a b) (scal 500000 eR)) (minus (times a b) (scal 500000 eR)))))
      (scal m₂ (minus (scal 10000 (times (minus (times a b) (scal 500000 eR)) (minus (times a b) (scal 500000 eR)))) (scal 8649 (times (n6 a) (n6 b))))))

def wE (a b : Ex) : Ex := minus (plus (times a a) (times b b)) (times (times a b) eR)

/-- Two planes of heights `a`, `b` at a common corner. -/
def nnE (m₁ : Int) (a b : Ex) : Ex :=
  minus (scal 125 (times (k4 eR) (opp (plus (plus (times (times a b) (ser 0 (fcof E.D E.f E.f)))
      (minus (scal 1000000 (ser 0 (fcof E.D E.g E.g))) (scal 1000 (times (plus a b) (ser 0 (fcof E.D E.f E.g))))))
      (plus (pol a E.chi0) (pol b E.chi0))))))
    (plus (times (plus (pol a E.chi1) (pol b E.chi1)) (wE a b)) (scal m₁ (minus (scal 910000 (k4 eR)) (scal 4 (wE a b)))))
end exprs

/-! ### The checks -/

def Inn.gOk (E : Inn) (a a' _b _b' : Int) (c : InCell) : Bool :=
  (decide (0 ≤ 2000000 - c.x₀ * c.x₀ ∧ (1832000 ≤ 2000000 - c.x₀ * c.x₀ ∨
      2000000000 * (1000 + a') ≤ (2000000 - c.x₀ * c.x₀) * (2000000 - c.x₀ * c.x₀))) &&
    (last c.x₀ c.cuts == 664 && last c.x₀ c.cuts' == 664)) &&
  (boxOk E.D.X E.D.H 36 c.x₀ c.cuts a a' 0 1 (gE E Ex.sR Ex.A) && boxOk E.D.X2 E.D.H2 36 c.x₀ c.cuts' a a' 0 1 (yE E Ex.sR Ex.A))

def Inn.pOk (E : Inn) (a a' b b' : Int) (c : InCell) : Bool :=
  decide (0 ≤ c.m₁ ∧ 0 ≤ c.m₂ ∧ 0 ≤ last c.x₀ c.cuts ∧ 0 ≤ c.x₀ ∧ 0 ≤ 2 * (a * b) - (2000000 - last c.x₀ c.cuts * last c.x₀ c.cuts) ∧
    4 * ((1000000 - a * a) * (1000000 - b * b)) ≤ (2 * (a * b) - (2000000 - last c.x₀ c.cuts * last c.x₀ c.cuts)) *
      (2 * (a * b) - (2000000 - last c.x₀ c.cuts * last c.x₀ c.cuts)) ∧
    10000 * ((2 * (a' * b') - (2000000 - c.x₀ * c.x₀)) * (2 * (a' * b') - (2000000 - c.x₀ * c.x₀))) ≤
      34596 * ((1000000 - a' * a') * (1000000 - b' * b'))) &&
  boxOk E.D.X E.D.H 36 c.x₀ c.cuts a a' b b' (npE E c.m₁ c.m₂ Ex.A Ex.B)

def kLow (a a' b b' u : Int) : Bool :=
  decide (0 ≤ u ∧ u * b' ≤ 2000000 * a ∧ u * a' ≤ 2000000 * b ∧ 91 * u ≤ 200 * (a * b) ∧
    91 * (4000000000000 - u * u) ≤ 100 * (4000000 * (a * a + b * b) - 4 * (a * b) * u))

def kHigh (a a' b b' w : Int) : Bool :=
  decide (1840000 ≤ w) || (decide (0 ≤ w ∧ 2000000 * a' ≤ w * b) || (decide (0 ≤ w ∧ 2000000 * b' ≤ w * a) ||
    decide (a' ≤ 866 ∧ b' ≤ 866 ∧ (8 * (a' * b') - 3 * w) * (8 * (a' * b') - 3 * w) ≤ 64 * ((750000 - a' * a') * (750000 - b' * b')))))

def Inn.nOk (E : Inn) (a a' b b' : Int) (c : InCell) : Bool :=
  decide (0 ≤ c.m₁ ∧ 0 ≤ last c.x₀ c.cuts ∧ 0 ≤ c.x₀) && ((kLow a a' b b' (2000000 - last c.x₀ c.cuts * last c.x₀ c.cuts) &&
    kHigh a a' b b' (2000000 - c.x₀ * c.x₀)) &&
  boxOk E.D.X E.D.H 36 c.x₀ c.cuts a a' b b' (nnE E c.m₁ Ex.A Ex.B))

def Inn.lOk (E : Inn) : Bool := boxOk E.D.X E.D.H 36 600 E.cutsT 0 1 0 1 (tlE E Ex.sR) && decide (1000 ≤ last 600 E.cutsT)

def Inn.cOk (E : Inn) : Bool :=
  cellOk E.D E.D.ph E.D.ph 5000 8200 5000 8200 1 0 600 E.D.pair && decide (1252 ≤ last 600 E.D.pair.cuts ∧
    E.D.pair.β = 0 ∧ E.D.pair.γ = 0 ∧ E.D.pair.σ = 0 ∧ 2 * E.phi ≤ 4398046511104 * E.D.pair.α)

/-- `zL - l0` in units `1 / S`. -/
def Inn.restI (E : Inn) : List Int := tab 16 fun l => if l = 0 then E.zL else -E.l0.getD l 0

def Inn.dataOk (E : Inn) : Bool :=
  (decide (0 < E.T ∧ E.D.S = 1000 * E.T ∧ E.qP * E.D.P = E.D.D₀ ∧ E.q6 * 1000000 = E.D.D₀ ∧ 0 < E.c) && velOk E.D.ph 5000) &&
  ((List.range 16).all (fun l => l == 0 || decide (0 < E.D.m.getD l 0 ∧ E.D.P * E.D.R ≤ E.D.m.getD l 0 * E.D.rho.getD l 0)) &&
  ((E.l0.length == 16 && (E.f.length == 16 && E.g.length == 16)) && (decide (E.l0.getD 0 0 = 0) &&
  ((posOn E.D.X E.D.H 33 (residO (pk E.D.X) E.D.S E.restI) 1000 600 E.cutsL && last 600 E.cutsL == 2000) &&
  ((posOn E.D.X E.D.H 17 (linO (pk E.D.X) E.f leg) 1000 (-1000) E.cutsQ && last (-1000) E.cutsQ == 916) &&
  isZero (sub (mul [0, 1] (lin E.f leg)) (lin E.g leg)))))))

end T21.Two
