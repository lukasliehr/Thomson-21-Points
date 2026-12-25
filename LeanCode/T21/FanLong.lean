module

public import T21.TwoFour

/-! Checker for the energy certificate of S24c: a long edge `ij` whose quadrilateral is not strictly convex at `i`.
Two marks (`I` with the direction `e` and the orders 0, 1, 2, `J` with the direction `Y_i - t Y_j` and the orders 0, 1) and
planes `n = (S, A, B) / M` through `Y_i`, which contribute `(s - n y) Q(n y)` with `Q ≥ 0`. The position `(t, u, w)` of `Y_j` in the
frame of `Y_i` runs through cells: coordinates in units `1 / 100000`, distances in units `1 / 1000`, contributions in units `1 / 10^9`. -/

@[expose] public section
namespace T21.Long
open T21.Two

/-- Coefficients of the shifts, the factor of the force and the lower bound for a free point, in units `1 / S`. -/
structure Mk where
  b0 : List Int
  b1 : List Int
  b2 : List Int
  c : Int
  mu : Int

/-- The multipliers of `T - u^2`, of `-u (m + j u)`, and the end of the piece. -/
structure Pc where
  k : Int
  j : Int
  m : Int
  y : Int

/-- A plane and the lower function `(α + β M q / 10^6 + γ t) / 10^9` of its product with the mark `J`, `q = n Y_j`. -/
structure Pl where
  cls : Bool
  S : Int
  A : Int
  B : Int
  M : Int
  x0 : Int
  x1 : Int
  α : Int
  β : Int
  γ : Int
  cu0 : List Int
  cu1 : List Int

/-- A cell `w ≤ w_j` with the lower function `(α + β u + γ t) / 10^9` of the pair. -/
structure Ce where
  w : Int
  u0 : Int
  u1 : Int
  α : Int
  β : Int
  γ : Int
  cu : List Int
  pl : List Pl

structure Sl where
  r : Int
  t0 : Int
  t1 : Int
  ce : List Ce

structure Da where
  X : Int
  H : Int
  X2 : Int
  H2 : Int
  R : Int
  S : Int
  m : List Int
  rho : List Int
  I : Mk
  J : Mk
  F0 : List Int
  G0 : List Int
  F1 : List Int
  G1 : List Int
  cutsR : List Int
  cutsQ0 : List Int
  cutsQ1 : List Int
  base : Int

def Da.D₀ (D : Da) : Int := D.R * (D.S * D.S)
def Da.F (D : Da) (c : Bool) : List Int := match c with | true => D.F1 | false => D.F0
def Da.G (D : Da) (c : Bool) : List Int := match c with | true => D.G1 | false => D.G0

/-! ### Linear inequalities on a cell -/

structure Bx where
  t0 : Int
  t1 : Int
  u0 : Int
  u1 : Int
  w0 : Int
  w1 : Int

/-- Lower bound of `2 (10^5 c x + l x^2)` between `x` and `y`: the least Bernstein coefficient. -/
def mn3 (c l x y : Int) : Int :=
  min (200000 * (c * x) + 2 * (l * (x * x))) (min (100000 * (c * (x + y)) + 2 * (l * (x * y))) (200000 * (c * y) + 2 * (l * (y * y))))

def linAt (b : Bx) (c0 c1 c2 c3 l : Int) : Int :=
  20000000000 * (c0 - l) + (mn3 c1 l b.t0 b.t1 + (mn3 c2 l b.u0 b.u1 + mn3 c3 l b.w0 b.w1))

/-- `0 ≤ c0 + c1 t + c2 u + c3 w` for the unit vectors `(t, u, w)` of the box. -/
def linOk (b : Bx) (c0 c1 c2 c3 : Int) : Bool := decide (0 ≤ linAt b c0 c1 c2 c3 (-(c2 * 100000) / (b.u0 + b.u1)))

def boxOk (r0 r1 : Int) (b : Bx) : Bool :=
  decide (0 ≤ b.t0 ∧ b.t0 ≤ b.t1 ∧ 0 < b.u0 ∧ b.u0 < b.u1 ∧ b.w0 ≤ b.w1 ∧ b.w1 ≤ 0) &&
  (decide (2000000 * b.t0 ≤ 100000 * (2000000 - r1 * r1) ∧ 100000 * (2000000 - r0 * r0) ≤ 2000000 * b.t1) &&
  decide (b.u0 * b.u0 + b.t1 * b.t1 + b.w0 * b.w0 ≤ 10000000000 ∧ 10000000000 < b.u1 * b.u1 + b.t0 * b.t0 + b.w1 * b.w1))

/-! ### Planes -/

def gI (D : Da) (p : Pl) (l : Nat) : Int := p.S * (D.F p.cls).getD l 0 - p.M * (D.G p.cls).getD l 0
def cfI (D : Da) (p : Pl) (b : List Int) : List Int := tab 16 fun l => D.rho.getD l 0 * (gI D p l * b.getD l 0)

/-- The plane is valid for all points, and `x^2 = 2 - 2 q` lies between `x0` and `x1`. -/
def validOk (b : Bx) (p : Pl) : Bool :=
  decide (0 < p.M ∧ 0 < p.S ∧ 0 ≤ p.x0 ∧ p.x0 ≤ p.x1 ∧ p.S * p.S + p.A * p.A + p.B * p.B = p.M * p.M ∧ 1000 * p.S ≤ 954 * p.M) &&
  (linOk b p.S (-p.S) (-p.A) (-p.B) &&
  (linOk b (-(p.B * 100000)) (p.B * 100000) (31448 * p.A) (31448 * p.B) &&
  (linOk b (p.B * 100000) (-(p.B * 100000)) (31448 * p.A) (31448 * p.B) &&
  (linOk b (p.M * (2000000 - p.x0 * p.x0)) (-(2000000 * p.S)) (-(2000000 * p.A)) (-(2000000 * p.B)) &&
  linOk b (p.M * (p.x1 * p.x1 - 2000000)) (2000000 * p.S) (2000000 * p.A) (2000000 * p.B)))))

section poly
variable {α : Type} (o : Ops α) (D : Da)

def planeO (p : Pl) (τ : Int) : α :=
  o.add (o.smul (-1000000000000000) (o.add (o.smul (200000 * p.M) (linO o (cfI D p D.J.b0) rad0))
      (o.mul (o.of [200000 * p.S - 2 * (p.M * τ), 0, p.M * τ]) (linO o (cfI D p D.J.b1) rad1))))
    (o.smul (-(4398046511104 * (D.D₀ * (p.M * p.M))))
      (o.of [200000000000 * p.α + 2000000 * (p.γ * τ) + 200000 * (p.β * p.M), 0, -(100000 * (p.β * p.M))]))

structure Tb (β : Type) where
  a0 : β
  a1 : β
  a2 : β
  b1 : β
  b2 : β
  c1 : β
  d2 : β
  d3 : β

def fcI (f g : List Int) : List Int := tab 16 fun l => D.rho.getD l 0 * (f.getD l 0 * g.getD l 0)

def tbO : Tb α where
  a0 := linO o (fcI D D.J.b0 D.I.b0) rad0
  a1 := linO o (fcI D D.J.b0 D.I.b1) rad1
  a2 := linO o (fcI D D.J.b0 D.I.b2) rad2
  b1 := linO o (fcI D D.J.b1 D.I.b0) rad1
  b2 := linO o (fcI D D.J.b1 D.I.b1) rad2
  c1 := linO o (fcI D D.J.b1 D.I.b1) rad1
  d2 := linO o (fcI D D.J.b1 D.I.b2) rad2
  d3 := linO o (fcI D D.J.b1 D.I.b2) rad3

def Tb.map {β : Type} (f : α → β) (T : Tb α) : Tb β := ⟨f T.a0, f T.a1, f T.a2, f T.b1, f T.b2, f T.c1, f T.d2, f T.d3⟩

/-- `16 10^10` times the product of the two marks, `τ = 2 t`, `T = 4 (1 - t^2)`, `u` in units `1 / 100000`. -/
def markO (B : Tb α) (τ T u uu : α) : α :=
  o.add (o.smul 160000000000 B.a0) (o.add (o.smul 1600000 (o.mul u B.a1))
    (o.add (o.smul 4 (o.mul (o.add (o.smul 8 uu) (o.smul (-10000000000) T)) B.a2))
    (o.add (o.smul 40000000000 (o.mul T B.b1)) (o.add (o.smul 400000 (o.mul T (o.mul u B.b2)))
    (o.add (o.smul 40000000000 (o.mul T (o.mul τ B.d2)))
    (o.add (o.mul T (o.mul (o.add (o.smul 8 uu) (o.smul (-10000000000) T)) B.d3))
    (o.add (o.smul (-800000) (o.mul τ (o.mul u B.c1))) (o.smul (-32) (o.mul τ (o.mul uu B.d2))))))))))

/-- `2^42` times `∑ ρ b1^2 P'(1)` for the mark `J`. -/
def jjI : Int := sumI (tab 16 fun l => D.rho.getD l 0 * (D.J.b1.getD l 0 * D.J.b1.getD l 0) * (rad1.getD l []).headD 0)

def pairO (B : Tb α) (a b g : Int) (u : α) : α :=
  o.add (o.smul 1000000000 (o.add (o.of [0, 0, 703687441776640000000000 * D.D₀])
      (o.smul (4398046511104 * (D.R * D.S)) (o.add (o.smul (1600000 * D.I.c) u) (o.of [0, 0, 160000000000 * D.J.c, 0, -(40000000000 * D.J.c)])))))
    (o.mul (o.of [0, 0, 0, -1]) (o.add
      (o.smul 1000000000 (o.add (markO o B (o.of [2, 0, -1]) (o.of [0, 0, 4, 0, -1]) u (o.mul u u))
        (o.smul (20000000000 * jjI D) (o.of [0, 0, 4, 0, -1]))))
      (o.smul (4398046511104 * D.D₀) (o.add (o.of [160000000000 * a + 160000000000 * g, 0, -(80000000000 * g)]) (o.smul (1600000 * b) u)))))
end poly

def plOk (D : Da) (b : Bx) (p : Pl) : Bool :=
  validOk b p && ((posOn D.X D.H 33 (planeO (pk D.X) D p b.t0) 1000 p.x0 p.cu0 && last p.x0 p.cu0 == p.x1) &&
    (posOn D.X D.H 33 (planeO (pk D.X) D p b.t1) 1000 p.x0 p.cu1 && last p.x0 p.cu1 == p.x1))

/-! ### Constants of a cell, rounded down to integers -/

def pw (m : Int) : Nat → Int
  | 0 => 1
  | n + 1 => m * pw m n

/-- `m^length` times the value at `s / m`. -/
def evh (s m : Int) : Poly → Int
  | [] => 0
  | c :: l => c * pw m (l.length + 1) + s * evh s m l

def flr (c : Int) (L : Poly) (s m d : Int) : Int := (1000000000 * (c * evh s m L)) / (d * pw m L.length)

def oneI (D : Da) (p : Pl) : Int :=
  -(19 * gI D p 0 * 1000000000) / (p.M * D.S) + (flr (-1) (lin (cfI D p D.I.b0) leg) p.S p.M (2097152 * (D.D₀ * p.M)) +
    (flr (-p.A) (der (lin (cfI D p D.I.b1) leg)) p.S p.M (2097152 * (D.D₀ * (p.M * p.M))) +
    flr (p.M * p.M - p.S * p.S - 2 * (p.A * p.A)) (der (der (lin (cfI D p D.I.b2) leg))) p.S p.M (2097152 * (D.D₀ * (p.M * (p.M * p.M))))))

def twoI (D : Da) (p p' : Pl) : Int :=
  flr (-1) (lin (tab 16 fun l => D.rho.getD l 0 * (gI D p l * gI D p' l)) leg) (p.S * p'.S + p.A * p'.A + p.B * p'.B) (p.M * p'.M)
    (4194304 * (D.D₀ * (p.M * p'.M)))

def constI (D : Da) (L : List Pl) : Int := sumI (L.map (oneI D)) + sumI (L.map fun p => sumI (L.map (twoI D p)))

/-! ### Cells -/

def Ce.bx (c : Ce) (t0 t1 w1 : Int) : Bx := ⟨t0, t1, c.u0, c.u1, c.w, w1⟩

def ceOk (D : Da) (r0 r1 : Int) (b : Bx) (c : Ce) : Bool :=
  boxOk r0 r1 b && (c.pl.all (plOk D b) &&
  ((posRow D.X D.H 36 1000 r0 c.cu (pairO (up (pk D.X)) D ((tbO (pk D.X) D).map fun x => [x]) c.α c.β c.γ
      [(pk D.X).of [b.u0], (pk D.X).of [b.u1 - b.u0]]) && last r0 c.cu == r1) &&
  linOk b (1000000 * (D.base + constI D c.pl + c.α + sumI (c.pl.map (·.α))))
    (1000000 * (c.γ + sumI (c.pl.map (·.γ))) + sumI (c.pl.map fun p => p.β * p.S))
    (1000000 * c.β + sumI (c.pl.map fun p => p.β * p.A)) (sumI (c.pl.map fun p => p.β * p.B))))

/-- Below the last cell there is no position of `Y_j`. -/
def endOk (t0 t1 w : Int) : Bool :=
  decide (5447600000 * (10000000000 - t0 * t0 - w * w) < (100000 * (100000 - t1) - 31448 * w) * (100000 * (100000 - t1) - 31448 * w))

def cesOk (D : Da) (r0 r1 t0 t1 : Int) : Int → List Ce → Bool
  | w, [] => endOk t0 t1 w
  | w, c :: l => ceOk D r0 r1 (c.bx t0 t1 w) c && cesOk D r0 r1 t0 t1 c.w l

def slOk (D : Da) (r0 : Int) (s : Sl) : Bool :=
  decide (0 ≤ s.r ∧ 0 ≤ s.t0 ∧ s.t1 ≤ 100000 ∧ 2000000 * s.t0 ≤ 100000 * (2000000 - s.r * s.r) ∧ 100000 * (2000000 - r0 * r0) ≤ 2000000 * s.t1) &&
    cesOk D r0 s.r s.t0 s.t1 0 s.ce

def slsOk (D : Da) : Int → List Sl → Bool
  | r, [] => decide (1188 ≤ r)
  | r, s :: l => slOk D r s && slsOk D s.r l

/-! ### Free points -/
section free
variable {α : Type} (o : Ops α) (D : Da)

def frA (M : Mk) (nh k : Int) (z0 z2 : α) : α :=
  o.add (o.of [1759218604441600 * D.S]) (o.mul (o.of [0, 1]) (o.add (o.add (o.smul 400 z0) (o.of [-(1759218604441600 * M.mu)]))
    (o.mul (o.of [0, 0, 4, 0, -1]) (o.add (o.smul (-100) z2) (o.of [-(4398046511104 * (nh * k))])))))
def frB (M : Mk) (m : Int) (z1 : α) : α :=
  o.add (o.of [4398046511104 * M.c]) (o.mul (o.of [0, 0, 0, 1]) (o.add z1 (o.of [4398046511104 * m])))
def frD (k : Int) (z2 : α) : α := o.add (o.smul 2 z2) (o.of [4398046511104 * k])
def frQ (a b d : α) : α :=
  o.add (o.mul (o.of [0, 0, 0, 0, 0, 1]) (o.mul a d)) (o.smul (-100) (o.mul b b))
end free

/-- Pieces of the distance in units `1 / 8000`. A multiplier `m > 0` is allowed up to `near`, where only points with `-√T ≤ u ≤ 0` occur
(`m^2 ≥ j^2 T`). -/
def freeGo (D : Da) (M : Mk) (nh near en : Int) (z0 z1 z2 : PK) : Int → List Pc → Bool
  | x, [] => x == en
  | x, c :: l => decide (0 ≤ c.k ∧ 0 ≤ c.j ∧ 0 ≤ c.m ∧ x < c.y ∧ ((c.m = 0 ∧ c.j = 0) ∨
      (c.y ≤ near ∧ c.j * c.j * (c.y * c.y * (256000000 - c.y * c.y)) ≤ 16384000000000000 * (c.m * c.m)))) &&
      (posOn D.X2 D.H2 27 (frD (pk D.X2) (c.k + c.j) z2) 8000 x [c.y] &&
      (posOn D.X2 D.H2 63 (frQ (pk D.X2) (frA (pk D.X2) D M nh c.k z0 z2) (frB (pk D.X2) M c.m z1) (frD (pk D.X2) (c.k + c.j) z2)) 8000 x [c.y] &&
        freeGo D M nh near en z0 z1 z2 c.y l))

/-- The distances from `a` to `en`. -/
def freeOk (D : Da) (M : Mk) (nh near a en : Int) (l : List Pc) : Bool :=
  freeGo D M nh near en (linO (pk D.X2) (scaleL 1 M.b0) rad0) (linO (pk D.X2) (scaleL 1 M.b1) rad1) (linO (pk D.X2) (scaleL 1 M.b2) rad2) a l

/-! ### Data that do not depend on the cell -/

def qOk (D : Da) (F G : List Int) (cuts : List Int) : Bool :=
  (F.length == 16 && G.length == 16) && ((posOn D.X D.H 17 (linO (pk D.X) F leg) 1000 (-1000) cuts && last (-1000) cuts == 954) &&
    isZero (sub (mul [0, 1] (lin F leg)) (lin G leg)))

/-- `2^42 D₀` times the squares of the constant parts of the marks. -/
def costI (D : Da) : Int :=
  sumI (tab 16 fun l => D.rho.getD l 0 * (4398046511104 * (D.I.b0.getD l 0 * D.I.b0.getD l 0 + D.J.b0.getD l 0 * D.J.b0.getD l 0) +
    (D.I.b1.getD l 0 * D.I.b1.getD l 0 * (rad1.getD l []).headD 0 + 4 * (D.I.b2.getD l 0 * D.I.b2.getD l 0) * (rad2.getD l []).headD 0)))

def baseOk (D : Da) : Bool :=
  (D.X == 2 * D.H && D.X2 == 2 * D.H2) && (decide (0 < D.R ∧ 0 < D.S) && (D.m.length == 16 && (D.rho.getD 0 0 == 0 &&
  ((List.range 16).all (fun l => decide (0 ≤ D.rho.getD l 0 ∧ (l = 0 ∨ (0 ≤ D.m.getD l 0 ∧ D.S * D.R ≤ D.m.getD l 0 * D.rho.getD l 0)))) &&
  ((posOn D.X D.H 33 (residO (pk D.X) D.S D.m) 1000 600 D.cutsR && last 600 D.cutsR == 2000) &&
  (qOk D D.F0 D.G0 D.cutsQ0 && (qOk D D.F1 D.G1 D.cutsQ1 &&
  ((List.range 16).all (fun l => D.J.b2.getD l 0 == 0) &&
  decide (8796093022208000000000 * (D.D₀ * D.base) ≤ 1000000000 * (4398046511104000000000 *
      (D.R * D.S * (361 * D.m.getD 0 0 - 19 * sumI D.m + 38 * (D.I.mu + D.J.mu))) - 1000000000 * costI D - 1474591305024268350259200 * D.D₀))))))))))

end T21.Long
