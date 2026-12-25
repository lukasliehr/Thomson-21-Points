module

public import T21.TwoTri
public import T21.TwoRad4

/-! Checker for the four-mark certificate of S11. Heights are given in units `1 / 10000`, the factors `p` of the
velocities in units `1 / 10000`, distances in units `1 / 1000`. Every pair of marks is treated on a box of heights:
the pair function is a polynomial in the two heights, its Bernstein coefficients are polynomials in the distance. -/

@[expose] public section
namespace T21.Two

/-! ### Polynomials over a carrier -/
section lift
variable {α : Type} (o : Ops α)

def addF : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => o.add a b :: addF p q

def mulL : List α → List α → List α
  | [], _ => []
  | a :: p, q => addF o (q.map (o.mul a)) (o.of [] :: mulL p q)

def up : Ops (List α) where
  add := addF o
  mul := mulL o
  smul c p := p.map (o.smul c)
  of p := [o.of p]

/-- The coefficients of `(1 + x)^(n - 1) p(x / (1 + x))`, and `(1 + x)^n`, for a list of length `n`. -/
def bern : List α → List α × Poly
  | [] => ([], [1])
  | c :: l =>
    match bern l with
    | (h, w) => (addF o (w.map fun k => o.smul k c) (o.of [] :: h), mul [1, 1] w)
end lift

def posRow (X H : Int) (n : Nat) (d a : Int) (cuts : List Int) (l : List PK) : Bool :=
  match (bern (pk X) l).1 with
  | [] => false
  | c :: k => (c :: k).all fun q => posOn X H n q d a cuts

/-- Positivity for `0 ≤ x, y < 1` and `r` between `a / d` and `last / d`. -/
def posGrid (X H : Int) (n : Nat) (d a : Int) (cuts : List Int) (l : List (List PK)) : Bool :=
  match (bern (up (pk X)) l).1 with
  | [] => false
  | c :: k => (c :: k).all (posRow X H n d a cuts)

/-! ### The inner product of two shifts -/

structure Tabs (β : Type) where
  c0 : β
  c1 : β
  c2 : β
  d1 : β
  d2 : β
  e2 : β
  e3 : β
  f2 : β
  f3 : β
  f4 : β

section cross
variable {β : Type} (o : Ops β)

def crossB (T : Tabs β) (τ T4 U V S n n' u v w x y : β) : β :=
  o.add T.c0 (o.add (o.mul (o.add U V) T.c1) (o.add (o.mul (o.add x y) T.c2) (o.add (o.mul w T.d2)
    (o.add (o.mul (o.smul 2 S) T.d1)
    (o.add (o.mul (o.add (o.smul 8 (o.mul S (o.add U V))) (o.smul 4 (o.mul τ (o.add (o.mul n V) (o.mul n' U))))) T.e2)
    (o.add (o.mul (o.add (o.mul x V) (o.mul y U)) T.e3) (o.add (o.mul (o.mul x y) T.f4)
    (o.add (o.mul (o.add (o.smul 16 (o.mul τ (o.add (o.mul n v) (o.mul n' u))))
      (o.add (o.smul 32 (o.mul w S)) (o.smul (-8) (o.mul τ (o.mul (o.mul n n') T4))))) T.f3)
    (o.mul (o.add (o.smul 16 (o.add (o.mul n v) (o.mul n' u)))
      (o.add (o.smul 32 (o.mul S S)) (o.smul (-1) (o.mul (o.mul n n') (o.add (o.smul 8 T4) (o.of [64])))))) T.f2)))))))))

/-- `τ = 2 t`, `S = s / 2`, `n = |G|^2 / 4`. -/
def crossO (T : Tabs β) (τ U V S n n' : β) : β :=
  match o.add (o.of [4]) (o.smul (-1) (o.mul τ τ)), o.mul U U, o.mul V V with
  | T4, u, v => crossB o T τ T4 U V S n n' u v (o.mul U V) (o.add (o.smul 2 u) (o.smul (-1) (o.mul n T4)))
      (o.add (o.smul 2 v) (o.smul (-1) (o.mul n' T4)))

/-- `2^42 D₀ r^3` times the difference of the pair function and the lower function
`(α + β A + γ B + σ (1000 (M^2 τ - 2 κ A B + 2 M^2 κ') + m₁ (M^2 - A^2) + m₂ (M^2 - B^2))) / D₀`, `M = 10000`. -/
def pairO (T : Tabs β) (c D₀ p q α' β' γ σ κ κ' m₁ m₂ : Int) (A B τ : β) : β :=
  match o.mul A A, o.mul B B, o.mul A B with
  | AA, BB, AB => match o.smul p (o.add (o.smul 2 B) (o.smul (-1) (o.mul A τ))),
      o.smul q (o.add (o.smul 2 A) (o.smul (-1) (o.mul B τ))),
      o.add (o.of [100000000]) (o.smul (-1) AA), o.add (o.of [100000000]) (o.smul (-1) BB) with
    | U, V, n, n' =>
      o.add (o.add (o.smul (4398046511104 * c) (o.add U V)) (o.of [0, 0, 4398046511104 * D₀]))
        (o.mul (o.of [0, 0, 0, -1]) (o.add
          (crossO o T τ U V (o.smul (p * q) (o.add (o.of [200000000]) (o.add (o.smul (-2) (o.add AA BB)) (o.mul AB τ))))
            (o.smul (p * p) n) (o.smul (q * q) n'))
          (o.smul 4398046511104 (o.add (o.of [α']) (o.add (o.smul β' A) (o.add (o.smul γ B) (o.smul σ
            (o.add (o.smul 1000 (o.add (o.smul 100000000 τ) (o.add (o.smul (-2 * κ) AB) (o.of [200000000 * κ']))))
              (o.add (o.smul m₁ n) (o.smul m₂ n'))))))))))
end cross

/-! ### The certificate -/

structure FCell where
  α : Int
  β : Int
  γ : Int
  σ : Int
  m₁ : Int
  m₂ : Int
  cuts : List Int

/-- Obstructions with `x ≤ x / 10^6` have `y ≤ y / 10^6` and heights at least `A / 10^6`, `B / 10^6`. -/
structure FRow where
  x : Int
  y : Int
  A : Int
  B : Int

structure FCase where
  a : Int
  a' : Int
  pa : Int
  b : Int
  pb : Int
  s₁ : FCell
  s₂ : FCell
  z : FCell
  rows : List FRow

structure FPiece where
  k : Int
  y : Int

structure Four where
  X : Int
  H : Int
  X2 : Int
  H2 : Int
  R : Int
  S : Int
  P : Int
  m : List Int
  rho : List Int
  b0 : List Int
  b1 : List Int
  b2 : List Int
  c : Int
  mu : Int
  ph : Int
  pair : FCell
  cutsR : List Int
  free : List FPiece
  cases : List FCase

def Four.D₀ (D : Four) : Int := D.R * (D.S * D.S)

def fcof (D : Four) (f g : List Int) : List Int := tab 16 fun l => D.rho.getD l 0 * (f.getD l 0 * g.getD l 0)

/-- The sums `∑ ρ b b P^(k)`. -/
def tabsO {α : Type} (o : Ops α) (D : Four) : Tabs α where
  c0 := linO o (fcof D D.b0 D.b0) rad0
  c1 := linO o (fcof D D.b0 D.b1) rad1
  c2 := linO o (fcof D D.b0 D.b2) rad2
  d1 := linO o (fcof D D.b1 D.b1) rad1
  d2 := linO o (fcof D D.b1 D.b1) rad2
  e2 := linO o (fcof D D.b1 D.b2) rad2
  e3 := linO o (fcof D D.b1 D.b2) rad3
  f2 := linO o (fcof D D.b2 D.b2) rad2
  f3 := linO o (fcof D D.b2 D.b2) rad3
  f4 := linO o (fcof D D.b2 D.b2) rad4

def Tabs.map {α β : Type} (f : α → β) (T : Tabs α) : Tabs β :=
  ⟨f T.c0, f T.c1, f T.c2, f T.d1, f T.d2, f T.e2, f T.e3, f T.f2, f T.f3, f T.f4⟩

def cellOk (D : Four) (p q a a' b b' κ κ' r₀ : Int) (c : FCell) : Bool :=
  posGrid D.X D.H 34 1000 r₀ c.cuts (pairO (up (up (pk D.X))) ((tabsO (pk D.X) D).map fun x => [[x]]) D.c D.D₀ p q
    c.α c.β c.γ c.σ κ κ' c.m₁ c.m₂ [[(pk D.X).of [a]], [(pk D.X).of [a' - a]]] [[(pk D.X).of [b], (pk D.X).of [b' - b]]]
    [[(pk D.X).of [2, 0, -1]]])

/-- The heights of the pair lie between 0.8601 and 0.9174. -/
def pairOk (D : Four) : Bool :=
  cellOk D D.ph D.ph 8601 8953 8601 8953 2 1 890 D.pair && last 890 D.pair.cuts == 1020

def side1Ok (D : Four) (c : FCase) : Bool :=
  decide (400000000000 - 39690000000 - 400 * (8601 * c.a) * 10 ≤ 100000 * (last 630 c.s₁.cuts * last 630 c.s₁.cuts)) &&
    cellOk D D.ph c.pa 8601 8953 c.a c.a' 1 0 630 c.s₁

def side2Ok (D : Four) (c : FCase) : Bool :=
  decide (400000000000 - 39690000000 - 400 * (8601 * c.b) * 10 ≤ 100000 * (last 630 c.s₂.cuts * last 630 c.s₂.cuts)) &&
    cellOk D D.ph c.pb 8601 8953 c.b 9319 1 0 630 c.s₂

def crossOk (D : Four) (c : FCase) : Bool :=
  decide (0 ≤ c.z.σ ∧ 0 ≤ c.z.m₁ ∧ 0 ≤ c.z.m₂ ∧ 1000000 ≤ c.z.m₁ * c.z.m₂) &&
  (decide (2000 * (100000000 - c.a * c.b) + c.z.m₁ * (100000000 - c.a * c.a) + c.z.m₂ * (100000000 - c.b * c.b) ≤
    100000 * (last 630 c.z.cuts * last 630 c.z.cuts)) && cellOk D c.pa c.pb c.a c.a' c.b 9319 1 0 630 c.z)

def velOk (p a : Int) : Bool := decide (0 < p ∧ 0 ≤ a ∧ p * p * (100000000 - a * a) ≤ 10000000000000000)

def payF (D : Four) (l : Nat) : Bool :=
  decide (0 ≤ D.m.getD l 0) && (decide (0 ≤ D.rho.getD l 0) && (decide (D.P * D.R ≤ D.m.getD l 0 * D.rho.getD l 0) ||
    (D.b0.getD l 0 == 0 && (D.b1.getD l 0 == 0 && D.b2.getD l 0 == 0))))

def baseOk (D : Four) : Bool :=
  (D.X == 2 * D.H && D.X2 == 2 * D.H2) && (decide (0 < D.R ∧ 0 < D.S ∧ 0 < D.P) &&
  (D.m.length == 16 && (D.rho.getD 0 0 == 0 && ((List.range 16).all (payF D) &&
  (velOk D.ph 8601 && ((D.cases.all fun c => velOk c.pa c.a && velOk c.pb c.b) &&
  (posOn D.X D.H 33 (residO (pk D.X) D.P D.m) 1000 630 D.cutsR && last 630 D.cutsR == 2000)))))))

/-! ### The free points -/

def scaleL (c : Int) (l : List Int) : List Int := tab 16 fun i => if i = 0 then 0 else c * l.getD i 0

section free
variable {α : Type} (o : Ops α) (D : Four)

/-- `r^2 (4 - r^2)`, four times `1 - t^2`. -/
def t4O : α := o.of [0, 0, 4, 0, -1]
def freeA (z0 z2 : α) : α :=
  o.add (o.of [17592186044416 * D.D₀]) (o.mul (o.of [0, 1]) (o.add (o.smul (4 * (D.R * D.S)) z0)
    (o.add (o.smul (-(D.R * D.S)) (o.mul (t4O o) z2)) (o.of [-(17592186044416 * D.mu)]))))
def freeB (z1 : α) : α :=
  o.add (o.of [4398046511104 * (200000000 * D.c)]) (o.mul (o.of [0, 0, 0, D.R * D.S]) z1)
def freeD (k : Int) (z2 : α) : α := o.add (o.smul (2 * (D.R * D.S)) z2) (o.of [4398046511104 * k])
def freeQ4 (k : Int) (a b d : α) : α :=
  o.add (o.mul (o.mul (o.of [0, 0, 0, 0, 0, 1]) (o.add a (o.mul (o.of [0, -(4398046511104 * k)]) (t4O o)))) d)
    (o.smul (-1) (o.mul b b))
end free

def freeGo (D : Four) (a b z2 : PK) : Int → List FPiece → Bool
  | x, [] => x == 16000
  | x, c :: l => decide (0 ≤ c.k ∧ x < c.y) && (posOn D.X2 D.H2 27 (freeD (pk D.X2) D c.k z2) 8000 x [c.y] &&
      (posOn D.X2 D.H2 63 (freeQ4 (pk D.X2) c.k a b (freeD (pk D.X2) D c.k z2)) 8000 x [c.y] && freeGo D a b z2 c.y l))

def freeOk (D : Four) : Bool :=
  freeGo D (freeA (pk D.X2) D (linO (pk D.X2) (scaleL 1 D.b0) rad0) (linO (pk D.X2) (scaleL 40000000000000000 D.b2) rad2))
    (freeB (pk D.X2) D (linO (pk D.X2) (scaleL 200000000 D.b1) rad1))
    (linO (pk D.X2) (scaleL 40000000000000000 D.b2) rad2) 5040 D.free

/-! ### The sum of all contributions -/

/-- `2^42 D₀` times the largest cost of a mark. -/
def costF (D : Four) : Int :=
  sumI (tab 16 fun l => D.rho.getD l 0 * (4398046511104 * (D.b0.getD l 0 * D.b0.getD l 0) +
    (40000000000000000 * (D.b1.getD l 0 * D.b1.getD l 0) * (rad1.getD l []).headD 0 +
      4 * (40000000000000000 * 40000000000000000) * (D.b2.getD l 0 * D.b2.getD l 0) * (rad2.getD l []).headD 0)))

/-- `2^43 10^9 P D₀` times the constant part. -/
def baseF (D : Four) : Int :=
  17 * (17 * D.m.getD 0 0 - sumI D.m) * (4398046511104000000000 * D.D₀) + 136 * D.mu * (4398046511104000000000 * D.P) -
    4 * costF D * (1000000000 * D.P) - 335283244800 * (4398046511104 * D.D₀ * D.P)

def rowsOk (D : Four) (c : FCase) : Int → List FRow → Bool
  | x, [] => decide (1720348 * (100 * c.a' - 860174) ≤ 1000000 * x)
  | x, r :: l => decide (x ≤ r.x ∧ 0 < r.y ∧ r.x < 396900) &&
      (decide (1040400 * (r.x * r.x) * (r.y + 260100) < r.y * r.y * (1040400 * 396900 - (396900 + r.x) * (396900 + r.x))) &&
      (decide (r.x * r.x * (2 * r.y + 396900 + r.x) < r.y * r.y * (396900 - r.x)) &&
      (decide (r.A ≤ 100 * c.a ∨ 1720348 * (r.A - 860174) ≤ 1000000 * x) &&
      (decide (1000000 * r.y ≤ 1720348 * (860174 - r.B) ∧ 100 * c.b ≤ r.B) &&
      (decide (0 < 100 * baseF D + 8796093022208000000000 * D.P * (100 * (D.pair.α + 2 * c.s₁.α + 2 * c.s₂.α + c.z.α) +
        (2 * c.s₁.γ + c.z.β) * r.A + (2 * c.s₂.γ + c.z.γ) * r.B)) && rowsOk D c r.x l)))))

def caseChain : Int → List FCase → Bool
  | a, [] => a == 9319
  | a, c :: l => a == c.a && caseChain c.a' l

def totalOk (D : Four) : Bool :=
  caseChain 8601 D.cases && (decide (D.pair.β = 0 ∧ D.pair.γ = 0 ∧ D.pair.m₁ = 0 ∧ D.pair.m₂ = 0) &&
  D.cases.all fun c => decide (0 ≤ c.s₁.γ ∧ 0 ≤ c.s₂.γ ∧ 0 ≤ c.z.β ∧ 0 ≤ c.z.γ ∧ c.s₁.β = 0 ∧ c.s₂.β = 0 ∧
      c.s₁.m₁ = 0 ∧ c.s₁.m₂ = 0 ∧ c.s₂.m₁ = 0 ∧ c.s₂.m₂ = 0) &&
    rowsOk D c 0 c.rows)

end T21.Two
