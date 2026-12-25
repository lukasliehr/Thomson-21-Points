module

public import T21.TwoChecks

/-! Checker for the certificate `Fan.TriData.Cert` (C10): one marked point and the three planes of a 3-cycle.
Heights are given in units `1 / 1000`, the numbers `m, e, z, c, w0, w1, b, μ` in units `1 / S`, `f, g` in units
`1 / T` and `rho` in units `1 / R`. -/

@[expose] public section
namespace T21.Two

def tab (n : Nat) (f : Nat → Int) : List Int := (List.range n).map f

/-- Heights between `w` and `v`. `m0, m1` are lower bounds of the contribution of a plane of the heights `w` and `v`,
`t0, t1` (units `1 / 10000`) belong to a line below `s / √(1 - s^2)`, `α r + β` (units `1 / 1000`) is a line below the
cosine for the far points; near points have the distance at most `r0`, far points at least `r1`. -/
structure TriRow where
  w : Int
  v : Int
  m0 : Int
  m1 : Int
  t0 : Int
  t1 : Int
  k0 : Int
  k1 : Int
  r0 : Int
  r1 : Int
  α : Int
  β : Int
  ka : Int
  kb : Int
  mm : Int
  cO0 : List Int
  cO1 : List Int
  cN0 : List Int
  cN1 : List Int
  cF : List Int
  cL : List Int
  cT : List Int

structure TriDat where
  X : Int
  H : Int
  S : Int
  T : Int
  R : Int
  m : List Int
  e : List Int
  f : List Int
  g : List Int
  rho : List Int
  z : Int
  c : Int
  w0 : Int
  w1 : Int
  b : Int
  rows : List TriRow
  cutsR : List Int
  cutsZ : List Int
  cutsQ : List Int
  cutsX : List (List Int)

/-- `1000 T` times the shift of the degree `l` at the height `a / 1000`. -/
def uI (D : TriDat) (a : Int) (l : Nat) : Int := a * D.f.getD l 0 - 1000 * D.g.getD l 0
def wI (D : TriDat) (a : Int) : Int := 1000 * D.w0 + a * D.w1

/-- `2 R S (1000 T)^2` times the contribution of a plane minus `μ / S`. -/
def oneL (D : TriDat) (a μ : Int) : List Int :=
  tab 16 fun l => if l = 0 then
      (wI D a - 1000 * μ) * (2000 * D.R * (D.T * D.T)) - 54 * uI D a 0 * (D.R * D.S * (1000 * D.T))
        - D.S * sumI (tab 16 fun l => if l = 0 then 0 else D.rho.getD l 0 * (uI D a l * uI D a l))
    else -(2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0)))

def twoL (D : TriDat) (a a' : Int) : List Int :=
  tab 16 fun l => if l = 0 then -((wI D a + wI D a') * (500 * D.R * (D.T * D.T)))
    else -(D.S * (D.rho.getD l 0 * (uI D a l * uI D a' l)))

/-- The negative of the series of the marked point with the constant `c`. -/
def restL (D : TriDat) (c : Int) : List Int := tab 16 fun l => if l = 0 then -c else -D.e.getD l 0

def oneOk (D : TriDat) (a μ v : Int) (cuts : List Int) : Bool :=
  posOn D.X D.H 17 (linO (pk D.X) (oneL D a μ) leg) 1000 (-300) cuts && last (-300) cuts == v

def twoOk (D : TriDat) (a a' lo hi : Int) (cuts : List Int) : Bool :=
  posOn D.X D.H 17 (linO (pk D.X) (twoL D a a') leg) 1000 lo cuts && last lo cuts == hi

def nearO {α : Type} (o : Ops α) (D : TriDat) (μ k : Int) : α :=
  o.add (residO o D.S (restL D (D.b + μ - D.c))) (o.smul (4398046511104 * k) (o.of [0, 0, 1024, 0, 128, 0, 24, 0, 5]))

def nearOk (D : TriDat) (μ t k r0 : Int) (cuts : List Int) : Bool :=
  decide (0 ≤ k ∧ 10240000 * k ≤ D.c * t) && (posOn D.X D.H 33 (nearO (pk D.X) D μ k) 1000 562 cuts && last 562 cuts == r0)

def farO {α : Type} (o : Ops α) (D : TriDat) (μ ka kb : Int) : α :=
  o.add (residO o D.S (restL D (D.b + μ - D.c))) (o.smul 4398046511104 (o.of [0, kb, ka]))

def triRowOk (D : TriDat) (r : TriRow) : Bool :=
  decide (838 ≤ r.w ∧ r.w < r.v ∧ r.v ≤ 960 ∧ 0 ≤ r.t0 ∧ 0 ≤ r.t1) &&
  (oneOk D r.w r.m0 r.v r.cO0 && (oneOk D r.v r.m1 r.v r.cO1 &&
  (nearOk D r.m0 r.t0 r.k0 r.r0 r.cN0 && (nearOk D r.m1 r.t1 r.k1 r.r0 r.cN1 &&
  (decide (0 < r.r0 ∧ 2000000 ≤ r.r0 * r.r0 + 2 * (r.w * r.w)) &&
  (decide (562 ≤ r.r1 ∧ (r.r1 = 562 ∨ r.r1 * r.r1 + 2 * (r.v * r.v) ≤ 2000000)) &&
  (decide (1000 * r.ka ≤ 2 * D.c * r.α ∧ 1000 * r.kb ≤ 2 * D.c * r.β ∧ r.mm ≤ r.m0 ∧ r.mm ≤ r.m1) &&
  (posOn D.X D.H 33 (farO (pk D.X) D r.mm r.ka r.kb) 1000 r.r1 r.cF && (last r.r1 r.cF == 1092 &&
  (posCuts (sub (add [4 * (r.w * r.w - 1000000)] (smul 1000000 [0, 0, 4, 0, -1]))
      (mul (mul [r.β, r.α] [r.β, r.α]) [0, 0, 4, 0, -1])) 1000 r.r1 r.cL && (last r.r1 r.cL == 1092 &&
  (posCuts (sub (smul 100000000 (mul [r.w, r.v - r.w] [r.w, r.v - r.w]))
      (mul (mul [r.t0, r.t1 - r.t0] [r.t0, r.t1 - r.t0]) (sub [1000000] (mul [r.w, r.v - r.w] [r.w, r.v - r.w])))) 64 0 r.cT &&
    last 0 r.cT == 64))))))))))))

def rowChain : Int → List TriRow → Bool
  | a, [] => a == 960
  | a, r :: l => a == r.w && rowChain r.v l

def triCheck (D : TriDat) : Bool :=
  D.X == 2 * D.H && (decide (0 < D.S ∧ 0 < D.T ∧ 0 < D.R ∧ 0 ≤ D.c) &&
  ((D.m.length == 16 && (D.e.length == 16 && (D.f.length == 16 && (D.g.length == 16 && D.rho.length == 16)))) &&
  ((List.range 16).all (fun l => decide (0 ≤ D.rho.getD l 0) && (l == 0 || (decide (0 ≤ D.m.getD l 0) && (decide (D.S * D.R ≤ D.m.getD l 0 * D.rho.getD l 0) ||
      (D.e.getD l 0 == 0 && (D.f.getD l 0 == 0 && D.g.getD l 0 == 0)))))) &&
  ((posOn D.X D.H 33 (residO (pk D.X) D.S D.m) 1000 562 D.cutsR && last 562 D.cutsR == 2000) &&
  ((posOn D.X D.H 33 (residO (pk D.X) D.S (restL D (-D.z))) 1000 562 D.cutsZ && last 562 D.cutsZ == 2000) &&
  ((posOn D.X D.H 17 (linO (pk D.X) D.f leg) 1000 (-1000) D.cutsQ && last (-1000) D.cutsQ == 960) &&
  (isZero (sub (mul [0, 1] (lin D.f leg)) (lin D.g leg)) &&
  ((twoOk D 838 838 400 930 (D.cutsX.getD 0 []) && (twoOk D 838 960 400 930 (D.cutsX.getD 1 []) &&
    (twoOk D 960 960 400 930 (D.cutsX.getD 2 []) && (twoOk D 943 943 930 943 (D.cutsX.getD 3 []) &&
    (twoOk D 943 960 930 943 (D.cutsX.getD 4 []) && twoOk D 960 960 930 943 (D.cutsX.getD 5 [])))))) &&
  (decide (6 * D.b * (D.R * D.S * 1000000) + 2 * 310491543 * (D.R * (D.S * D.S)) ≤
      1000000 * ((729 * D.m.getD 0 0 - 27 * sumI D.m + 48 * D.z) * (D.R * D.S) -
        sumI (tab 16 fun l => if l = 0 then 0 else D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0)))) &&
  (rowChain 838 D.rows && D.rows.all (triRowOk D)))))))))))

end T21.Two
