module

public import T21.TwoPack
public import T21.TwoLegendreTable

/-! Checker for the free-point inequality with a mark in the plane `⟪n, x⟫ = H` at one height `H = h / N`,
`√(1 - H²) = σ / N`. The unknown point has the distance `r` from the mark and the height `z = (ζ - σ r x) / N`.
The inequality is a polynomial inequality in `r` and `x` on the products of the intervals of two lists of cut
points, with a multiplier (linear in `x`) of the unit ball condition on some of the products. All coefficients in
`r` of all rows are kept in one packed number. -/

@[expose] public section
namespace T21.Two

structure Node where
  h : Int
  σ : Int
  N : Int
  ζ : Int
  /-- `λ`, `m` and the loss `q` (for `q / r³`) in units `2^-60`. -/
  lam : Int
  m : Int
  q : Int
  /-- The largest degree. -/
  L : Nat
  /-- The shifts `g l k` in units `2^-60`; first index `k`, then `l = 0, …, L`. -/
  G : List (List Int)
  /-- Bits of the packed polynomials in `r²`. -/
  v0 : Nat
  /-- Bits of the lanes, bits of the weights in `x`. -/
  v : Nat
  vx : Nat
  d : Nat
  rc : Nat
  rl : List Nat
  e : Nat
  xc : Nat
  xl : List Nat
  /-- Units of the multipliers and, for every interval in `x`, `(rows to skip, μ0, μ1)`: the multiplier is linear with values proportional to
  `μ0`, `μ1` at the ends. -/
  E : Nat
  mus : List (List (Nat × Nat × Nat))

/-! ### Polynomials in `y = r x` with packed coefficients in `r²` -/

def yadd (X : Int) : List PK → List PK → List PK
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (pk X).add a b :: yadd X p q

def yscal (X : Int) (c : PK) : List PK → List PK
  | [] => []
  | a :: p => (pk X).mul c a :: yscal X c p

def ysmul (X : Int) (c : Int) : List PK → List PK
  | [] => []
  | a :: p => (pk X).smul c a :: ysmul X c p

def yconv (X : Int) : List Int → List PK → List PK
  | [], _ => []
  | c :: e, u => yadd X (ysmul X c u) ((pk X).of [] :: yconv X e u)

/-- One step of the recurrence of the angular factors. -/
def ystep (X : Int) (D : Node) (u v : List PK) : List PK :=
  yadd X (yadd X (yscal X ((pk X).of [4 * (D.N ^ 2 - D.h * D.ζ), -2 * D.N ^ 2]) v)
      ((pk X).of [] :: ysmul X (4 * D.h * D.σ) v))
    (yadd X (ysmul X (-4 * D.σ ^ 2 * (D.N ^ 2 - D.ζ ^ 2)) u)
      ((pk X).of [] :: yadd X (ysmul X (-8 * D.σ ^ 3 * D.ζ) u) ((pk X).of [] :: ysmul X (4 * D.σ ^ 4) u)))

/-- The combinations of the derivatives of the Legendre polynomials, one for each order. -/
def mixP : List (List Int) → List Poly → List Poly
  | [], _ => []
  | g :: gs, ds => lin g ds :: mixP gs (ds.map der)

/-- The polynomial of order `k` has `n - k` coefficients. -/
def lensOK : Nat → List Poly → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, p :: l => Nat.beq p.length (n + 1) && lensOK n l

/-- The sum over the orders. -/
def ysum (X : Int) (D : Node) : List Poly → List PK → List PK → List PK
  | [], _, _ => []
  | p :: ps, u, v =>
    yadd X (yconv X (smul ((2 * D.σ) ^ ps.length) (hom [D.ζ, -D.σ] [D.N] p).1) u) (ysum X D ps v (ystep X D u v))

/-- The coefficients of `y^b` as polynomials in `r²`. -/
def shiftQ (D : Node) (ps : List Poly) : List PK :=
  ysum (2 * 2 ^ D.v0) D ps [(pk (2 * 2 ^ D.v0)).of [1]]
    [(pk (2 * 2 ^ D.v0)).of [2 * (D.N ^ 2 - D.h * D.ζ), -D.N ^ 2], (pk (2 * 2 ^ D.v0)).of [2 * D.h * D.σ]]

/-- `s(r²)`. -/
def dbl : Poly → Poly
  | [] => []
  | [a] => [a]
  | a :: b :: p => a :: 0 :: dbl (b :: p)

def zeros (k : Nat) (p : Poly) : Poly :=
  match k with
  | 0 => p
  | k + 1 => 0 :: zeros k p

/-- The polynomials `r^(3+b) s_b(r²)`; `s_b` has at most `n` coefficients, one less in every step. -/
def upQ (X H : Int) : Nat → Nat → List PK → List Poly × Bool
  | _, _, [] => ([], true)
  | 0, b, a :: l => ([], small H a && ((unp X H 0 a.v).2 && (upQ X H 0 (b + 1) l).2))
  | n + 1, b, a :: l =>
    match unp X H (n + 1) a.v, upQ X H n (b + 1) l with
    | (s, k), (t, k') => (zeros (3 + b) (dbl s) :: t, small H a && (k && k'))

def addHead (a b : Poly) : List Poly → List Poly
  | [] => [a, b]
  | [p] => [add a p, b]
  | p :: q :: l => add a p :: add b q :: l

/-- The common factor `2^20 N^L (2σ)^K`, where `K + 1` is the number of orders. -/
def unitQ (D : Node) (K : Nat) : Int := 1048576 * D.N ^ D.L * (2 * D.σ) ^ K

/-- The coefficients of `x^b` of the free-point function times `r³`. -/
def freeQ (D : Node) : List Poly × Bool :=
  match mixP D.G (leg.take (D.L + 1)) with
  | ps => match upQ (2 * 2 ^ D.v0) (2 ^ D.v0) (D.L + 1) 0 (shiftQ D ps), unitQ D (ps.length - 1) with
    | (l, ok), c => (addHead [2 * c * D.lam * (D.ζ - D.h) - 2 * c * D.N * D.q, 0, 2 * c * D.N * 1152921504606846976 + c * D.h * D.lam, -(2 * c * D.N * D.m)]
        [0, -(2 * c * D.σ * D.lam)] l, ok && (lensOK (D.L + 1) ps && Nat.blt 0 ps.length))

/-- The unit ball condition times `(2σN)²`. -/
def ballQ (D : Node) : Poly × Poly × Poly :=
  match 2 * (D.N ^ 2 - D.h * D.ζ) with
  | P => ([4 * D.σ ^ 2 * (D.N ^ 2 - D.ζ ^ 2) - P ^ 2, 0, 2 * P * D.N ^ 2, 0, -D.N ^ 4],
      [0, 8 * D.σ ^ 3 * D.ζ - 4 * D.h * D.σ * P, 0, 4 * D.h * D.σ * D.N ^ 2],
      [0, 0, -4 * D.σ ^ 2 * D.N ^ 2])

/-! ### Rows -/

/-- `A^a D^(n-a)`; the list contains `D^n, …, 1`. -/
def rowW (X : Int) (A : PK) : List PK → PK → List PK
  | [], _ => []
  | D :: ds, p => (pk X).mul p D :: rowW X A ds ((pk X).mul p A)

def powD (X : Int) (D : PK) : Nat → List PK
  | 0 => [(pk X).of [1]]
  | n + 1 => match powD X D n with
    | [] => []
    | p :: l => (pk X).mul D p :: p :: l

def dotP (X : Int) : Poly → List PK → PK
  | c :: q, w :: ws => (pk X).add ((pk X).smul c w) (dotP X q ws)
  | _, _ => (pk X).of []

/-- Multiplication with `M = X^k`. -/
def shf (M : Int) (a : PK) : PK := ⟨M * a.v, a.b⟩

def zipShift (X M : Int) : List PK → List PK → List PK
  | w :: ws, s :: ss => (pk X).add w (shf M s) :: zipShift X M ws ss
  | ws, [] => ws
  | [], _ => []

/-- The rows between consecutive cut points. -/
def rowTab (X : Int) (dp : List PK) : Nat → List Nat → List (List PK)
  | _, [] => []
  | a, b :: l => rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1]) :: rowTab X dp b l

def allRows (X M : Int) : List (List PK) → List PK
  | [] => []
  | w :: l => zipShift X M w (allRows X M l)

structure Ball where
  g0 : PK
  g1 : PK
  g2 : PK

/-- The ball condition in the lanes of each row; `P` is the shift of the row. -/
def ballTab (X M : Int) (g : Poly × Poly × Poly) : Int → List (List PK) → List Ball
  | _, [] => []
  | P, w :: l => ⟨shf P (dotP X g.1 w), shf P (dotP X g.2.1 w), shf P (dotP X g.2.2 w)⟩ :: ballTab X M g (P * M) l

/-- The multipliers `μ0 (b - e x) + μ1 (e x - a)` of the interval `[a/e, b/e]`, with a minus sign. -/
def cellM (X : Int) (a b e : Nat) : List Ball → List (Nat × Nat × Nat) → List PK
  | _, [] => [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | t, (s, u, w) :: l =>
    match t.drop s, Int.subNatNat (w * a) (u * b), Int.subNatNat (u * e) (w * e) with
    | [], _, _ => []
    | g :: t', c, c' => yadd X [(pk X).smul c g.g0, (pk X).add ((pk X).smul c g.g1) ((pk X).smul c' g.g0),
        (pk X).add ((pk X).smul c g.g2) ((pk X).smul c' g.g1), (pk X).smul c' g.g2] (cellM X a b e t' l)

/-! ### The test -/

def dig1 (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, t => t % B :: dig1 B n (t / B)

/-- The coefficients of `(x0 + x1 τ)^b (e (1 + τ))^(m-b)` for `b = 0, …`. -/
def cellW (B n A D : Nat) : Nat → Nat → List (List Nat)
  | 0, b => [dig1 B n (A ^ b)]
  | m + 1, b => dig1 B n (A ^ b * D ^ (m + 1)) :: cellW B n A D m (b + 1)

def headL : List Nat → Nat
  | [] => 0
  | a :: _ => a
def tailL : List Nat → List Nat
  | [] => []
  | _ :: l => l

def dotH (X : Int) : List (List Nat) → List PK → PK
  | w :: ws, u :: us => (pk X).add ((pk X).smul (Int.ofNat (headL w)) u) (dotH X ws us)
  | _, _ => ⟨0, 0⟩

/-- All lanes are nonnegative; `Z` contains the number `H` in every lane. -/
def lanesOK (H Z : Nat) (a : PK) : Bool :=
  Nat.blt a.b H && match (a.v + Int.ofNat Z).toNat with
    | t => Nat.beq (Nat.land t Z) Z

def cellTest (X : Int) (H Z : Nat) (U : List PK) : Nat → List (List Nat) → Bool
  | 0, _ => true
  | j + 1, W => lanesOK H Z (dotH X W U) && cellTest X H Z U j (W.map tailL)

/-- The numbers with `H` added in every lane, as naturals, and the bounds; `false` if one of them is negative. -/
def toN (Z : Nat) : List PK → List (Nat × Nat) × Bool
  | [] => ([], true)
  | a :: l => match a.v + Int.ofNat Z, toN Z l with
    | .ofNat n, (t, ok) => ((n, a.b) :: t, ok)
    | .negSucc _, _ => ([], false)

def dotN : List (List Nat) → List (Nat × Nat) → Nat
  | w :: ws, u :: us => headL w * u.1 + dotN ws us
  | _, _ => 0
def dotB : List (List Nat) → List (Nat × Nat) → Nat
  | w :: ws, u :: us => headL w * u.2 + dotB ws us
  | _, _ => 0
def sumH : List (List Nat) → List (Nat × Nat) → Nat
  | w :: ws, _ :: us => headL w + sumH ws us
  | _, _ => 0

/-- The same test as `cellTest` with operations on naturals only. -/
def cellN (H Z : Nat) (U : List (Nat × Nat)) : Nat → List (List Nat) → Bool
  | 0, _ => true
  | j + 1, W => (Nat.blt (dotB W U) H && match dotN W U + Z - sumH W U * Z with
      | t => Nat.beq (Nat.land t Z) Z) && cellN H Z U j (W.map tailL)

def cellT (H Z : Nat) (U : List PK) (J : Nat) (W : List (List Nat)) : Bool :=
  match toN Z U with
  | (P, ok) => ok && cellN H Z P J W

def cellsOK (X : Int) (H Z : Nat) (U : List PK) (T : List Ball) (B m e : Nat) :
    Nat → List Nat → List (List (Nat × Nat × Nat)) → Bool
  | _, [], _ => true
  | a, b :: l, mu =>
    Nat.blt a b && (Nat.blt ((a + b + 2 * e) ^ m) B &&
      (cellT H Z (yadd X U (match mu with | [] => [] | s :: _ => cellM X a b e T s)) (m + 1)
        (cellW B (m + 1) (a + b * B) (e + e * B) m 0) &&
      cellsOK X H Z U T B m e b l (match mu with | [] => [] | _ :: t => t)))

/-- The last cut point. -/
def lastN (a : Nat) : List Nat → Nat
  | [] => a
  | b :: l => lastN b l

def scaleP (E : Nat) (g : Poly × Poly × Poly) : Poly × Poly × Poly :=
  (smul (Int.ofNat E) g.1, smul (Int.ofNat E) g.2.1, smul (Int.ofNat E) g.2.2)

def lenOK (n : Nat) : List Poly → Bool
  | [] => true
  | p :: l => Nat.ble p.length n && lenOK n l

/-- Nonnegativity of `∑ x^b Q_b(r)` for `rc / d ≤ r < last / d`, `xc / e ≤ x < last / e` where the quadratic
polynomial `g` in `x` is nonnegative. -/
def boxesOK (v vx n1 L d rc : Nat) (rl : List Nat) (e xc : Nat) (xl : List Nat) (mus : List (List (Nat × Nat × Nat)))
    (Q : List Poly) (g : Poly × Poly × Poly) : Bool :=
  match (2 ^ v : Nat), (2 * 2 ^ v : Int) with
  | H, X =>
    match rowTab X (powD X ((pk X).of [Int.ofNat d, Int.ofNat d]) (n1 - 1)) rc rl with
    | R => match allRows X (X ^ n1) R with
      | W => lenOK n1 Q && (lenOK n1 [g.1, g.2.1, g.2.2] && (Nat.ble Q.length (L + 1) && (Nat.ble 3 L &&
        cellsOK X H (H * (((2 * H) ^ (n1 * rl.length) - 1) / (2 * H - 1))) (Q.map fun q => dotP X q W)
          (ballTab X (X ^ n1) g 1 R) (2 * 2 ^ vx) L e xc xl mus)))

/-- The conditions for the numbers of the node and for the ranges. -/
def geoOK (D : Node) : Bool :=
  decide (D.h ^ 2 + D.σ ^ 2 = D.N ^ 2) && (decide (0 < D.σ) && (decide (0 < D.N) && (decide (0 ≤ D.h) && (decide (D.h ≤ D.ζ) &&
    (Nat.blt 0 D.d && (Nat.blt 0 D.e && (Nat.blt 0 D.rc && (Nat.beq D.xc 0 && (Nat.blt D.L 22 &&
    (Nat.blt (2 * D.d) (lastN D.rc D.rl) &&
    (decide ((D.e : Int) * ((D.ζ - D.h) * D.d + D.N * D.rc) < lastN D.xc D.xl * (D.σ * D.rc)) &&
    match D.G with
    | (g :: _) :: _ => decide (g = 0)
    | _ => false)))))))))))

/-- The test for the intervals of `x` given by `xc`, `xl`. The number of coefficients in `r` is `2 L + 4`. -/
def partOK (D : Node) (xc : Nat) (xl : List Nat) (mus : List (List (Nat × Nat × Nat))) : Bool :=
  geoOK D && match freeQ D with
  | (Q, ok) => ok && boxesOK D.v D.vx (2 * D.L + 4) D.L D.d D.rc D.rl D.e xc xl mus Q (scaleP D.E (ballQ D))

/-- The complete test, and the tests of the first `k` intervals and of the others. -/
def nodeOK (D : Node) : Bool := partOK D D.xc D.xl D.mus
def nodeFst (k : Nat) (D : Node) : Bool := partOK D D.xc (D.xl.take k) (D.mus.take k)
def nodeSnd (k : Nat) (D : Node) : Bool := partOK D (lastN D.xc (D.xl.take k)) (D.xl.drop k) (D.mus.drop k)

end T21.Two


