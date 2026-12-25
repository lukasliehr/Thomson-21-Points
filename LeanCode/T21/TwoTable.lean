module

public import T21.TwoPack

/-! Positivity of `∑_{j<4} A_j(r) s^(3+2j) + r^(3+2j) A_j(s)` on a product of two intervals.
Each interval is divided into segments. On a segment `r = (a + b y) / (d (1 + y))` with `y ≥ 0`, and the
coefficients in `y` of all eight functions are read from one packed number. The rounded coefficients
are the rows of a table; the test of a row against all rows of the other table is one packed
operation. -/

@[expose] public section
namespace T21.Two

structure Row where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat

/-- `B^n, …, B^1`. -/
def powL (B : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => B ^ (n + 1) :: powL B n

/-- `∑ c_k A^k w_k`. -/
def hN (A : Nat) : List Nat → List Nat → Nat
  | c :: l, w :: ws => c * w + A * hN A l ws
  | _, _ => 0

/-- The first digits, divided by `q`. -/
def digs (X q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, t => t % X / q :: digs X q n (t / X)

def rows8 : List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Row
  | a :: as, b :: bs, c :: cs, d :: ds, e :: es, f :: fs, g :: gs, h :: hs =>
    ⟨a, b, c, d, e, f, g, h⟩ :: rows8 as bs cs ds es fs gs hs
  | _, _, _, _, _, _, _, _ => []

/-- Parameters: `X = 2 H` is the base of the coefficients in `y`, `q1, q2` the rounding, `M` the shift
that makes the coefficients of the `A_j` natural, `d` the denominator of the cut points, `n` the
length of the `A_j`. -/
structure Par where
  X : Nat
  H : Nat
  M : Nat
  d : Nat
  n : Nat
  q1 : Nat
  q2 : Nat
  off : Nat
  ws : List Nat
  one : List Nat

def shiftL (M : Nat) : Poly → List Nat
  | [] => []
  | c :: l => (c + M).toNat :: shiftL M l

def absL : Poly → List Nat
  | [] => []
  | c :: l => c.natAbs :: absL l

/-- `|c| ≤ M` for all coefficients. -/
def bdL (M : Nat) : Poly → Bool
  | [] => true
  | c :: l => Nat.ble c.natAbs M && bdL M l

/-- The packed coefficients of `(d (1 + y))^n A(r)`, moved by `H`. -/
def segA (P : Par) (A G : Nat) (c : List Nat) : Nat := hN A c P.ws + P.off - P.M * G

def segW (P : Par) (A k : Nat) : Nat := A ^ k * (P.d + P.d * P.X) ^ (P.n - k)

def segRows (P : Par) (c0 c1 c2 c3 : List Nat) (A : Nat) : List Row :=
  match hN A P.one P.ws with
  | G => rows8 (digs P.X P.q1 (P.n + 1) (segA P A G c0)) (digs P.X P.q1 (P.n + 1) (segA P A G c1))
      (digs P.X P.q1 (P.n + 1) (segA P A G c2)) (digs P.X P.q1 (P.n + 1) (segA P A G c3))
      (digs P.X P.q2 (P.n + 1) (segW P A 3)) (digs P.X P.q2 (P.n + 1) (segW P A 5))
      (digs P.X P.q2 (P.n + 1) (segW P A 7)) (digs P.X P.q2 (P.n + 1) (segW P A 9))

/-- Rows for the cut points `a :: l`. -/
def tabRows (P : Par) (c0 c1 c2 c3 : List Nat) : Nat → List Nat → List Row
  | _, [] => []
  | a, b :: l => segRows P c0 c1 c2 c3 (a + b * P.X) ++ tabRows P c0 c1 c2 c3 b l

/-- The value with base `Y` of one column. -/
def col (Y : Nat) (f : Row → Nat) : List Row → Nat
  | [] => 0
  | r :: l => f r + Y * col Y f l

structure Lanes where
  L0 : Nat
  L1 : Nat
  L2 : Nat
  L3 : Nat
  M0 : Nat
  M1 : Nat
  M2 : Nat
  M3 : Nat
  one : Nat

def lanes (Y : Nat) (t : List Row) : Lanes :=
  ⟨col Y Row.l0 t, col Y Row.l1 t, col Y Row.l2 t, col Y Row.l3 t,
    col Y Row.m0 t, col Y Row.m1 t, col Y Row.m2 t, col Y Row.m3 t, col Y (fun _ => 1) t⟩

/-- One row against all lanes: `Z = H * one`, `K` is the shift of the entries `l`. -/
def rowOk (T : Lanes) (Z K S : Nat) (r : Row) : Bool :=
  Nat.beq (Nat.land ((r.l0 * T.M0 + r.l1 * T.M1 + (r.l2 * T.M2 + r.l3 * T.M3)) +
    (r.m0 * T.L0 + r.m1 * T.L1 + (r.m2 * T.L2 + r.m3 * T.L3)) + Z -
    ((K * (r.m0 + r.m1 + (r.m2 + r.m3) + 8)) * T.one + S)) Z) Z

def allOk (T : Lanes) (Z K S : Nat) : List Row → Bool
  | [] => true
  | r :: l => rowOk T Z K S r && allOk T Z K S l

/-- Increasing cut points that end at `e`. -/
def cutsOk (e : Nat) : Nat → List Nat → Bool
  | a, [] => Nat.beq a e
  | a, b :: l => Nat.blt a b && cutsOk e b l

/-- The bound of the coefficients of `A` in `y`. -/
def normOk (P : Par) (e : Nat) (c : Poly) : Bool :=
  Nat.beq c.length P.n && (bdL P.M c && Nat.blt (hN (2 * e) (absL c) (powL (2 * P.d) P.n)) P.H)

def parOk (P : Par) (e : Nat) : Bool :=
  Nat.beq P.X (2 * P.H) && (Nat.blt 0 P.d && (Nat.ble 9 P.n && (Nat.blt 0 P.q1 && (Nat.blt 0 P.q2 &&
  ((Nat.blt ((2 * e) ^ 9 * (2 * P.d) ^ (P.n - 9)) P.H &&
  Nat.ble P.d e))))))

/-- The complete test. `Y = 2 * 2^v` is the base of the lanes, `e / d` the common right end point. -/
def tableOk (H M d n q1 q2 K v e : Nat) (a1 : Nat) (l1 : List Nat) (a2 : Nat) (l2 : List Nat)
    (A0 A1 A2 A3 : Poly) : Bool :=
  match (⟨2 * H, H, M, d, n, q1, q2, hN (2 * H) (List.replicate (n + 1) H) (List.replicate (n + 1) 1),
      powL (d + d * (2 * H)) n, List.replicate n 1⟩ : Par) with
  | P => parOk P e && (normOk P e A0 && (normOk P e A1 && (normOk P e A2 && (normOk P e A3 &&
    (cutsOk e a1 l1 && (cutsOk e a2 l2 && (Nat.beq H (K * q1) &&
    (Nat.blt (16 * (2 * K) * (2 * H / q2 + 1)) (2 ^ v) &&
    match lanes (2 * 2 ^ v) (tabRows P (shiftL M A0) (shiftL M A1) (shiftL M A2) (shiftL M A3) a2 l2) with
    | T => allOk T (2 ^ v * T.one) K (K * (T.M0 + T.M1 + (T.M2 + T.M3)))
        (tabRows P (shiftL M A0) (shiftL M A1) (shiftL M A2) (shiftL M A3) a1 l1)))))))))

end T21.Two
