module

public import T21.TwoPlane

/-! Checker for the inequality of one pair of marks at one node. With `x = 1 - v² / 2` it is a polynomial inequality
in the distance factor `v`. -/

@[expose] public section
namespace T21.Two

/-- `∏_{j<k} (l-j)(l+j+1)`. -/
def iwp (l : Int) : Nat → Int
  | 0 => 1
  | k + 1 => iwp l k * ((l - Int.ofNat k) * (l + Int.ofNat k + 1))

/-- `2 / wt l k`. -/
def iw (l : Int) (k : Nat) : Int := if k = 0 then 2 else iwp l k

/-- The coefficient of the order `k`, from the degree `l` on. -/
def rowC (k : Nat) : Nat → List Int → List Int → Int
  | l, g :: gs, w :: ws => w * (g * g) * iw (Int.ofNat l) k + rowC k (l + 1) gs ws
  | _, _, _ => 0

/-- The cost as a polynomial in `v²`; `a`, `b` are `2 T_k`, `2 T_(k+1)`; `t` are multipliers in units `2^-40`. -/
def costP (W : List Int) : Nat → List (List Int) → List Nat → Poly → Poly → Poly
  | _, [], _, _, _ => []
  | k, g :: G, t, a, b => add (smul (rowC k 0 g W + 2 ^ 122 * Int.ofNat (headL t)) (add [1] a))
      (costP W (k + 1) G (tailL t) b (sub (mul [2, -1] b) a))

/-- `v S(v²)`. -/
def odd : Poly → Poly
  | [] => []
  | a :: p => 0 :: a :: odd p

/-- Upper bounds of `2^40 / p_l`; the coefficients of the degrees 8, 9, 14 and 15 vanish. -/
def wS : List Int := [0, 1684847528221, 2442217117958, 3857722827389, 6807574127297, 14029287478625, 36946852860198, 158494936473227, 0, 0, 870366815269117, 715070371634793, 1177746321770281, 4012848524854320, 0, 0]

/-- The inequality with the bound `E / 2^20`; `P0 = p_0`, `P1 = ∑ p_l` in units `1 / S`. -/
def sideP (S P0 P1 : Int) (D : Node) (t : List Nat) (E : Int) : Poly :=
  add [3 * S * 1000000 * 2 ^ 102 * (2 ^ 60 * D.N + D.lam * D.h),
      D.σ * (2 ^ 162 * (9000000 * (18 * P0 - P1) - 167641623 * S) + 2 ^ 102 * 54 * 1000000 * S * D.m
        - 2 ^ 142 * 3 * S * 1000000 * E)]
    (odd (smul (-(3 * S * 1000000 * D.σ)) (costP wS 0 D.G t [2] [2, -1])))

/-- The degrees 8, 9, 14 and 15 do not occur. -/
def colsOK (D : Node) : Bool :=
  Nat.blt D.L 14 && Nat.ble D.G.length 16 && D.G.all fun g => Nat.ble g.length (D.L + 1) && (decide (g.getD 8 0 = 0) && decide (g.getD 9 0 = 0))

/-- The test for `a / d ≤ v ≤ 2`. -/
def sideOK (S P0 P1 : Int) (D : Node) (t : List Nat) (E d a : Int) (l : List Int) : Bool :=
  colsOK D && (Nat.ble t.length D.G.length && (decide (0 < D.σ) && (decide (0 < D.N) && (decide (0 < d) && (decide (2 * d ≤ last a l) &&
    posCuts (sideP S P0 P1 D t E) d a l)))))

end T21.Two
