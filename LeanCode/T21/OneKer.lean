module

public import T21.FaceKernel4

/-! # Kernel tests for a piece: pairs that are not edges

Unit `2^-54`, lanes of 64 bits, 4091 nodes `y = 380 i`, `t = y / 2^20 - 1`. `a`, `b` are the coefficients of `P_0..P_7` and of
`-P_0..-P_7` (unit `2^-26`). Tables `ovp l`, `ovn l`: `1 + P_l`, `1 - P_l` (unit `2^-28`) with the loss of the interpolation; `ob`: `1/r`.
The meaning is proved in `T21/OneOut.lean`. Coefficient lists made by `work/one/gker.py`. -/

@[expose] public section
namespace T21.One.K
open T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- value of a polynomial with natural coefficients -/
def hor (y : Nat) : List Nat → Nat
  | [] => 0
  | c :: C => c +' y *' hor y C

/-- all numbers `a ≤ i < a + 2^k` -/
def allR (f : Nat → Bool) : Nat → Nat → Bool
  | 0, a => f a
  | k + 1, a => allR f k a && allR f k (a +' Nat.pow 2 k)

/-- `2^(21 l) P_l = hor y (cp l) - hor y (cn l)`, `4 * 2^(21 (l-2)) D^2 P_l = hor y (dp l) - hor y (dn l)`, `|D3 P_l| ≤ k3 l` -/
def cp : Nat → List Nat
  | 0 => [1]
  | 1 => [0, 2]
  | 2 => [4398046511104, 0, 6]
  | 3 => [0, 52776558133248, 0, 20]
  | 4 => [19342813113834066795298816, 0, 395824185999360, 0, 70]
  | 5 => [0, 580284393415022003858964480, 0, 2462906046218240, 0, 252]
  | 6 => [85070591730234615865843651857942052864, 0, 8123981507810308054025502720, 0, 13853846509977600, 0, 924]
  | 7 => [0, 4763953136893138488487244504044754960384, 0, 81239815078103080540255027200, 0, 73148309572681728, 0, 3432]
  | _ => []
def cn : Nat → List Nat
  | 0 => [0]
  | 1 => [2097152, 0]
  | 2 => [0, 12582912, 0]
  | 3 => [9223372036854775808, 0, 62914560, 0]
  | 4 => [0, 184467440737095516160, 0, 293601280, 0]
  | 5 => [40564819207303340847894502572032, 0, 1936908127739502919680, 0, 1321205760, 0]
  | 6 => [0, 1703722406706740315611569108025344, 0, 15495265021916023357440, 0, 5813305344, 0]
  | 7 => [178405961588244985132285746181186892047843328, 0, 30667003320721325681008243944456192, 0, 106529947025672660582400, 0, 25190989824, 0]
  | _ => []
def dp : Nat → List Nat
  | 0 => []
  | 1 => []
  | 2 => [12]
  | 3 => [0, 120]
  | 4 => [791648371998720, 0, 840]
  | 5 => [0, 14777436277309440, 0, 5040]
  | 6 => [16247963015620616108051005440, 0, 166246158119731200, 0, 27720]
  | 7 => [0, 487438890468618483241530163200, 0, 1462966191453634560, 0, 144144]
  | _ => []
def dn : Nat → List Nat
  | 0 => []
  | 1 => []
  | 2 => [0]
  | 3 => [125829120, 0]
  | 4 => [0, 1761607680, 0]
  | 5 => [3873816255479005839360, 0, 15854469120, 0]
  | 6 => [0, 92971590131496140144640, 0, 116266106880, 0]
  | 7 => [61334006641442651362016487888912384, 0, 1278359364308071926988800, 0, 755729694720, 0]
  | _ => []
def k3 : Nat → Nat
  | 3 => 15
  | 4 => 105
  | 5 => 525
  | 6 => 2205
  | 7 => 8348
  | _ => 0
/-- `2^(21 l)`, `2^(21 l - 35)` -/
def sc : Nat → Nat
  | 0 => 1
  | 1 => 2097152
  | 2 => 4398046511104
  | 3 => 9223372036854775808
  | 4 => 19342813113834066795298816
  | 5 => 40564819207303340847894502572032
  | 6 => 85070591730234615865843651857942052864
  | 7 => 178405961588244985132285746181186892047843328
  | _ => 0
def sd : Nat → Nat
  | 2 => 128
  | 3 => 268435456
  | 4 => 562949953421312
  | 5 => 1180591620717411303424
  | 6 => 2475880078570760549798248448
  | 7 => 5192296858534827628530496329220096
  | _ => 0

/-- The entries of the tables `vp`, `vn` at both ends of cell `i` bound `1 ± P_l` on the cell. -/
noncomputable def cellV (vp vn l i : Nat) : Bool :=
  force (380 *' i) fun y => force (380 *' (i +' 1)) fun z =>
  force (268435456 *' (sc l +' hor y (cp l))) fun p => force (268435456 *' (sc l +' hor y (cn l))) fun n =>
  force (268435456 *' (sc l +' hor z (cp l))) fun p' => force (268435456 *' (sc l +' hor z (cn l))) fun n' =>
  force (hor y (dp l)) fun a => force (hor y (dn l)) fun b =>
  force (144400 *' (((a -' b) +' (b -' a)) *' 33554432 +' 380 *' k3 l *' sd l)) fun e =>
  force (268435456 *' sc l) fun s =>
    Nat.ble (p +' (e +' s)) (lane vp i *' sc l +' n) && (Nat.ble (p' +' (e +' s)) (lane vp (i +' 1) *' sc l +' n') &&
      (Nat.ble (n +' (e +' s)) (lane vn i *' sc l +' p) && Nat.ble (n' +' (e +' s)) (lane vn (i +' 1) *' sc l +' p')))
noncomputable def colOK (vp vn l : Nat) : Bool := allR (fun i => Nat.ble 4090 i || cellV vp vn l i) 12 0

/-- `1/√z ≥ (3 q - q^3 z)/2` for every `q > 0` -/
noncomputable def cellB (b q i : Nat) : Bool :=
  force (lane q i) fun r => force (r *' (r *' r)) fun c =>
    Nat.ble (lane b i *' 134217728 +' c *' (4194304 -' 760 *' i)) (3 *' r *' 1152921504606846976) &&
    Nat.ble (lane b (i +' 1) *' 134217728 +' c *' (4194304 -' 760 *' (i +' 1))) (3 *' r *' 1152921504606846976)
noncomputable def rhsOK (b q : Nat) : Bool := allR (fun i => Nat.ble 4090 i || cellB b q i) 12 0

/-- Tables: ones, `1/r`, nodes, `1 ± P_l`. -/
structure OT where
  (o b y : Nat)
  (vp vn : List Nat)
/-- `L ≤ b + c` in every lane -/
def leL (T : OT) (L c : Nat) : Bool := (fun h => Nat.beq (Nat.land h (((T.b +' h) +' c *' T.o) -' L)) h) (9223372036854775808 *' T.o)
/-- The test for a pair opposite to an edge, and (`farOK`) for the other pairs. -/
def smallP (p : Pr) (a b : List Nat) : Bool :=
  Nat.ble (sum a +' sum b) 2147483648 && (Nat.ble p.k 4194304 && (Nat.ble p.a0 8388608 && (Nat.ble p.b0 4194304 && (Nat.ble p.a1 8388608 && Nat.ble p.b1 4194304))))
noncomputable def farOK (T : OT) (a b : List Nat) : Bool :=
  Nat.ble (sum a +' sum b) 2147483648 && leL T (dot a T.vp +' dot b T.vn) (268435456 *' (sum a +' sum b))
noncomputable def oppOK (T : OT) (p : Pr) (a b : List Nat) : Bool :=
  smallP p a b && force (dot a T.vp +' dot b T.vn) fun D => force (268435456 *' (sum a +' sum b)) fun s =>
    leL T D s && (leL T (D +' p.k *' (24738004992 *' T.o +' 32768 *' T.y)) (s +' 68719476736 *' p.k) &&
      (leL T (D +' (17179869184 *' p.a0 *' T.o +' p.b0 *' (32768 *' T.y))) (s +' 68719476736 *' p.b0) &&
       leL T (D +' (17179869184 *' p.a1 *' T.o +' p.b1 *' (32768 *' T.y))) (s +' 68719476736 *' p.b1)))
end T21.One.K
