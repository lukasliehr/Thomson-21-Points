module

public import T21.OneKer2

/-! # Kernel test for the charge of a pair (class of a region)

One grid of 64 x 1024 cells: lane `1024 j + k` stands for `z ∈ [j/128, (j+1)/128]`, `w ∈ [(k-512)/512, (k-511)/512]`. With `a = w - z (1 - w^2) / 2`,
`α ≤ |a| ≤ α'` on the cell, `X = 2 α^2 - 1`, `Y = 2 α √(1 - α^2)`, the vectors are (unit `2^-26`, lanes of 64 bits) `X + 1`, `X^2`, `Y`, `X Y + 1`, the same for `α'`,
positive and negative part of a bound of `lam`, the same for `kap`, the square of the positive part, and a bound of `ρ`.
The class: `c, s1, s2, E, t` over `2^32`, `a, b` over `2^112`. The mirror in Python is `work/C/lam/lam.py`, the meaning is proved in `T21/ClassLam.lean`. -/

@[expose] public section
namespace T21.Ref.Lam
open T21.Face.K T21.One.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " /' " => Nat.div
local infixl:75 " >>' " => Nat.shiftRight

structure TV where
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat)

/-- division, rounded up -/
def cd (a b : Nat) : Nat := (a +' (b -' 1)) /' b

/-- the least `p` with `2^96 ≤ c^2 (2^32 + p^2)`, `2^n` candidates from `l` on -/
noncomputable def tanB (c2 : Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun l => l) (fun n ih l =>
    cond (Nat.ble 79228162514264337593543950336 (c2 *' (4294967296 +' (l +' Nat.pow 2 n -' 1) *' (l +' Nat.pow 2 n -' 1)))) (ih l) (ih (l +' Nat.pow 2 n))) n

/-- the highest bit of lane `i` is set if `n i ≤ p i`; `h` has the lanes `2^63` -/
def ge (h p n : Nat) : Nat := (p +' h) -' n

/-- one bound `FP - FN` of the square: `lam / s^5 - F + κ^2 / (128 s^6 τ) ≤ 0`, or (where `κ ≤ 4 s^3 τ`) `8 (lam / s^5 - F) + κ / (2 s^3) ≤ τ` -/
def two (h g1 mK FP FN A1 B1 A2 B2 : Nat) : Nat :=
  Nat.lor (Nat.land g1 (ge h (FP +' B1) (FN +' A1))) (Nat.land mK (ge h (FP +' B2) (FN +' A2)))

def fin (h g1 mK ex lm ln um un LP LN UP UN A1 B1 A2 B2 : Nat) : Bool :=
  Nat.beq (Nat.land h (Nat.lor ex (Nat.lor (Nat.lor (Nat.land g1 (ge h B1 A1)) (Nat.land mK (ge h B2 A2)))
    (Nat.lor (Nat.land lm (Nat.land ln (two h g1 mK LP LN A1 B1 A2 B2))) (Nat.land um (Nat.land un (two h g1 mK UP UN A1 B1 A2 B2))))))) h

/-- the vectors; `o` has the lanes 1 -/
def vecs (o h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 D e T a1 b2 up un a2 b1 vp vn l1 l0 l2 n2 n3 n0 lp ln m5 m4 m6 m7 q4 q6 mp mq u1 u2 u3 u4 u5 tt rK rE : Nat) : Bool :=
  fin h (cond (Nat.ble u5 4294967295) h 0) (ge h (rK *' o) v10) (ge h (rE *' o) v13)
    (ge h v0 (cd (67108864 *' (D -' e)) D *' o))
    (ge h ((a1 *' e /' D) *' v0 +' (up *' 67108864) *' o) (cd (a1 *' T) D *' v2 +' (cd (a1 *' T) D +' cd (a1 *' e *' 67108864) D +' un *' 67108864) *' o))
    (ge h ((67108864 *' (D +' e) /' D) *' o) (v4 +' o))
    (ge h ((a2 *' e *' 67108864 /' D +' vn *' 67108864) *' o)
      (cd (a2 *' e) D *' v4 +' (cd (a2 *' T) D *' v6 +' (cd (a2 *' e) D +' cd (a2 *' T) D +' vp *' 67108864) *' o)))
    (l1 *' v1 +' (l0 *' v0 +' (l2 *' v2 +' lp *' o)))
    (n2 *' v2 +' (n3 *' v3 +' (n0 *' v0 +' (ln +' n2 +' n3 +' n0) *' o)))
    (m5 *' v5 +' (m4 *' v4 +' (m6 *' v6 +' (m7 *' v7 +' mp *' o))))
    (q4 *' v4 +' (q6 *' v6 +' (mq +' q4 +' q6) *' o))
    (u1 *' v8 +' u5 *' v12) (u2 *' v9) (u1 *' v8 +' u3 *' v10) (u2 *' v9 +' (u4 *' v11 +' tt *' o))

/-- the first `n` bits -/
def cut (V : TV) (m : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  f (Nat.land V.v0 m) (Nat.land V.v1 m) (Nat.land V.v2 m) (Nat.land V.v3 m) (Nat.land V.v4 m) (Nat.land V.v5 m) (Nat.land V.v6 m)
    (Nat.land V.v7 m) (Nat.land V.v8 m) (Nat.land V.v9 m) (Nat.land V.v10 m) (Nat.land V.v11 m) (Nat.land V.v12 m) (Nat.land V.v13 m)

/-- bounds of all coefficients, then the vectors -/
def bnd (V : TV) (m o D e T a1 b2 up un a2 b1 vp vn l1 l0 l2 n2 n3 n0 lp ln m5 m4 m6 m7 q4 q6 mp mq u1 u2 u3 u4 u5 tt rK rE : Nat) : Bool :=
  (Nat.ble (l1 +' l0 +' l2 +' n2 +' n3 +' n0 +' m5 +' m4 +' m6 +' m7 +' q4 +' q6) 4294967296 && Nat.ble (lp +' ln +' mp +' mq) 576460752303423488 &&
    Nat.ble (u1 +' u2 +' u3 +' u4) 2147483648 && Nat.ble (a2 +' b2) 1073741824 && Nat.ble (tt +' rK +' rE) 1152921504606846976) &&
  cut V m fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 =>
    vecs o (9223372036854775808 *' o) v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 D e T a1 b2 up un a2 b1 vp vn l1 l0 l2 n2 n3 n0 lp ln m5 m4 m6 m7 q4 q6 mp mq
      u1 u2 u3 u4 u5 tt rK rE

/-- the coefficients: `D = 2^32 + p^2`, `e / D = cos 2φ`, `T / D = sin 2φ`; `up - un = a1 - 2 b2`, `vp - vn = a2 - 2 b1` -/
def coe (V : TV) (m D e T a1 b2 up un a2 b1 vp vn s1 s2 t : Nat) : Bool :=
  bnd V m (m /' 18446744073709551615) D e T a1 b2 up un a2 b1 vp vn
    (4 *' (a1 *' a1) *' (e *' e -' T *' T) /' (67108864 *' (D *' D))) (8 *' (up *' a1) *' e /' (67108864 *' D)) (8 *' (un *' a1) *' T /' (67108864 *' D))
    (cd (8 *' (up *' a1) *' T) (67108864 *' D)) (cd (8 *' (a1 *' a1) *' (e *' T)) (67108864 *' (D *' D))) (cd (8 *' (un *' a1) *' e) (67108864 *' D))
    (4 *' (up *' up +' un *' un) +' 4 *' (a1 *' a1) *' (T *' T) /' (D *' D) +' 8 *' (a1 *' a1) *' (e *' T) /' (D *' D) +' 8 *' (un *' a1) *' e /' D)
    (cd (8 *' (up *' a1) *' e) D)
    (4 *' (a2 *' a2) *' (e *' e -' T *' T) /' (67108864 *' (D *' D))) (8 *' (vp *' a2) *' e /' (67108864 *' D)) (8 *' (vp *' a2) *' T /' (67108864 *' D))
    (8 *' (a2 *' a2) *' (e *' T) /' (67108864 *' (D *' D)))
    (cd (8 *' (vn *' a2) *' e) (67108864 *' D)) (cd (8 *' (vn *' a2) *' T) (67108864 *' D))
    (4 *' (vp *' vp +' vn *' vn) +' 4 *' (a2 *' a2) *' (T *' T) /' (D *' D) +' 8 *' (vn *' a2) *' e /' D)
    (cd (8 *' (vp *' a2) *' e) D +' cd (8 *' (a2 *' a2) *' (e *' T)) (D *' D))
    (cd (Nat.pow 2 186) (Nat.pow s1 5)) (Nat.pow 2 186 /' Nat.pow s2 5) (cd (Nat.pow 2 118) (Nat.pow s1 3)) (Nat.pow 2 118 /' Nat.pow s2 3)
    (cd (Nat.pow 2 243) (Nat.pow s1 6 *' t)) (131072 *' t) (Nat.pow s1 3 *' t /' Nat.pow 2 100) (18158513697557839871 /' (100 *' s2))

def cl2 (V : TV) (p J a1 b1 c s1 s2 t : Nat) : Bool :=
  (Nat.ble 79228162514264337593543950336 (c *' c *' (4294967296 +' p *' p)) && Nat.ble 1 J && Nat.ble J 64 && Nat.ble 1 t && Nat.ble 1 s1 && Nat.ble 1 s2 &&
    Nat.ble (131072 *' p) (4294967296 -' p *' p)) &&
  coe V (Nat.pow 2 (65536 *' J) -' 1) (4294967296 +' p *' p) (4294967296 -' p *' p) (131072 *' p) a1 (b1 +' 1) (a1 -' 2 *' (b1 +' 1)) (2 *' (b1 +' 1) -' a1)
    (a1 +' 1) b1 ((a1 +' 1) -' 2 *' b1) (2 *' b1 -' (a1 +' 1)) s1 s2 t

/-- The class test. -/
noncomputable def clsK (V : TV) (c s1 s2 E t a b : Nat) : Bool :=
  cl2 V (tanB (c *' c) 15 0) (cd (128 *' E) s1) (a >>' 88) (b >>' 88) c s1 s2 t

/-! ### The table -/
/-- `q = 2^52 α^2`: `X + 1`, `X^2`, `Y` -/
def angK (q x x2 y : Nat) : Bool :=
  Nat.ble q 4503599627370496 && Nat.ble (x *' 67108864) (2 *' q) && Nat.ble (2 *' q) ((x +' 1) *' 67108864) &&
  Nat.ble (x2 *' Nat.pow 2 78) (((2 *' q -' 4503599627370496) +' (4503599627370496 -' 2 *' q)) *' ((2 *' q -' 4503599627370496) +' (4503599627370496 -' 2 *' q))) &&
  Nat.ble (y *' y *' 4503599627370496) (4 *' q *' (4503599627370496 -' q)) && Nat.ble (4 *' q *' (4503599627370496 -' q)) ((y +' 1) *' (y +' 1) *' 4503599627370496)
/-- `q = 2^52 α^2`; the square of `2^104 X Y` -/
def xy2 (q : Nat) : Nat :=
  ((2 *' q -' 4503599627370496) +' (4503599627370496 -' 2 *' q)) *' ((2 *' q -' 4503599627370496) +' (4503599627370496 -' 2 *' q)) *' (4 *' q *' (4503599627370496 -' q))
/-- `X Y + 1 ≤ v / 2^26` -/
def xyU (q v : Nat) : Bool :=
  cond (Nat.ble 4503599627370496 (2 *' q)) (Nat.ble 67108864 v && Nat.ble (xy2 q) ((v -' 67108864) *' (v -' 67108864) *' Nat.pow 2 156))
    (Nat.ble ((67108864 -' v) *' (67108864 -' v) *' Nat.pow 2 156) (xy2 q))
/-- `v / 2^26 ≤ X Y + 1` -/
def xyL (q v : Nat) : Bool :=
  cond (Nat.ble 4503599627370496 (2 *' q)) (Nat.ble ((v -' 67108864) *' (v -' 67108864) *' Nat.pow 2 156) (xy2 q))
    (Nat.ble v 67108864 && Nat.ble (xy2 q) ((67108864 -' v) *' (67108864 -' v) *' Nat.pow 2 156))
/-- one end `U = 2^18 w^2` of the interval of `w^2`; `ρ ∈ [rl, rh] / 2^16` -/
noncomputable def lamK (rl rh U a b k n : Nat) : Bool :=
  force (cond (Nat.ble 262144 (2 *' U)) rl rh) fun r => force (rh *' rh *' rh) fun h3 =>
  Nat.ble (3 *' ((262144 -' U) *' (262144 -' U)) *' h3 *' (r *' r) +' 8 *' U *' (2 *' U -' 262144) *' 4294967296 *' h3 +' b *' 8192 *' h3 *' (r *' r))
    (4 *' (U *' (262144 -' U)) *' (3 *' (rh *' rh) *' 65536 +' 281474976710656) *' (r *' r) +' 8 *' U *' (262144 -' 2 *' U) *' 4294967296 *' h3 +' a *' 8192 *' h3 *' (r *' r)) &&
  Nat.ble ((rl +' 131072) *' U *' 256 +' n *' rl) ((k +' 67108864) *' rl)

noncomputable def celK (j k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Nat) : Bool :=
  force (k *' (131072 -' (j +' 1) *' (1024 -' k))) fun lo => force ((k +' 1) *' (131072 -' j *' (1023 -' k))) fun hi =>
  force ((lo -' 67108864) +' (67108864 -' hi)) fun l => force (l *' l) fun q => force (mx (hi -' 67108864) (67108864 -' lo)) fun l' => force (l' *' l') fun q' =>
  force (65536 +' (k -' 512) *' j -' (512 -' k) *' (j +' 1)) fun rl => force (65536 +' (k -' 511) *' (j +' 1) -' (511 -' k) *' j) fun rh =>
  angK q v0 v1 v2 && xyU q (v3 +' 1) && angK q' v4 v5 v6 && xyL q' v7 && lamK rl rh ((k -' 512) *' (k -' 512) +' (512 -' k) *' (512 -' k)) v8 v9 v10 v11 &&
  lamK rl rh ((k -' 511) *' (k -' 511) +' (511 -' k) *' (511 -' k)) v8 v9 v10 v11 && Nat.ble (v10 *' v10) (v12 *' 67108864) && Nat.ble (rh *' 1024) v13 &&
  Nat.ble v3 134217728 && Nat.ble v7 134217728 && Nat.ble v8 1073741824 && Nat.ble v9 1073741824 && Nat.ble v10 1073741824 && Nat.ble v11 1073741824 &&
  Nat.ble v12 1073741824 && Nat.ble v13 1073741824

noncomputable def sli (T j : Nat) (f : Nat → Bool) : Bool := force (Nat.mod (T >>' (65536 *' j)) (Nat.pow 2 65536)) f
noncomputable def slK (V : TV) (j : Nat) : Bool :=
  sli V.v0 j fun v0 => sli V.v1 j fun v1 => sli V.v2 j fun v2 => sli V.v3 j fun v3 => sli V.v4 j fun v4 => sli V.v5 j fun v5 => sli V.v6 j fun v6 =>
  sli V.v7 j fun v7 => sli V.v8 j fun v8 => sli V.v9 j fun v9 => sli V.v10 j fun v10 => sli V.v11 j fun v11 => sli V.v12 j fun v12 => sli V.v13 j fun v13 =>
  allN (fun k => celK j k (lane v0 k) (lane v1 k) (lane v2 k) (lane v3 k) (lane v4 k) (lane v5 k) (lane v6 k) (lane v7 k) (lane v8 k) (lane v9 k) (lane v10 k)
    (lane v11 k) (lane v12 k) (lane v13 k)) 1024
end T21.Ref.Lam
