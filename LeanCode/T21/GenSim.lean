module

public meta import Lean.Elab.Command

/-! # The search over triangulations as a program

The same steps as in `T21/GenKernel.lean` (written from this file by ed/sim.pl), for the command `packed` of `T21/GenText.lean`: it needs the finished
states of a unit, so that the text has only the labels of their vertices. Nothing depends on this program: the kernel makes all steps again. -/

public meta section
namespace T21.Text.Sim
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255
local notation "sel(" b ", " t ", " e ")" => if b then t else e
local notation "seln(" b ", " t ", " e ")" => if b then t else e

/-- Rows of a table, addressed by the binary digits of a number, lowest first. -/
inductive Tr where
  | row (s : Nat)
  | node (a b : Tr)

/-- Pending states. -/
inductive Ag where
  | nil
  | cons (w b : Nat) (hs : List Nat) (r : Ag)


/-! ## Slack

The letters of the word of a star are its degrees; 0 stands for an unknown degree. A word is a number with base 5
digits, the first letter highest, and the digits `h - 3`. -/

/-- 8 times the digit of the degree of `x` -/
def dig (L x : Nat) : Nat := Nat.land (L >>' x) 56 -' 24
/-- `K` of 8 times the number of the word with `n + 1` letters read from `x` on, after a word with the number `a`; 0 if one of
the neighbours is not known. `L`: the codes of the degrees, `R`: the row of the centre. -/
def wrd (L R : Nat) (K : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, x, a => seln(Nat.beq x 0, 0, K (dig L x +' 5 *' a))
  | n + 1, x, a => wrd L R K n by(R, x) (dig L x +' 5 *' a)
def low : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935
/-- the row of a table with the number `k` -/
def Tr.get : Tr → Nat → Nat
  | .row s, _ => s
  | .node a b, k => seln(Nat.beq (Nat.land k 1) 0, a.get (k >>' 1), b.get (k >>' 1))
/-- are vertices of degree 4 and of degree 7 left? -/
def sts (L : Nat) : Nat := seln(Nat.beq by(L, 0) 255, 0, 4) +' seln(Nat.beq by(L, 248) 255, 0, 8)
/-- entry of the table for the degree `h`, `l = 192 + 8 h`, and 8 times the number `i` of a word -/
def ent (T : Tr) (L l i : Nat) : Nat :=
  Nat.land (T.get (Nat.land (l >>' 3) 3 +' sts L +' 16 *' Nat.div i 25000) >>' (2 *' Nat.mod i 25000)) 65535
def val (T : Tr) (L R l u : Nat) : Nat := wrd L R (ent T L l) ((l >>' 3) -' 25) u 0

def bank1 (B s v w : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble s B, Ag.cons (w +' 1 <<' (6144 +' v)) s hs r, r)
def bank (T : Tr) (B v u w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, 6144 +' v) 0,
    sel(Nat.beq by(w, v) 0, Ag.cons w b hs r,
      bank1 B (b +' val T (Nat.land w low) (Nat.land (w >>' (32 *' v)) low) by(w, v) u) v w hs r), Ag.cons w b hs r)

/-! ## Final degrees -/

def cls00 (v d m w : Nat) (r : Ag) (k : Nat → Ag) : Ag := sel(Nat.beq by(w, m) 255, r, k (w +' d <<' v +' 1 <<' m))
def cls0 (v d w : Nat) (r : Ag) (k : Nat → Ag) : Ag :=
  sel(Nat.ble 232 d, cls00 v d d w r k, sel(Nat.beq d 224, cls00 v 224 0 w r k, r))
/-- `v` leaves its last hole: its final degree is the number of its known neighbours. -/
def cls1 (v w : Nat) (r : Ag) (k : Nat → Ag) : Ag :=
  sel(Nat.beq by(w, v) 0, cls0 v by(w, 5632 +' v) w r k, sel(Nat.beq by(w, 5888 +' v) 255, k w, r))
/-- `v` leaves a hole. -/
def cls (v w : Nat) (r : Ag) (k : Nat → Ag) : Ag :=
  sel(Nat.beq by(w, 6400 +' v) 1, cls1 v w r k, k (w -' 1 <<' (6400 +' v)))

/-- `l`: the code of the new degree, `m`: the place of its counter -/
def asg (w x l m d : Nat) : Nat := w +' l <<' x +' 1 <<' m +' (255 +' d -' (l +' by(w, 5888 +' x))) <<' (5888 +' x)
def opt (w x d l m b : Nat) (hs : List Nat) (r : Ag) : Ag := sel(Nat.beq by(w, m) 255, r, Ag.cons (asg w x l m d) b hs r)
def split6 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := opt w x d 240 240 b hs (opt w x d 248 248 b hs r)
def split5 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := opt w x d 232 232 b hs (split6 w x d b hs r)
def split4 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := opt w x d 224 0 b hs (split5 w x d b hs r)
def split0 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble d 239, sel(Nat.ble d 231, split4 w x d b hs r, split5 w x d b hs r),
    sel(Nat.ble d 247, split6 w x d b hs r, opt w x d 248 248 b hs r))
/-- All final degrees of `x`; no change if `x` is not a label or has its final degree. -/
def split (x w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, x) 0, sel(Nat.beq by(w, 5632 +' x) 0, Ag.cons w b hs r, split0 w x by(w, 5632 +' x) b hs r),
    Ag.cons w b hs r)

/-! ## The third vertex at a dart `a b` of a hole

`R` is the hole without its first byte, turned so that it starts with `a`, `b`; `l` is its length times 8. -/

def face (w a b c : Nat) : Nat := w +' c <<' (32 *' b +' a) +' a <<' (32 *' c +' b) +' b <<' (32 *' a +' c)
/-- one new vertex; one new edge; two new edges and one more hole; a new vertex with at most 5 or 4 further neighbours -/
def E0 : Nat := 8 <<' 5632
def E1 : Nat := 8 <<' 5632 +' 8 <<' 5888
def E2 : Nat := 16 <<' 5632 +' 16 <<' 5888 +' 1 <<' 6400
def E5 : Nat := 208 <<' 5632 +' 215 <<' 5888 +' 1 <<' 6400
def E4 : Nat := 208 <<' 5632 +' 223 <<' 5888 +' 1 <<' 6400

/-- `c` follows `b` -/
def kidF (a b c R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble by(w, 5888 +' c) 247, sel(Nat.beq by(w, 32 *' c +' a) 0,
    cls b (face w a b c +' E1 <<' a +' E1 <<' c) r
      (fun w => Ag.cons w s (((R >>' 16) <<' 16 +' a <<' 8 +' (l -' 8)) :: os) r), r), r)
/-- `c` precedes `a` -/
def kidL (a b c R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble by(w, 5888 +' c) 247, sel(Nat.beq by(w, 32 *' b +' c) 0,
    cls a (face w a b c +' E1 <<' b +' E1 <<' c) r
      (fun w => Ag.cons w s (((R >>' 8) <<' 8 +' (l -' 8)) :: os) r), r), r)
/-- `c` is the entry of `R` at bit `k`, `24 ≤ k ≤ l - 16` -/
def kidM (a b c k R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble by(w, 5888 +' c) 239, sel(Nat.beq by(w, 32 *' b +' c) 0, sel(Nat.beq by(w, 32 *' c +' a) 0,
    Ag.cons (face w a b c +' E1 <<' a +' E1 <<' b +' E2 <<' c) s
      ((Nat.mod (R >>' 8) (1 <<' k) <<' 8 +' k) :: ((R >>' k) <<' 16 +' a <<' 8 +' (l +' 8 -' k)) :: os) r, r), r), r)
def kidN (a b c R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble c 168, Ag.cons (face w a b c +' E1 <<' a +' E1 <<' b +' seln(Nat.beq by(w, 248) 255, E4, E5) <<' c +' E0) s
    (((R >>' 8) <<' 24 +' c <<' 16 +' a <<' 8 +' (l +' 8)) :: os) r, r)
def mids (a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Nat → Nat → Ag
  | 0, _ => r
  | n + 1, k => kidM a b by(R, k) k R l os w s (mids a b R l os w s r n (k +' 8))
/-- neither `a` nor `b` is full -/
def thrA (a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  kidN a b (by(w, 5632) +' 8) R l os w s (kidF a b by(R, 16) R l os w s
    (mids a b R l os w s (kidL a b (R >>' (l -' 8)) R l os w s r) ((l >>' 3) -' 4) 24))
def thr3 (a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, 5888 +' b) 255,
    sel(Nat.beq by(w, 5888 +' a) 255, r, kidF a b by(R, 16) R l os w s r),
    sel(Nat.beq by(w, 5888 +' a) 255, kidL a b (R >>' (l -' 8)) R l os w s r, thrA a b R l os w s r))
/-- a hole of length 3 is a face -/
def fill (a b c : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  sel(Nat.beq by(w, 32 *' a +' b) c, e,
    cls a (face w a b c) r (fun w => cls b w r (fun w => cls c w r (fun w => Ag.cons w s os r))))
/-- `e` is returned if the step does not apply -/
def thr2 (R l : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  sel(Nat.ble 32 l, thr3 (Nat.land R 255) by(R, 8) R l os w s r,
    sel(Nat.beq l 24, fill (Nat.land R 255) by(R, 8) (R >>' 16) os w s r e, e))
def rot (p B l : Nat) : Nat := B >>' p +' Nat.mod B (1 <<' p) <<' (l -' p)
def nth : Nat → List Nat → Nat
  | _, [] => 0
  | 0, h :: _ => h
  | i + 1, _ :: t => nth i t
def del : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: t => t
  | i + 1, h :: t => h :: del i t
def thr (H p : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  thr2 (rot p (H >>' 8) (Nat.land H 255)) (Nat.land H 255) os w s r e

/-! ## The loop -/

/-- Data of a class: budget and slack table. -/
structure Cls where
  B : Nat
  t : Tr

def step1 (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S 7) 0,
    (fun i => thr (nth i hs) (Nat.land (S >>' 5) 248) (del i hs) w b r (Ag.cons w b hs r)) (Nat.land (S >>' 3) 31),
    split (Nat.land S 248) w b hs r)
/-- all steps of a unit; the result has the states at the ends of the stream with their numbers -/
partial def run (C : Cls) (toks : Array Nat) (i : Nat) (A : Ag) (out : Array (Nat × Nat)) : Bool × Array (Nat × Nat) :=
  match A with
  | .nil => (i == toks.size, out)
  | .cons w b hs r =>
    if h : i < toks.size then
      let S := toks[i]
      if Nat.land S 7 ≤ 1 then run C toks (i + 1) (step1 S w b hs r) out
      else if Nat.land S 7 == 2 then run C toks (i + 1) (bank C.t C.B (Nat.land S 248) (Nat.land (S >>' 5) 248) w b hs r) out
      else run C toks (i + 1) r (out.push (S >>' 3, w))
    else (false, out)

/-! ## The hull of a finished state and its data -/

def color : Array Nat := #[0, 1, 1, 1, 2, 2, 2, 3, 3]
/-- The faces `a b c` with `a < b`, `a < c`, ordered by `32 b + a`: bytes `8 a, 8 b, 8 c`; the data of the test with nine labels: at the bits `24 i` the colours at the
other side of the three sides and the position of the type of the face, at `24 v + 6` the label of the vertex `v + 1`. -/
def hull (IX : Tr) (w : Nat) (l : Array Nat) : Nat × Nat := Id.run do
  let mut F : Array Nat := #[]
  let mut D : Array Nat := #[]
  let q (x o : Nat) : Nat := l.getD x 0 + 16 * color.getD (l.getD o 0) 0
  for b in [1:22] do
    let R := Nat.land (w >>' (256 * b)) low
    for a in [1:b] do
      let c := by(R, 8 * a) / 8
      if a < c then
        let qa := q a (by(R, 8 * c) / 8)
        let qb := q b (by(w, 256 * c + 8 * a) / 8)
        let qc := q c (by(w, 256 * a + 8 * b) / 8)
        F := F.push (8 * a + 2048 * b + 524288 * c)
        D := D.push (qa / 16 + 4 * (qb / 16) + 16 * (qc / 16) + 1024 * Nat.land (IX.get qa >>' (14 * (qb + 64 * qc))) 16383)
  let mut f := 0
  let mut d := 0
  for i in [0:F.size] do
    let j := F.size - 1 - i
    f := f <<< 24 + F[j]!
    d := d <<< 24 + D[j]! + (if j < 21 then 64 * l[j + 1]! else 0)
  return (f, d)

end T21.Text.Sim
