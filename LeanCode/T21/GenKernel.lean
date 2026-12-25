module

/-! # The search over triangulations: a checker that replays a stored list of choices

A label `x = 1..28` is written as its address `8 x`. A hole with the labels `x₁ … x_L` is the number with the bytes
`8 L, 8 x₁, …, 8 x_L`, lowest first. A state is a number `w` with bytes, the bank `b` (a lower bound of the slack of the
marked vertices) and the list of holes. The byte of `w` at bit `p`, for addresses `u`, `v`:
* `v`: `192 + 8 h` if the final degree `h` of `v` is known, else 0;
* 0 for `h = 4` and `192 + 8 h` for `h = 5..7`: 255 minus the number of vertices of degree `h` that are still to be found;
* `32 v + u`: third vertex left of the dart `u v`, or 0;
* `5632`: address of the last label; `5632 + v`: `192 + 8 k`, where `k` is the number of known neighbours of `v`;
* `5888 + v`: `255 - 8 m`, where `v` has at most `m` further neighbours; `6144 + v`: mark of `v`, and 1 for `v = 0, 232, 240, 248`;
* `6400 + v`: number of holes through `v`.
The meaning of every step is proved in `T21/GenStep.lean`. -/

@[expose] public noncomputable section
namespace T21.Gen
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
/-- the byte of `w` at bit `p` -/
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255

/-- Rows of a table, addressed by the binary digits of a number, lowest first. -/
inductive Tr where
  | row (s : Nat)
  | node (a b : Tr)

/-- Pending states. -/
inductive Ag where
  | nil
  | cons (w b : Nat) (hs : List Nat) (r : Ag)

/-- Choice between two agendas, and between two numbers. -/
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-! ## Slack

The letters of the word of a star are its degrees; 0 stands for an unknown degree. A word is a number with base 5
digits, the first letter highest, and the digits `h - 3`. -/

/-- 8 times the digit of the degree of `x` -/
def dig (L x : Nat) : Nat := Nat.land (L >>' x) 56 -' 24
/-- `K` of 8 times the number of the word with `n + 1` letters read from `x` on, after a word with the number `a`; 0 if one of
the neighbours is not known. `L`: the codes of the degrees, `R`: the row of the centre. -/
def wrd (L R : Nat) (K : Nat → Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x a => seln(Nat.beq x 0, 0, K (dig L x +' 5 *' a)))
    (fun _ ih x a => ih by(R, x) (dig L x +' 5 *' a)) n
def low : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935
/-- the row of a table with the number `k` -/
def Tr.get (T : Tr) : Nat → Nat :=
  Tr.rec (motive := fun _ => Nat → Nat) (fun s _ => s)
    (fun _ _ a b k => seln(Nat.beq (Nat.land k 1) 0, a (k >>' 1), b (k >>' 1))) T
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
def mids (a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) (n : Nat) : Nat → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag) (fun _ => r) (fun _ ih k => kidM a b by(R, k) k R l os w s (ih (k +' 8))) n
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
def nth (i : Nat) : List Nat → Nat :=
  Nat.rec (fun hs => List.rec 0 (fun H _ _ => H) hs) (fun _ ih hs => List.rec 0 (fun _ t _ => ih t) hs) i
def del (i : Nat) : List Nat → List Nat :=
  Nat.rec (fun hs => List.rec [] (fun _ t _ => t) hs) (fun _ ih hs => List.rec [] (fun H t _ => H :: ih t) hs) i
def thr (H p : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  thr2 (rot p (H >>' 8) (Nat.land H 255)) (Nat.land H 255) os w s r e

/-! ## The loop -/

/-- Data of a class: budget and slack table. -/
structure Cls where
  B : Nat
  t : Tr

/-- a state that is closed elsewhere, or a state without holes that has fewer than 21 labels -/
def fin (ok : Nat → Nat → Nat → List Nat → Bool) (i w s : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(ok i w s hs, r, List.rec (motive := fun _ => Ag) (sel(Nat.ble by(w, 5632) 167, r, Ag.cons w s hs r))
    (fun _ _ _ => Ag.cons w s hs r) hs)
def step2 (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S 7) 2, bank C.t C.B (Nat.land S 248) (Nat.land (S >>' 5) 248) w b hs r,
    fin ok (Nat.land (S >>' 3) 1023) w b hs r)
def step1 (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S 7) 0,
    (fun i => thr (nth i hs) (Nat.land (S >>' 5) 248) (del i hs) w b r (Ag.cons w b hs r)) (Nat.land (S >>' 3) 31),
    split (Nat.land S 248) w b hs r)
def step (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble (Nat.land S 7) 1, step1 S w b hs r, step2 C ok S w b hs r)
def go (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (S >>' 13) (step C ok S w b hs r)) A) f
def runs (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (go C ok 200 S (Ag.cons w b hs r))) A) L
def Ag.done (A : Ag) : Bool := Ag.rec true (fun _ _ _ _ _ => false) A

end T21.Gen
