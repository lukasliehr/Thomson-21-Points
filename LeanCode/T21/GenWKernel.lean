module
public import T21.GenRootK

/-! # The search checker with several slack conditions at the same time, one of them weighted by a chosen vertex of degree 7

The states, the tokens and all steps except the bank are those of `T21/GenKernel.lean`. The bank is a number with 4 lanes of 32 bits, one
lane for each condition. An entry of a table has 128 bits: a value with at most 16 bits in every lane. There are three tables: `t0` for the
root (label 1), `t1` for the vertices that are known neighbours of the root, `t2` for all others. A state is dead if one lane of its bank is
above its budget `B`; `c` has the lanes `2 ^ 31 - 1 - B`. The meaning is proved in `T21/GenWRun.lean`. -/

@[expose] public noncomputable section
namespace T21.GenW
open T21.Gen
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b

structure Cls where
  c : Nat
  t0 : Tr
  t1 : Tr
  t2 : Tr

/-- 65535, 65536, `2 ^ 31` in each of the 4 lanes -/
def M4 : Nat := 0x0000ffff0000ffff0000ffff0000ffff
def G4 : Nat := 0x00010000000100000001000000010000
def H4 : Nat := 0x80000000800000008000000080000000

/-- entry of the table for the degree `h`, `l = 192 + 8 h`, and 8 times the number `i` of a word -/
def ent (T : Tr) (L l i : Nat) : Nat :=
  Nat.land (T.get (Nat.land (l >>' 3) 3 +' sts L +' 16 *' Nat.div i 25000) >>' (16 *' Nat.mod i 25000)) M4
def val (T : Tr) (L R l u : Nat) : Nat := wrd L R (ent T L l) ((l >>' 3) -' 25) u 0

def bank1 (c s v w : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land (s +' c) H4) 0, Ag.cons (w +' 1 <<' (6144 +' v)) s hs r, r)
def bank (T : Tr) (c v u w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, 6144 +' v) 0,
    sel(Nat.beq by(w, v) 0, Ag.cons w b hs r,
      bank1 c (b +' val T (Nat.land w low) (Nat.land (w >>' (32 *' v)) low) by(w, v) u) v w hs r), Ag.cons w b hs r)
def bankT (C : Cls) (v u w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq v 8, bank C.t0 C.c v u w b hs r,
    sel(Nat.beq by(w, 256 +' v) 0, bank C.t2 C.c v u w b hs r, bank C.t1 C.c v u w b hs r))

def step2 (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S 7) 2, bankT C (Nat.land S 248) (Nat.land (S >>' 5) 248) w b hs r,
    fin ok (Nat.land (S >>' 3) 1023) w b hs r)
def step (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble (Nat.land S 7) 1, step1 S w b hs r, step2 C ok S w b hs r)
def go (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (S >>' 13) (step C ok S w b hs r)) A) f
def runs (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (go C ok 200 S (Ag.cons w b hs r))) A) L

/-! ## An entry with unknown letters is at most every entry that it stands for

A row of a table has 3125 entries, 400,000 bits. All rows of one degree and status are compared as one number. -/

def cat4 (g : Nat → Nat) (k : Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih => ih +' (Nat.land (g (k +' 16 *' j)) (1 <<' 400000 -' 1)) <<' (400000 *' j)) n
/-- all 128 bits at the words with `n` letters whose digit at the place `j` is in the set `S j` -/
def msk4 (S : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0xffffffffffffffffffffffffffffffff (fun j ih => ih *' spread (S j) (128 *' Nat.pow 5 j)) n
def cmpd4 (E H A M j d : Nat) : Bool := half E H (Nat.land A M) (Nat.land (A >>' (128 *' (d *' Nat.pow 5 j))) M)
def cmps4 (E H A M j st : Nat) : Bool :=
  and (cmpd4 E H A M j 2) (and (cmpd4 E H A M j 3) (and (or (Nat.beq (Nat.land st 1) 0) (cmpd4 E H A M j 1))
    (or (Nat.ble st 1) (cmpd4 E H A M j 4))))
def places4 (E H A h st : Nat) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j ih => and (force (msk4 (zer j) h) fun M => cmps4 E H A M j st) ih) n
def tabSt4 (t : Tr) (h n st : Nat) (E H K A3 : Nat) : Bool :=
  force (cat4 t.get (Nat.mod h 4 +' 4 *' st) n) fun A => and (half E H (Nat.land A K) (Nat.land A3 K)) (places4 E H A h st h)
def tabH41 (t : Tr) (h n : Nat) (O : Nat) : Bool :=
  force (O *' 65535) fun E => force (O *' 65536) fun H => force (msk4 (fun _ => 30) h) fun K =>
  force (cat4 t.get (Nat.mod h 4 +' 12) n) fun A3 =>
    and (tabSt4 t h n 0 E H K A3) (and (tabSt4 t h n 1 E H K A3) (and (tabSt4 t h n 2 E H K A3) (tabSt4 t h n 3 E H K A3)))
/-- `m`: number of lanes -/
def tabH4 (t : Tr) (h n m : Nat) : Bool := force (Nat.div (1 <<' (32 *' m) -' 1) 4294967295) fun O => tabH41 t h n O
def tabChk4 (C : Cls) : Bool :=
  and (tabH4 C.t0 7 25 312500) (and (tabH4 C.t1 7 25 312500) (and (tabH4 C.t2 7 25 312500)
    (and (and (tabH4 C.t1 4 1 2500) (and (tabH4 C.t1 5 1 12500) (tabH4 C.t1 6 5 62500)))
      (and (tabH4 C.t2 4 1 2500) (and (tabH4 C.t2 5 1 12500) (tabH4 C.t2 6 5 62500))))))

/-! ## The three tables from the tables `X`, `Y`, `Z` of three certificates

Lane 0: weighted condition of `X`; lanes 1, 2, 3: plain conditions of `X`, `Y`, `Z`. `b`: number of the vertices of degree 7. -/

/-- entry if all letters are known; `i`: 8 times the number of the word -/
def ent4 (T : Tr) (l i : Nat) : Nat :=
  Nat.land (T.get (Nat.land (l >>' 3) 3 +' 12 +' 16 *' Nat.div i 25000) >>' (16 *' Nat.mod i 25000)) M4
def cap16 (z : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 65535 z (Nat.ble z 65535)
/-- `x` in the lane 0 and `p` in the others -/
def leq4 (e x p : Nat) : Bool := half M4 G4 e (x +' p)
/-- weight of a neighbour of the root with `k` neighbours of degree 7 -/
def wring (b k x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (cap16 (Nat.div (b *' x) k)) 65535 (Nat.beq k 0)
def woth (k x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 x (Nat.beq k 0)
/-- the word with the number `Q` (digits 1 .. 4) and `k` letters 7 -/
def word7 (C : Cls) (b x p i : Nat) : Bool :=
  and (leq4 (ent4 C.t0 248 i) (cap16 (b *' x)) p) (and (leq4 (ent4 C.t1 248 i) 0 p) (leq4 (ent4 C.t2 248 i) 0 p))
def wordS (C : Cls) (b x p l i k : Nat) : Bool := and (leq4 (ent4 C.t1 l i) (wring b k x) p) (leq4 (ent4 C.t2 l i) (woth k x) p)
def word1 (C : Cls) (b : Nat) (X Y Z : Gen.Cls) (l Q k : Nat) : Bool :=
  force (8 *' Q) fun i => force (ent3 X.t l i) fun x => force (ent3 Y.t l i) fun y => force (ent3 Z.t l i) fun z =>
  or (Nat.blt X.B x) (or (Nat.blt Y.B y) (or (Nat.blt Z.B z) (force (x <<' 32 +' y <<' 64 +' z <<' 96) fun p =>
    Bool.rec (motive := fun _ => Bool) (wordS C b x p l i k) (word7 C b x p i) (Nat.beq l 248))))
/-- all words with `n` further letters -/
def walk (f : Nat → Nat → Bool) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) f (fun _ ih Q k => force (5 *' Q) fun Q =>
    and (ih (Q +' 1) k) (and (ih (Q +' 2) k) (and (ih (Q +' 3) k) (ih (Q +' 4) (k +' 1))))) n
def budg (B : Nat) : Nat := 2147483647 -' B
def derOK (C : Cls) (b : Nat) (X Y Z : Gen.Cls) : Bool :=
  and (and (Nat.ble X.B 2147483647) (and (Nat.ble Y.B 2147483647) (Nat.ble Z.B 2147483647)))
    (and (Nat.beq C.c (budg X.B +' budg X.B <<' 32 +' budg Y.B <<' 64 +' budg Z.B <<' 96))
      (and (walk (word1 C b X Y Z 224) 4 0 0) (and (walk (word1 C b X Y Z 232) 5 0 0)
        (and (walk (word1 C b X Y Z 240) 6 0 0) (walk (word1 C b X Y Z 248) 7 0 0)))))

/-- `q` times the entry of `C0` is at most the entry of `CK`, or that entry is above the budget -/
def scaleW (q : Nat) (C0 CK : Gen.Cls) (l Q : Nat) (_ : Nat) : Bool :=
  force (ent3 CK.t l (8 *' Q)) fun y => or (Nat.blt CK.B y) (Nat.ble (q *' ent3 C0.t l (8 *' Q)) y)
def scaleOK (q : Nat) (C0 CK : Gen.Cls) : Bool :=
  and (Nat.ble 1 q) (and (Nat.blt CK.B (q *' Nat.succ C0.B)) (and (walk (scaleW q C0 CK 224) 4 0 0) (and (walk (scaleW q C0 CK 232) 5 0 0)
    (and (walk (scaleW q C0 CK 240) 6 0 0) (walk (scaleW q C0 CK 248) 7 0 0)))))

/-- every possible word with 7 letters that no lane excludes as a root is a word of the list `R` -/
def cover7 (C : Cls) (N : List Nat) (R : List (List Nat)) : Bool :=
  and (goodR R 7) (marks 7 4096 R 0 fun M => allw (fun l a b => or (Nat.beq (Nat.land (Nat.shiftRight M a) 1) 1)
    (or (not (Nat.beq (Nat.land (ent4 C.t0 248 (8 *' b) +' C.c) H4) 0)) (excess N l))) 7 [] 0 0)

end T21.GenW
