module

public import T21.FaceKernel4
public import T21.ClassKernel

/-! # Faces of a class certificate

A corner is the number `q = c + 4 o + 16 a`: `c + 4` is the degree of the vertex, `o + 4` the degree of the vertex behind the opposite
side, `a` the label. A face is `q0 + 2^12 q1 + 2^24 q2`, its corners `0, 1, 2` follow each other in the orientation of the hull.
`M` has 256 entries with 96 bits for every label (see `ClassKernel`), `A` a bit for every entry that is used, `d` 32 bits for the
weight of a label, `X` 3904 bits for the vector of a pair `c + 4 o`. The meaning is proved in `T21/ClassFaces.lean`. -/

@[expose] public noncomputable section
namespace T21.Cls
set_option linter.unusedVariables false
open T21.Face.K (Fa)

structure CT where
  (M A d X K : Nat)

/-- number of the corner value at `q` with the neighbours `j`, `k` in this order -/
def adr (q j k : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight k 2) 3) (Nat.add (Nat.mul 4 (Nat.land j 3)) (Nat.add (Nat.mul 16 (Nat.land k 3))
    (Nat.add (Nat.mul 64 (Nat.land (Nat.shiftRight j 2) 3)) (Nat.mul 256 (Nat.shiftRight q 4)))))
def ch (M n : Nat) : Nat := Nat.land (Nat.shiftRight M (Nat.mul 96 n)) 79228162514264337593543950335
def wt (d q : Nat) : Nat := Nat.land (Nat.shiftRight d (Nat.mul 32 (Nat.shiftRight q 4))) 4294967295
def vx (X q : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul 3904 (Nat.land q 15))) (Nat.pow 2 3904)
def kk (K a b c : Nat) : Nat := Nat.sub K (Nat.shiftLeft (Nat.add a (Nat.add b c)) 30)

def c0 (f : Nat) : Nat := Nat.land f 4095
def c1 (f : Nat) : Nat := Nat.land (Nat.shiftRight f 12) 4095
def c2 (f : Nat) : Nat := Nat.shiftRight f 24

/-- the face with three short sides -/
def faS (T : CT) (q0 q1 q2 : Nat) : Fa :=
  ⟨wt T.d q0, wt T.d q1, wt T.d q2, vx T.X q0, vx T.X q1, vx T.X q2,
    kk T.K (ent (ch T.M (adr q0 q2 q1)) 0) (ent (ch T.M (adr q1 q0 q2)) 0) (ent (ch T.M (adr q2 q1 q0)) 0), 0⟩
/-- the side opposite to `q0` is long; for `k'` the side opposite to `q1` too -/
def faL (T : CT) (q0 q1 q2 : Nat) : Fa :=
  ⟨wt T.d q0, wt T.d q1, wt T.d q2, vx T.X q0, vx T.X q1, vx T.X q2,
    kk T.K (ent (ch T.M (adr q0 q2 q1)) 0) (ent (ch T.M (adr q1 q0 q2)) 24) (ent (ch T.M (adr q2 q1 q0)) 48),
    kk T.K (ent (ch T.M (adr q0 q2 q1)) 48) (ent (ch T.M (adr q1 q0 q2)) 24) (ent (ch T.M (adr q2 q1 q0)) 72)⟩

/-- gives literals to `f` -/
def all3 (T : CT) (f : Nat) (g : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  force (c0 f) fun q0 => force (c1 f) fun q1 => force (c2 f) fun q2 =>
  force (wt T.d q0) fun d0 => force (wt T.d q1) fun d1 => force (wt T.d q2) fun d2 =>
  force (vx T.X q0) fun x0 => force (vx T.X q1) fun x1 => force (vx T.X q2) fun x2 =>
  force (ch T.M (adr q0 q2 q1)) fun r0 => force (ch T.M (adr q1 q0 q2)) fun r1 => force (ch T.M (adr q2 q1 q0)) fun r2 =>
  g d0 d1 d2 x0 x1 x2 r0 r1 r2
/-- `k` gets the list of the faces with short sides -/
def mkS (T : CT) (l : List Nat) : (List Fa → Bool) → Bool :=
  List.rec (motive := fun _ => (List Fa → Bool) → Bool) (fun k => k []) (fun f _ ih k =>
    all3 T f fun d0 d1 d2 x0 x1 x2 r0 r1 r2 => force (kk T.K (ent r0 0) (ent r1 0) (ent r2 0)) fun s =>
      ih fun L => k (⟨d0, d1, d2, x0, x1, x2, s, 0⟩ :: L)) l
def mkL (T : CT) (l : List Nat) : (List Fa → Bool) → Bool :=
  List.rec (motive := fun _ => (List Fa → Bool) → Bool) (fun k => k []) (fun f _ ih k =>
    all3 T f fun d0 d1 d2 x0 x1 x2 r0 r1 r2 =>
      force (kk T.K (ent r0 0) (ent r1 24) (ent r2 48)) fun s0 => force (kk T.K (ent r0 48) (ent r1 24) (ent r2 72)) fun t0 =>
      force (kk T.K (ent r1 0) (ent r2 24) (ent r0 48)) fun s1 => force (kk T.K (ent r1 48) (ent r2 24) (ent r0 72)) fun t1 =>
      force (kk T.K (ent r2 0) (ent r0 24) (ent r1 48)) fun s2 => force (kk T.K (ent r2 48) (ent r0 24) (ent r1 72)) fun t2 =>
      ih fun L => k (⟨d0, d1, d2, x0, x1, x2, s0, t0⟩ :: ⟨d1, d2, d0, x1, x2, x0, s1, t1⟩ :: ⟨d2, d0, d1, x2, x0, x1, s2, t2⟩ :: L)) l

/-! ### All faces that can occur -/
def pop (c : Nat) (L : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun h t _ => Bool.rec false (k t) (Nat.beq h c)) L
def bit (A n : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight A n) 1) 1
def use (A q0 q1 q2 : Nat) : Bool :=
  Bool.rec false (Bool.rec false (bit A (adr q0 q2 q1)) (bit A (adr q1 q0 q2))) (bit A (adr q2 q1 q0))
def code (q0 q1 q2 : Nat) : Nat := Nat.add q0 (Nat.add (Nat.mul 4096 q1) (Nat.mul 16777216 q2))
def loop3 (A q0 q1 : Nat) (Q : List Nat) : List Nat → (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → (List Nat → Bool) → Bool) (fun L k => k L) (fun q2 _ ih L k =>
    Bool.rec (ih L k) (pop (code q0 q1 q2) L fun L' => ih L' k) (use A q0 q1 q2)) Q
def loop2 (A q0 : Nat) (Q : List Nat) : List Nat → (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → (List Nat → Bool) → Bool) (fun L k => k L) (fun q1 t ih L k =>
    loop3 A q0 q1 (q1 :: t) L fun L' => ih L' k) Q
def loop1 (A : Nat) (Q : List Nat) : List Nat → (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → (List Nat → Bool) → Bool) (fun L k => k L) (fun q0 t ih L k =>
    loop2 A q0 (q0 :: t) L fun L' => ih L' k) Q

/-! ### Stars -/
/-- all windows of a word are used; `Q` is the word of `cyc` plus `256 a` in every step -/
def used (A a : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih Q =>
    Bool.rec false (ih (Nat.shiftRight Q 2)) (bit A (Nat.add (Nat.land Q 255) (Nat.mul 256 a))))
/-- the word read backwards -/
def rev : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ R => R) (fun _ ih P R => ih (Nat.shiftRight P 2) (Nat.add (Nat.mul 4 R) (Nat.land P 3)))
/-- entry of a table with `w` bits and mask `m` -/
def tb (T w m i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul w i)) m
/-- the word that starts one letter later -/
def rot (h P : Nat) : Nat := Nat.add (Nat.shiftRight P 2) (Nat.shiftLeft (Nat.land P 3) (Nat.mul 2 (Nat.sub h 1)))
/-- the block of the label `a`, `s = 24576` bits -/
def blkS (s M a : Nat) : Nat := Nat.land (Nat.shiftRight M (Nat.mul s a)) (Nat.sub (Nat.pow 2 s) 1)
def blk (M a : Nat) : Nat := blkS 24576 M a
/-- One word `P` of a vertex of degree `h`. `Lb`: labels (8 bits), `B`: bound per label (32 bits), `V`: slack (16 bits), `u` its unit. -/
def leaf (T : CT) (Lb B V u h : Nat) (P C : Nat) : Bool :=
  force (tb Lb 8 255 P) fun a => force (cyc h P) fun Q => force (tb V 16 65535 P) fun v =>
    Bool.rec false (Bool.rec false (Bool.rec false
      (force (blk T.M a) fun Ma =>
        force (Nat.add (tb B 32 4294967295 a) (Nat.mul u v)) fun th => dp th Ma h Q 0 1099511627776 1099511627776 0)
      (used T.A a h Q))
      (Nat.beq v (tb V 16 65535 (rev h P 0))))
      (Nat.beq a (tb Lb 8 255 (rot h P)))
/-- the address read backwards -/
def flip (n : Nat) : Nat :=
  Nat.add (Nat.mul 64 (Nat.land n 3)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight n 2) 3)) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight n 4) 3))
    (Nat.add (Nat.land (Nat.shiftRight n 6) 3) (Nat.mul 256 (Nat.shiftRight n 8)))))
def bne (a b : Nat) : Bool := Nat.beq a b
/-- the corner values and the marks do not depend on the orientation -/
def symm (M A : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => force (ch M n) fun r => force (ch M (flip n)) fun s =>
    Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false ih (Nat.beq (bit A n).toNat (bit A (flip n)).toNat))
      (Nat.beq (ent r 0) (ent s 0))) (Nat.beq (ent r 24) (ent s 48))) (Nat.beq (ent r 72) (ent s 72)))

end T21.Cls
