module

public import CAP.Core.Force
public import CAP.Core.Packed

/-! **A definite matrix without a stored factor** (`Init` only). The matrix of order `n` is one number: the lane `n i + j` (width `w`) holds
the entry `(i, j)`, `i ≤ j`, plus `2 ^ z`; the lanes with `j < i` are not read as entries. One step of the elimination of Cholesky is one
multiplication of the column by the row. The rounded factor is computed on the way; it need not be right, because every step tests that the
rest of the row is below `2 ^ e`. The soundness is in `T21/PackPsd.lean`. -/

@[expose] public section
namespace T21.Pd
open CAP

/-- Order, lane width, bits of the entries, bits of the factor, exponent of the offset, exponent of the tolerance; for the approximate
square root: the exponent of the reciprocals, the starting value and the number of Newton steps. -/
structure Par where
  n : Nat
  w : Nat
  z : Nat
  t : Nat
  h : Nat
  e : Nat
  s : Nat
  x : Nat
  c : Nat

def p2 (k : Nat) : Nat := Nat.pow 2 k

/-- The conditions on the parameters: no lane overflows. -/
def parOk (P : Par) : Bool :=
  Nat.ble 2 P.n && Nat.ble 1 P.t && Nat.ble (Nat.add P.z 1) P.w && Nat.ble (Nat.add P.e 1) P.w &&
  Nat.ble (Nat.add (Nat.mul P.n (p2 (Nat.mul 2 P.t))) (p2 P.z)) (p2 P.h) &&
  Nat.ble (Nat.add (Nat.add (p2 P.h) (p2 P.z)) (Nat.add (Nat.mul (Nat.add (Nat.mul 2 P.n) 1) (p2 (Nat.mul 2 P.t))) (p2 (Nat.add P.e 1)))) (p2 (Nat.sub P.w 1))

/-- The square root of `p`, approximately. -/
noncomputable def root (p x c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun _ y => frcN y fun y => Nat.shiftRight (Nat.add y (Nat.div p y)) 1) c

/-- `(r - Z) ν / 2 ^ s + O` in the lanes of `o`, which have the double width. -/
noncomputable def half (Z O TM s r nu o : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul r nu) (Nat.mul o (Nat.shiftLeft O s))) (Nat.mul o (Nat.mul Z nu))) s) (Nat.mul o TM)

section
variable (w W s x c M O O2 Z TM HM E D HF ev : Nat)
/-- The row of the factor, approximately, for the row `r` of the matrix with the offset `Z`. -/
noncomputable def apx (on r : Nat) : Nat :=
  frcN (Nat.div (Nat.shiftLeft 1 s) (root (Nat.sub (Nat.land r M) (Nat.add Z (Nat.mul 2 D))) x c)) fun nu =>
  frcN (Nat.sub r (Nat.mul 2 D)) fun r =>
    Nat.add (half Z O TM s (Nat.land r ev) nu (Nat.land on ev))
      (Nat.shiftLeft (half Z O TM s (Nat.land (Nat.shiftRight r w) ev) nu (Nat.land (Nat.shiftRight on w) ev)) w)

/-- `m` steps. `on`, `sp`, `cm` are the ones, the ones with the distance `W - w` and the masks of the first column; `B` is the matrix with the
offset `2 ^ h`, without the correction by the sums `S` of the rows of the factor; `hc` the offset. -/
noncomputable def go (m : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ _ _ => true)
    (fun _ ih on sp cm B S hc =>
      frcN (Nat.add (Nat.add (Nat.land B (Nat.mul M on)) (Nat.mul O S)) (Nat.mul (Nat.mul O (Nat.land S M)) on)) fun X0 =>
      frcN (Nat.land (apx w s x c M O Z TM D ev on (Nat.sub X0 (Nat.mul (Nat.sub hc Z) on))) (Nat.mul TM on)) fun T =>
      frcN (Nat.sub (Nat.land T M) O) fun l =>
      frcN (Nat.add X0 (Nat.mul (Nat.add E (Nat.mul l O)) on)) fun X =>
      frcN (Nat.add (Nat.mul l T) (Nat.mul hc on)) fun Y =>
      frcN (Nat.sub X Y) fun r =>
      and (Nat.ble O (Nat.land T M)) (and (Nat.ble Y X)
      (and (Nat.beq (Nat.land (Nat.shiftRight r w) (Nat.mul HM (Nat.shiftRight on w))) 0)
      (and (Nat.ble D (Nat.land r M)) (and (Nat.blt (Nat.land r M) HF)
      (ih (Nat.shiftRight on w) (Nat.shiftRight sp (Nat.sub W w)) (Nat.shiftRight cm W)
        (Nat.shiftRight (Nat.sub B (Nat.mul (Nat.land (Nat.mul T sp) cm) T)) (Nat.add W w))
        (Nat.shiftRight (Nat.add S T) w) (Nat.add hc O2))))))) m
end

/-- **The test**: the matrix is definite. -/
noncomputable def pd (P : Par) (A : Nat) : Bool :=
  and (parOk P) (
  frcN (Nat.mul P.w P.n) fun W => frcN (mask P.w) fun M => frcN (p2 (Nat.sub P.t 1)) fun O => frcN (Nat.mul O O) fun O2 =>
  frcN (p2 P.z) fun Z => frcN (mask P.t) fun TM => frcN (Nat.sub (p2 P.w) (p2 (Nat.add P.e 1))) fun HM => frcN (p2 P.e) fun E =>
  frcN (Nat.mul (Nat.add P.n 1) E) fun D => frcN (p2 (Nat.sub P.w 1)) fun HF =>
  frcN (Nat.mul (ones (Nat.mul 2 P.w) (Nat.div (Nat.add P.n 1) 2)) M) fun ev =>
  frcN (ones P.w (Nat.mul P.n P.n)) fun al =>
  frcN (ones P.w P.n) fun on => frcN (ones (Nat.sub W P.w) P.n) fun sp => frcN (Nat.mul TM (ones W P.n)) fun cm =>
  and (Nat.beq (Nat.land A (Nat.mul (Nat.sub (p2 P.w) (p2 (Nat.add P.z 1))) al)) 0)
    (frcN (Nat.add A (Nat.mul (Nat.sub (p2 P.h) Z) al)) fun B =>
      go P.w W P.s P.x P.c M O O2 Z TM HM E D HF ev P.n on sp cm B 0 (p2 P.h)))
end T21.Pd
