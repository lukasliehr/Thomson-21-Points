module

public import T21.FaceKernel4

/-! # Checker for the tables of the Legendre polynomials

All derivatives of `P_n` at the point `Z / 2^15` are computed downwards from the leading coefficient by the differential equation;
the numbers are exact multiples of `1 / S`, `S = 2^544`, and `OO = 2^800` is added to them. A bound of the next derivative on the interval
of half width `δ / 2^15` is carried along. The meaning is proved in `T21/FaceLeg.lean`. -/

@[expose] public section
namespace T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

def SS : Nat := Nat.pow 2 544
def OO : Nat := Nat.pow 2 800
/-- One step: `d` with `d m + α o + β b = α a + (β + m) o`. -/
noncomputable def st (α β m o a b : Nat) (f : Nat → Bool) : Bool :=
  force (Nat.div ((α *' a +' (β +' m) *' o) -' (α *' o +' β *' b)) m) fun d =>
    Bool.rec false (f d) (Nat.beq (d *' m +' (α *' o +' β *' b)) (α *' a +' (β +' m) *' o))
/-- From the derivatives `a, b` of orders `lo + j`, `lo + j + 1` and the bound `B` of the second one down to the order `lo`. -/
noncomputable def lg (o n Z δ lo : Nat) (f : Nat → Nat → Bool) (j : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun a _ B => f a B) (fun j ih a b B =>
    st (2 *' (lo +' j +' 1) *' Z *' 32768) (1073741824 -' Z *' Z) ((n -' (lo +' j)) *' (n +' (lo +' j) +' 1) *' 1073741824) o a b fun d =>
      ih d a (((a -' o) +' (o -' a)) +' (Nat.div (δ *' B) 32768 +' 1))) j
theorem lg_succ (o n Z δ lo : Nat) (f : Nat → Nat → Bool) (j a b B : Nat) : lg o n Z δ lo f (j + 1) a b B =
    st (2 *' (lo +' j +' 1) *' Z *' 32768) (1073741824 -' Z *' Z) ((n -' (lo +' j)) *' (n +' (lo +' j) +' 1) *' 1073741824) o a b fun d =>
      lg o n Z δ lo f j d a (((a -' o) +' (o -' a)) +' (Nat.div (δ *' B) 32768 +' 1)) := rfl
/-- `∏_{j<k} (n-j)(n+j+1)` and `∏_{j<k} 2(j+1)`. -/
def tpA (n k : Nat) : Nat := Nat.rec 1 (fun j x => x *' ((n -' j) *' (n +' j +' 1))) k
def tpB (k : Nat) : Nat := Nat.rec 1 (fun j x => x *' (2 *' (j +' 1))) k
/-- The derivative of order `n` times `S`, plus the offset, after a test. -/
noncomputable def tpK (n : Nat) (f : Nat → Bool) : Bool :=
  force (tpB n) fun b => force (SS *' tpA n n) fun a => force (Nat.div a b) fun q => Nat.beq (q *' b) a && force (q +' OO) f

/-- Values `P_n + 1 ≤ p / 2^24`, `-P_n + 1 ≤ q / 2^24` at the point `x / 2^14`. -/
noncomputable def valOne (x n p q : Nat) : Bool :=
  tpK n fun t => lg OO n (2 *' x) 0 0 (fun a _ => Nat.ble ((a +' SS) *' 16777216) (p *' SS +' OO *' 16777216) &&
    Nat.ble ((OO +' SS) *' 16777216) (q *' SS +' a *' 16777216)) n t OO 0
/-- Curvatures of `-P_n` and `P_n` on `[x, y] / 2^14`. -/
noncomputable def curOne (x y n p q : Nat) : Bool :=
  match n with
  | 0 => Nat.ble 16777216 p && Nat.ble 16777216 q
  | 1 => Nat.ble 16777216 p && Nat.ble 16777216 q
  | n + 2 => tpK (n + 2) fun t => lg OO (n + 2) (x +' y) (y -' x) 2 (fun a B =>
      force ((y -' x) *' (y -' x)) fun w => force (SS *' 1180591620717411303424 +' (y -' x) *' B *' w *' 16777216) fun u =>
        Nat.ble (u +' OO *' (w *' 549755813888)) (p *' SS *' 70368744177664 +' a *' (w *' 549755813888)) &&
        Nat.ble (u +' a *' (w *' 549755813888)) (q *' SS *' 70368744177664 +' OO *' (w *' 549755813888))) n t OO 0

/-- The test `f n p q` for all entries of two lists. -/
noncomputable def two (f : Nat → Nat → Nat → Bool) (P : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun p _ ih Q n =>
    List.rec (motive := fun _ => Bool) true (fun q Q _ => Bool.rec false (force (n +' 1) (ih Q)) (f n p q)) Q) P
theorem two_cons (f : Nat → Nat → Nat → Bool) (p q : Nat) (P Q : List Nat) (n : Nat) : two f (p :: P) (q :: Q) n =
    Bool.rec false (two f P Q (n +' 1)) (f n p q) := rfl
structure LR where
  (x : Nat)
  (P Q : List Nat)
def lenOK (L : List Nat) : Bool := Nat.beq L.length 70
noncomputable def rowOK (r : LR) : Bool := lenOK r.P && (lenOK r.Q && two (valOne r.x) r.P (r.P.drop 35) 0)
noncomputable def intOK (r r' : LR) : Bool := Nat.blt r.x r'.x && two (curOne r.x r'.x) r.Q (r.Q.drop 35) 0
def lrS (r : Row) : LR := ⟨r.x, r.P, r.Q⟩
def lrL (r : RowL) : LR := ⟨r.x, r.P, r.Q⟩
end T21.Face.K
