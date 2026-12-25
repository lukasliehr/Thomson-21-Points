module

public import CAP.Interval.Kernel
public import CAP.Core.Force

/-! Kernel part for the reference configuration (`Init` only): value, two first derivatives and one second derivative in the
ten parameters, evaluated in balls. The entry `(k, l)` of the Hessian needs only the jet `(f, ∂ₖ f, ∂ₗ f, ∂ₖ ∂ₗ f)`, which has four
components for any number of parameters, and only the pairs of points that depend on the parameters `k` and `l`.
The formulas are generic in the arithmetic, the same definitions are read over the real numbers in `T21/RefJet.lean`. -/

@[expose] public section
namespace T21.Ref
open CAP CAP.Interval

/-- An arithmetic. -/
structure Ops (α : Type) where
  nat : Nat → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  inv : α → α
  sqrt : α → α

/-- Value, derivatives in the directions `k`, `l`, and the mixed second derivative. -/
structure HD (α : Type) where
  v : α
  a : α
  b : α
  c : α

section
variable {α : Type} (O : Ops α)
def hcst (c : α) : HD α := ⟨c, O.nat 0, O.nat 0, O.nat 0⟩
def hnat (n : Nat) : HD α := hcst O (O.nat n)
/-- A parameter with its derivatives. -/
def hvar (x : α) (da db : Nat) : HD α := ⟨x, O.nat da, O.nat db, O.nat 0⟩
def hadd (u w : HD α) : HD α := ⟨O.add u.v w.v, O.add u.a w.a, O.add u.b w.b, O.add u.c w.c⟩
def hsub (u w : HD α) : HD α := ⟨O.sub u.v w.v, O.sub u.a w.a, O.sub u.b w.b, O.sub u.c w.c⟩

/-- The derivatives of a product. -/
def mul1 (u w ui wi : α) : α := O.add (O.mul ui w) (O.mul u wi)
def mul2 (u w ui uj wi wj uij wij : α) : α :=
  O.add (O.add (O.mul uij w) (O.add (O.mul ui wj) (O.mul uj wi))) (O.mul u wij)
def hmul (u w : HD α) : HD α :=
  ⟨O.mul u.v w.v, mul1 O u.v w.v u.a w.a, mul1 O u.v w.v u.b w.b, mul2 O u.v w.v u.a u.b w.a w.b u.c w.c⟩

/-- The derivatives of a reciprocal, with `w = 1 / u` and `s = w ^ 2`. -/
def inv1 (s ui : α) : α := O.sub (O.nat 0) (O.mul ui s)
def inv2 (w s ui uj uij : α) : α := O.sub (O.mul (O.nat 2) (O.mul (O.mul ui uj) (O.mul s w))) (O.mul uij s)
def hinvAux (u : HD α) (w s : α) : HD α := ⟨w, inv1 O s u.a, inv1 O s u.b, inv2 O w s u.a u.b u.c⟩
def hinv (u : HD α) : HD α := hinvAux O u (O.inv u.v) (O.mul (O.inv u.v) (O.inv u.v))

/-- The derivatives of the square root `s`, with `w = 1 / (2 s)` and `z = 2 w ^ 2`. -/
def sqrt2J (w z ui uj uij : α) : α := O.sub (O.mul uij w) (O.mul z (O.mul ui (O.mul uj w)))
def hsqrtAux (u : HD α) (s w z : α) : HD α := ⟨s, O.mul u.a w, O.mul u.b w, sqrt2J O w z u.a u.b u.c⟩
def hsqrt (u : HD α) : HD α :=
  hsqrtAux O u (O.sqrt u.v) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))
    (O.mul (O.nat 2) (O.mul (O.inv (O.mul (O.nat 2) (O.sqrt u.v))) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))))
end

/-! ## Coordinates and parameters of the 21 points

The coordinate `m` of the direction `i` is `0`, `±1` or `±` a parameter. Its code is twice the symbol (0, 1, and `k + 2` for the
parameter `k`), plus 1 for the sign `-`. -/

def crdT : Nat := 4201547978165552422195347840387049921735492848957786532301306198766142936286265927873926990976
def crd (i m : Nat) : Nat := Nat.mod (Nat.shiftRight crdT (Nat.mul 5 (Nat.add (Nat.mul 3 i) m))) 32
def mskT : Nat := 51723336689556855019198327041330484260688950276074239498913793
/-- The parameters of the point `i`, one bit for each. -/
def msk (i : Nat) : Nat := Nat.mod (Nat.shiftRight mskT (Nat.mul 10 i)) 1024
/-- The pair `i, j` depends on both parameters `k`, `l`. -/
def meets (k l i j : Nat) : Bool := Nat.testBit (Nat.lor (msk i) (msk j)) k && Nat.testBit (Nat.lor (msk i) (msk j)) l
def dl (q k : Nat) : Nat := cond (Nat.beq q k) 1 0

/-! ## Balls -/

abbrev Ball := Nat × Nat × Bool

/-- Newton iteration for the witness of a square root. Its quality is tested by `sqrtB`. -/
noncomputable def root (n t : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) t (fun _ ih => frcN ih (fun s => Nat.div (Nat.add s (Nat.div n s)) 2))

/-- Precision `p`, bias `2 ^ (p + 20)`. -/
noncomputable def ballO (p B : Nat) : Ops Ball where
  nat n := (Nat.add B (Nat.shiftLeft n p), 0, true)
  add := fadd B
  sub := fsub B
  mul := fmul p B
  inv := finv p B
  sqrt x := fsqrt p B x (root (Nat.shiftLeft (Nat.sub x.1 B) p) (Nat.shiftLeft 1 (Nat.add p 1)) 14)

/-- `F x`, with `x` as numerals. -/
noncomputable def frcB {β : Type} (x : Ball) (F : Ball → β) : β :=
  frcN x.1 (fun b => frcN x.2.1 (fun r => Bool.rec (motive := fun _ => β) (F (b, r, false)) (F (b, r, true)) x.2.2))
/-- The jet with numerals. -/
noncomputable def hforce (u : HD Ball) : HD Ball :=
  frcB u.v fun v => frcB u.a fun a => frcB u.b fun b => frcB u.c fun c => ⟨v, a, b, c⟩

/-- The entry `q` of a list of balls. -/
noncomputable def pick (l : List Ball) : Nat → Ball :=
  List.rec (motive := fun _ => Nat → Ball) (fun _ => (0, 0, false))
    (fun x _ ih q => Nat.rec (motive := fun _ => Ball) x (fun q _ => ih q) q) l

section
variable (O : Ops Ball) (e : List Ball) (k l : Nat)
/-- The coordinate with the code `c`. -/
noncomputable def bx (c : Nat) : HD Ball :=
  frcN (Nat.div c 2) fun s =>
    (fun u : HD Ball => cond (Nat.beq (Nat.mod c 2) 1) (hforce (hsub O (hnat O 0) u)) u)
      (cond (Nat.ble 2 s) (frcN (Nat.sub s 2) fun q => hforce (hvar O (pick e q) (dl q k) (dl q l))) (hforce (hnat O s)))
noncomputable def bz (i m : Nat) : HD Ball := frcN (crd i m) fun c => bx O e k l c
/-- The reciprocal of the norm of the direction `i`. -/
noncomputable def brad (i : Nat) : HD Ball :=
  hforce (hinv O (hforce (hsqrt O (hforce (hadd O (hforce (hadd O (hforce (hmul O (bz O e k l i 0) (bz O e k l i 0)))
    (hforce (hmul O (bz O e k l i 1) (bz O e k l i 1))))) (hforce (hmul O (bz O e k l i 2) (bz O e k l i 2))))))))
/-- The inner product of the points `i`, `j`. -/
noncomputable def bdot (i j : Nat) : HD Ball :=
  hforce (hmul O (hforce (hmul O (brad O e k l i) (brad O e k l j)))
    (hforce (hadd O (hforce (hadd O (hforce (hmul O (bz O e k l i 0) (bz O e k l j 0)))
      (hforce (hmul O (bz O e k l i 1) (bz O e k l j 1))))) (hforce (hmul O (bz O e k l i 2) (bz O e k l j 2))))))
/-- The reciprocal of the chord. -/
noncomputable def bterm (i j : Nat) : HD Ball :=
  hforce (hinv O (hforce (hsqrt O (hforce (hsub O (hnat O 2) (hforce (hmul O (hnat O 2) (bdot O e k l i j))))))))
/-- The sum of `t i j` over the pairs `i < j < n` with `f i j`. -/
noncomputable def bsum (f : Nat → Nat → Bool) (t : Nat → Nat → Ball) (n : Nat) : Ball :=
  Nat.rec (motive := fun _ => Ball) (O.nat 0)
    (fun j ih => Nat.rec (motive := fun _ => Ball) ih
      (fun i s => cond (f i j) (frcB (O.add s (t i j)) fun b => b) s) j) n
/-- Value, gradient and Hessian of the energy. -/
noncomputable def eV : Ball := bsum O (fun _ _ => true) (fun i j => (bterm O e 0 0 i j).v) 21
noncomputable def eG : Ball := bsum O (meets k k) (fun i j => (bterm O e k k i j).a) 21
noncomputable def eH : Ball := bsum O (meets k l) (fun i j => (bterm O e k l i j).c) 21
end

/-- `x < n / d`. -/
def ltQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.mul d (Nat.add x.1 x.2.1)) (Nat.add (Nat.mul d B) (Nat.shiftLeft n p))
/-- `n / d < x`. -/
def gtQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.add (Nat.add (Nat.mul d B) (Nat.shiftLeft n p)) (Nat.mul d x.2.1)) (Nat.mul d x.1)
/-- `-x`. -/
def negB (B : Nat) (x : Ball) : Ball := fsub B (Nat.add B 0, 0, true) x
/-- `|x| < n / d`. -/
def absQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  ltQ p B x n d && ltQ p B (negB B x) n d
/-- `m / d - 100 < x < (m + r) / d - 100`. -/
def ivQ (p B : Nat) (x : Ball) (m r d : Nat) : Bool :=
  (fun y : Ball => gtQ p B y m d && ltQ p B y (Nat.add m r) d) (fadd B (Nat.add B (Nat.shiftLeft 100 p), 0, true) x)

/-- A test for all pairs `i < j < n`. -/
noncomputable def pairsAll (n : Nat) (f : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih => ih && Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i j) j) n
/-- A test for all `k < n`. -/
noncomputable def all1 (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => ih && f k) n

end T21.Ref
