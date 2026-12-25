module

public import CAP.Core.Force
public import CAP.Core.Packed

/-! Kernel part of the positivity certificate of the stationary comparison (`Init` only). The polynomials are written
once for every arithmetic; the kernel evaluates them at powers of two, and `T21/RefCertS.lean` reads them over the
integer polynomials and over the real numbers. -/

@[expose] public section
namespace T21.Ref.Cert
open CAP

/-- An arithmetic. The field `bind` evaluates its argument once. -/
structure Ar (α : Type) where
  int : Int → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  bind : α → (α → α) → α

/-- `F v` with the value of `v` as a numeral. -/
noncomputable def frcZ (v : Int) (F : Int → Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun n => frcN n fun m => F (Int.ofNat m)) (fun n => frcN n fun m => F (Int.negSucc m)) v

noncomputable def intAr : Ar Int := ⟨fun z => z, Int.add, Int.sub, Int.mul, frcZ⟩

/-- Three coordinates. -/
structure V3 (α : Type) where
  x : α
  y : α
  z : α

/-- The signed number of `a` bits in slot `i` of width `w`. -/
def dec (w a z i : Nat) : Int := Int.sub (Int.ofNat (Nat.land (slot w z i) (mask a))) (Int.ofNat (Nat.pow 2 (Nat.sub a 1)))
def pw (k : Nat) : Int := Int.ofNat (Nat.pow 2 k)

section
variable {α : Type} (A : Ar α)

def zero3 : V3 α := ⟨A.int (Int.ofNat 0), A.int (Int.ofNat 0), A.int (Int.ofNat 0)⟩
def sq3 (u : V3 α) : α := A.add (A.add (A.mul u.x u.x) (A.mul u.y u.y)) (A.mul u.z u.z)
def add3 (u v : V3 α) : V3 α := ⟨A.add u.x v.x, A.add u.y v.y, A.add u.z v.z⟩
def sub3 (u v : V3 α) : V3 α := ⟨A.sub u.x v.x, A.sub u.y v.y, A.sub u.z v.z⟩
def dot3 (u v : V3 α) : α := A.add (A.add (A.mul u.x v.x) (A.mul u.y v.y)) (A.mul u.z v.z)
def cst3 (c : V3 Int) : V3 α := ⟨A.int c.x, A.int c.y, A.int c.z⟩
def cross3 (u v : V3 α) : V3 α :=
  ⟨A.sub (A.mul u.y v.z) (A.mul u.z v.y), A.sub (A.mul u.z v.x) (A.mul u.x v.z), A.sub (A.mul u.x v.y) (A.mul u.y v.x)⟩

/-- `∑ₖ c (i + k) * mₖ` for the list `m` and the signed slots `c` of `z`. -/
noncomputable def dots (w a z : Nat) (m : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => A.int (Int.ofNat 0))
    (fun f _ ih i => A.add (A.mul (A.int (dec w a z i)) f) (ih (Nat.add i 1))) m

/-- `f 0 + … + f (n - 1)`. -/
noncomputable def sumN (f : Nat → α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) (A.int (Int.ofNat 0)) (fun k ih => A.add ih (f k)) n

/-- The nine functions `x, y, z, xx, xy, xz, yy, yz, zz` of a point. -/
def mon9 (u : V3 α) (k : List α → α) : α :=
  A.bind (A.mul u.x u.x) fun a => A.bind (A.mul u.x u.y) fun b => A.bind (A.mul u.x u.z) fun c =>
  A.bind (A.mul u.y u.y) fun d => A.bind (A.mul u.y u.z) fun e => A.bind (A.mul u.z u.z) fun f =>
  k [u.x, u.y, u.z, a, b, c, d, e, f]

/-- The nine products of the coordinates of two points. -/
def prod9 (u v : V3 α) (k : List α → α) : α :=
  A.bind (A.mul u.x v.x) fun a => A.bind (A.mul u.x v.y) fun b => A.bind (A.mul u.x v.z) fun c =>
  A.bind (A.mul u.y v.x) fun d => A.bind (A.mul u.y v.y) fun e => A.bind (A.mul u.y v.z) fun f =>
  A.bind (A.mul u.z v.x) fun g => A.bind (A.mul u.z v.y) fun h => A.bind (A.mul u.z v.z) fun i =>
  k [a, b, c, d, e, f, g, h, i]

/-- `∑ₜ (row t of z) ^ 2` for rows of length `n`. -/
noncomputable def sqs (w z n r : Nat) (m : List α) : α :=
  sumN A (fun t => A.bind (dots A w w z m (Nat.mul n t)) fun l => A.mul l l) r

end

/-- The data of a point: the coordinates with the factor `2 ^ 34`, the nine numbers of the multiplier, and the point in the three soft
vectors, with the factor `2 ^ 34`. -/
structure PtD where
  x : V3 Int
  u : Nat
  s : Nat → V3 Int

/-- The data of a pair: the eleven coefficients; the nine squares of 27 numbers, followed by the eighteen multipliers of
the relations and by the six rows of the multiplier of the upper bound of the chord; the constant of this bound; the nine
rows of the block of the global matrix. -/
structure PrD where
  b : Nat
  y : Nat
  c : Nat
  k : Nat → Nat

/-- The slot width of the global matrix and the exponent of its offset; the soft penalty with the factor `2 ^ 20`. -/
structure Wd where
  w : Nat
  a : Nat
  kap : Int

section
variable {α : Type} (A : Ar α)

/-- `2 ^ 171 * pol b p q L`. -/
noncomputable def polP (b : Nat) (xi xj : V3 Int) (u v : V3 α) : α :=
  A.bind (dot3 A (cst3 A (sub3 intAr xi xj)) (sub3 A u v)) fun p =>
  A.bind (sq3 A (sub3 A u v)) fun q => A.bind (sq3 A (add3 A u v)) fun l => A.bind (A.mul p p) fun r =>
  A.add (A.add
    (A.mul q (A.add (A.add (A.add (A.int (Int.mul (dec 44 44 b 0) (pw 137))) (A.mul (A.int (Int.mul (dec 44 44 b 2) (pw 103))) p))
      (A.mul (A.int (Int.mul (dec 44 44 b 4) (pw 137))) q)) (A.mul (A.int (Int.mul (dec 44 44 b 5) (pw 69))) r)))
    (A.mul r (A.add (A.add (A.int (Int.mul (dec 44 44 b 1) (pw 69))) (A.mul (A.int (Int.mul (dec 44 44 b 3) (pw 35))) p))
      (A.mul (A.int (Int.mul (dec 44 44 b 6) (pw 1))) r))))
    (A.mul l (A.add (A.add (A.add (A.int (Int.mul (dec 44 44 b 7) (pw 136))) (A.mul (A.int (Int.mul (dec 44 44 b 8) (pw 102))) p))
      (A.mul (A.int (Int.mul (dec 44 44 b 9) (pw 136))) q)) (A.mul (A.int (Int.mul (dec 44 44 b 10) (pw 68))) r)))

/-- `2 ^ 34 * (|u|² + 2 x · u)`, which is almost zero for a displacement on the sphere. -/
def relP (x : V3 Int) (u : V3 α) : α := A.add (A.mul (A.int (pw 34)) (sq3 A u)) (A.mul (A.int (pw 1)) (dot3 A (cst3 A x) u))

/-- The multiplier `∑ₜ (Uₜ · u) ^ 2` of a point, with the factor `2 ^ 48`. -/
noncomputable def nuP (U : Nat) (u : V3 α) : α := sqs A 32 U 3 3 [u.x, u.y, u.z]

/-- `hi² - |xᵢ - xⱼ + u - v|²` with the constant `c / 2 ^ 34 ≈ hi² - |xᵢ - xⱼ|²`, times `2 ^ 99`. -/
noncomputable def winP (c : Nat) (xi xj : V3 Int) (u v : V3 α) : α :=
  A.sub (A.sub (A.int (Int.mul (Int.ofNat c) (pw 65))) (A.mul (A.int (pw 66)) (dot3 A (cst3 A (sub3 intAr xi xj)) (sub3 A u v))))
    (A.mul (A.int (pw 99)) (sq3 A (sub3 A u v)))

/-- The multiplier of this bound, times `2 ^ 72`: six squares of six numbers. -/
noncomputable def sigP (y : Nat) (u v : V3 α) : α :=
  sumN A (fun t => A.bind (dots A 44 44 y [u.x, u.y, u.z, v.x, v.y, v.z] (Nat.add 261 (Nat.mul 6 t))) fun l => A.mul l l) 6

/-- The products of a displacement with the three soft vectors, with the factor `2 ^ 34`. -/
def so3 (p : PtD) (u : V3 α) : V3 α := ⟨dot3 A (cst3 A (p.s 0)) u, dot3 A (cst3 A (p.s 1)) u, dot3 A (cst3 A (p.s 2)) u⟩

/-- `∑ₘ fₘ * (row m of the block) · g`, with the rows given by `r`. -/
noncomputable def quad (W : Wd) (r : Nat → Nat) (g : List α) (f : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => A.int (Int.ofNat 0))
    (fun h _ ih i => A.add (A.mul h (frcN (r i) fun z => dots A W.w W.a z g 0)) (ih (Nat.add i 1))) f

/-- `∑_{m ≤ n} X m n * fₘ * fₙ`, with the rows from the diagonal given by `r`. -/
noncomputable def tri (W : Wd) (r : Nat → Nat) (f : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => A.int (Int.ofNat 0))
    (fun h t ih i => A.add (A.mul h (frcN (r i) fun z => dots A W.w W.a z (List.cons h t) 0)) (ih (Nat.add i 1))) f

/-- The polynomial of a pair with all terms of the certificate, times `2 ^ 171`. -/
noncomputable def zP (W : Wd) (p q : PtD) (e : PrD) (u v : V3 α) : α :=
  mon9 A u fun fu => mon9 A v fun fv => prod9 A u v fun uv =>
  A.sub (A.add (A.add (A.add (polP A e.b p.x q.x u v)
      (A.mul (A.int (pw 123)) (A.add (A.mul (nuP A p.u u) (sq3 A v)) (A.mul (nuP A q.u v) (sq3 A u)))))
      (A.mul (A.int (pw 123)) (dot3 A (cross3 A (cst3 A p.x) u) (cross3 A (cst3 A q.x) v))))
      (A.mul (A.int (Int.mul W.kap (pw 84))) (dot3 A (so3 A p u) (so3 A q v))))
    (A.add (A.add (A.mul (A.int (pw 99)) (sqs A 44 e.y 27 9 (fu ++ (fv ++ uv))))
      (A.mul (A.int (pw 103)) (A.add (A.mul (relP A p.x u) (dots A 44 44 e.y uv 243)) (A.mul (relP A q.x v) (dots A 44 44 e.y uv 252)))))
      (A.add (A.mul (A.int (pw 137)) (quad A W e.k fv fu 0)) (A.mul (winP A e.c p.x q.x u v) (sigP A e.y u v))))

/-- The part of a pair polynomial that depends on both points. -/
noncomputable def hP (W : Wd) (p q : PtD) (e : PrD) (u v : V3 α) : α :=
  A.sub (A.sub (zP A W p q e u v) (zP A W p q e u (zero3 A))) (zP A W p q e (zero3 A) v)

/-- The terms of a point: `R2 / 2 ^ 16` bounds the mass and `la / 2 ^ 20` is the margin. -/
noncomputable def ptP (W : Wd) (R2 la : Int) (p : PtD) (k : Nat → Nat) (u : V3 α) : α :=
  mon9 A u fun fu =>
  A.bind (relP A p.x u) fun r => A.bind (sq3 A u) fun s => A.bind (nuP A p.u u) fun n =>
  A.sub (A.add (A.add (A.mul (A.int (pw 122)) (A.add (A.mul r r) (sq3 A (cross3 A (cst3 A p.x) u))))
      (A.mul n (A.sub (A.mul (A.int (pw 123)) s) (A.int (Int.mul R2 (pw 107))))))
      (A.mul (A.int (Int.mul W.kap (pw 83))) (sq3 A (so3 A p u))))
    (A.add (A.mul (A.int (Int.mul la (pw 151))) s) (A.mul (A.int (pw 137)) (tri A W k fu 0)))

/-- The one-point polynomial of the point `i`: its own terms and the parts of all pairs. -/
noncomputable def onP (W : Wd) (R2 la : Int) (P : Nat → PtD) (E : Nat → Nat → PrD) (K : Nat → Nat → Nat) (i : Nat) (u : V3 α) : α :=
  A.add (ptP A W R2 la (P i) (K i) u)
    (sumN A (fun j => cond (Nat.blt i j) (zP A W (P i) (P j) (E i j) u (zero3 A))
      (cond (Nat.blt j i) (zP A W (P j) (P i) (E j i) (zero3 A) u) (A.int (Int.ofNat 0)))) 21)
end

/-- All `N` signed digits of width `w` of `z` are in `[-2 ^ (t - 1), 2 ^ (t - 1))`. -/
noncomputable def small (w t N : Nat) (z : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun n => frcN n fun n => Nat.beq (Nat.land n (Nat.mul (Nat.sub (Nat.pow 2 w) (Nat.pow 2 t)) (ones w N))) 0 &&
      Nat.beq (Nat.shiftRight n (Nat.mul w N)) 0)
    (fun _ => false) (Int.add z (Int.ofNat (Nat.mul (Nat.pow 2 (Nat.sub t 1)) (ones w N))))

/-- Powers of two at the positions of the variables. -/
def at3 (w a b c : Nat) : V3 Int := ⟨pw (Nat.mul w a), pw (Nat.mul w b), pw (Nat.mul w c)⟩

/-! ## The data of a certificate -/

/-- The data of one certificate. -/
structure Dat where
  /-- the coordinates of the table with the factor `2 ^ 34`, in slots of 37 bits -/
  x : Nat
  /-- the class of the pair `(i, j)` in slot `21 * i + j` of 8 bits -/
  o : Nat
  /-- the lower ends of the intervals for the chords of the classes, with the factor `2 ^ 20`, in slots of 24 bits -/
  s : Nat
  /-- the three soft vectors with the factor `2 ^ 34`, in slots of 37 bits -/
  v : Nat
  /-- the point multipliers -/
  u : Nat
  /-- the coefficients of the pair polynomials, for the classes of pairs -/
  b : Nat
  /-- the squares and multipliers of the pairs `(i, j)`, `j = i + 1, …, 20` -/
  y : Nat → Nat
  /-- the constants of the upper bounds of the chords, for the classes of pairs -/
  c : Nat
  /-- the packed upper triangle of the global matrix of order 189 -/
  rows : Nat
  W : Wd
  R2 : Int
  la : Int

noncomputable def pt37 (z k : Nat) : V3 Int := ⟨dec 37 37 z k, dec 37 37 z (Nat.add k 1), dec 37 37 z (Nat.add k 2)⟩
/-- The point `i` of the table. -/
noncomputable def xP (D : Dat) (i : Nat) : V3 Int := pt37 D.x (Nat.mul 3 i)
/-- The point `i` of the soft vector `a`. -/
noncomputable def sP (D : Dat) (i a : Nat) : V3 Int := pt37 D.v (Nat.add (Nat.mul 63 a) (Nat.mul 3 i))
noncomputable def cls (D : Dat) (i j : Nat) : Nat := slot 8 D.o (Nat.add (Nat.mul 21 i) j)
noncomputable def sN (D : Dat) (c : Nat) : Nat := slot 24 D.s c
end T21.Ref.Cert
