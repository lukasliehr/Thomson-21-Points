module

public import T21.TwoPoly

/-! Polynomials packed into one integer: the value at a power of two and a bound for the sum of the
absolute values of the coefficients. Every operation is one operation on large numbers. The composite
polynomials of the certificates are written once for an arbitrary carrier `α`. -/

@[expose] public section
namespace T21.Two

structure PK where
  v : Int
  b : Nat

structure Ops (α : Type) where
  add : α → α → α
  mul : α → α → α
  smul : Int → α → α
  of : Poly → α

def horI (X : Int) : Poly → Int
  | [] => 0
  | a :: p => a + X * horI X p

def nrm : Poly → Nat
  | [] => 0
  | a :: p => a.natAbs + nrm p

def pk (X : Int) : Ops PK where
  add a b := ⟨a.v + b.v, a.b + b.b⟩
  mul a b := ⟨a.v * b.v, a.b * b.b⟩
  smul c a := ⟨c * a.v, c.natAbs * a.b⟩
  of p := ⟨horI X p, nrm p⟩

/-- The first `n` coefficients, and whether nothing is left. -/
def unp (X H : Int) : Nat → Int → Poly × Bool
  | 0, v => ([], v == 0)
  | n + 1, v =>
    match (v + H) % X - H with
    | d => match unp X H n ((v - d) / X) with
      | (l, ok) => (d :: l, ok)

/-- The bound allows to read the coefficients. -/
def small (H : Int) (a : PK) : Bool := decide ((a.b : Int) < H)

section generic
variable {α : Type} (o : Ops α)

def linO : List Int → List Poly → α
  | c :: cs, p :: ps => o.add (o.smul c (o.of p)) (linO cs ps)
  | _, _ => o.of []

/-- As `hom`, for polynomials over an arbitrary carrier. -/
def homO (A B : α) : Poly → α × α
  | [] => (o.of [], o.of [1])
  | c :: l =>
    match homO A B l with
    | (h, w) => match o.mul B w with
      | w' => (o.add (o.smul c w') (o.mul A h), w')

end generic

/-- The coefficients of a packed polynomial are nonnegative and the first is positive. -/
def posPK (X H : Int) (n : Nat) (a : PK) : Bool :=
  small H a && match unp X H n a.v with
    | (l, ok) => ok && posList l

/-- As `posCuts`, with packed polynomials. -/
def posCutsK (X H : Int) (n : Nat) (p : Poly) (d : Int) : Int → List Int → Bool
  | a, [] => posPK X H n (homO (pk X) ((pk X).of [a]) ((pk X).of [d]) p).1
  | a, b :: l => decide (a < b) &&
      (posPK X H n (homO (pk X) ((pk X).of [a, b]) ((pk X).of [d, d]) p).1 && posCutsK X H n p d b l)

/-- Positivity of a packed polynomial on `[a/d, last/d]`. -/
def posOn (X H : Int) (n : Nat) (q : PK) (d a : Int) (cuts : List Int) : Bool :=
  small H q && match unp X H n q.v with
    | (l, ok) => ok && posCutsK X H (n + 1) l d a cuts

end T21.Two
