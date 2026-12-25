module

public import T21.TwoPoly

/-! Polynomials for the inner products of the shift vectors at one or two marked points.
A pair `(E, O)` stands for the function `E(cos φ) + sin φ * O(cos φ)`. -/

@[expose] public section
namespace T21.Two

def psi (q : Poly) : Nat → Poly × Poly
  | 0 => (q, [])
  | 1 => ([], der q)
  | 2 => (mul [1, 0, -1] (der (der q)), [])
  | 3 => ([], mul [1, 0, -1] (der (der (der q))))
  | _ => ([], [])

/-- The derivative with respect to `φ`. -/
def dC (f : Poly × Poly) : Poly × Poly :=
  (sub (0 :: f.2) (mul [1, 0, -1] (der f.2)), smul (-1) (der f.1))

/-- The shift of order `k` in terms of the derivatives of order `i` along the circle. -/
def mat (n : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => n * (n + 1)
  | 2, 2 => 2
  | 3, 1 => 3 * (n * (n + 1)) - 2
  | 3, 3 => 4
  | _, _ => 0

def lin4 (a b c d : Int) (f : Poly × Poly) : Poly × Poly :=
  match dC f with
  | f1 => match dC f1 with
    | f2 => match dC f2 with
      | f3 => (add (add (smul a f.1) (smul b f1.1)) (add (smul c f2.1) (smul d f3.1)),
          add (add (smul a f.2) (smul b f1.2)) (add (smul c f2.2) (smul d f3.2)))

/-- Inner products of the shifts of orders `k` and `j` at the same point. -/
def sameP (n : Int) (q : Poly) (k j : Nat) : Poly × Poly :=
  lin4 (mat n j 0) (mat n j 1) (mat n j 2) (mat n j 3) (psi q k)

/-- Inner products of the shifts of orders `k` and `j` at two points that point to each other. -/
def crossP (n : Int) (q : Poly) (k j : Nat) : Poly × Poly :=
  lin4 (mat n j 0) (-mat n j 1) (mat n j 2) (-mat n j 3) (psi q k)

end T21.Two
