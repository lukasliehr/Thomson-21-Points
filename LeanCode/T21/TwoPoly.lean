module

public import Init

/-! Integer polynomials in one variable as coefficient lists, for kernel evaluation. -/

@[expose] public section
namespace T21.Two

abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : Int) : Poly → Poly
  | [] => []
  | a :: p => c * a :: smul c p

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- The derivative. -/
def der : Poly → Poly
  | [] => []
  | _ :: p =>
    match p with
    | [] => []
    | _ :: _ => add p (0 :: der p)

def sub (p q : Poly) : Poly := add p (smul (-1) q)

/-- `(∑ p_k A^k B^(L-k), B^L)` for a list of length `L`. -/
def hom (A B : Poly) : Poly → Poly × Poly
  | [] => ([], [1])
  | c :: l =>
    match hom A B l with
    | (h, w) =>
      match mul B w with
      | w' => (add (smul c w') (mul A h), w')

def isZero (p : Poly) : Bool := p.all fun c => c == 0

/-- `∑ c_l p_l`. -/
def lin : List Int → List Poly → Poly
  | c :: cs, p :: ps => add (smul c p) (lin cs ps)
  | _, _ => []

/-- All coefficients are nonnegative and the first is positive. -/
def posList : Poly → Bool
  | [] => false
  | c :: l => decide (0 < c) && l.all fun c => decide (0 ≤ c)

/-- Positivity on `[a/d, last/d]` by the Bernstein coefficients on the consecutive intervals. -/
def posCuts (p : Poly) (d : Int) : Int → List Int → Bool
  | a, [] => posList (hom [a] [d] p).1
  | a, b :: l => decide (a < b) && (posList (hom [a, b] [d, d] p).1 && posCuts p d b l)

/-- The last cut point. -/
def last (a : Int) : List Int → Int
  | [] => a
  | b :: l => last b l

end T21.Two
