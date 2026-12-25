module

public import T21.RefCertK

/-! The data of the points and pairs of a certificate, and the checks of its polynomials. -/

@[expose] public section
namespace T21.Ref.Cert
section
variable (D : Dat)
noncomputable def ptD (i : Nat) : PtD := ⟨xP D i, CAP.slot 288 D.u i, sP D i⟩
/-- The slot of the diagonal entry of row `a`. -/
def offM (a : Nat) : Nat := Nat.sub (Nat.mul a 189) (Nat.div (Nat.mul a (Nat.sub a 1)) 2)
/-- `k` slots of row `a`, from the column `b`. -/
noncomputable def cutM (a b k : Nat) : Nat :=
  Nat.land (Nat.shiftRight D.rows (Nat.mul D.W.w (Nat.add (offM a) (Nat.sub b a)))) (CAP.mask (Nat.mul D.W.w k))
noncomputable def prD (i j : Nat) : PrD :=
  ⟨CAP.slot 484 D.b (cls D i j), CAP.slot 13068 (D.y i) (Nat.sub (Nat.sub j i) 1), CAP.slot 40 D.c (cls D i j), fun m => cutM D (Nat.add (Nat.mul 9 i) m) (Nat.mul 9 j) 9⟩
noncomputable def diD (i m : Nat) : Nat := cutM D (Nat.add (Nat.mul 9 i) m) (Nat.add (Nat.mul 9 i) m) (Nat.sub 9 m)

/-- The part of the pair polynomial that depends on both points has only small coefficients. -/
noncomputable def mixOk (i j : Nat) : Bool :=
  small 216 145 1077 (hP intAr D.W (ptD D i) (ptD D j) (prD D i j) (at3 216 17 36 44) (at3 216 75 193 269))
/-- The one-point polynomial has only small coefficients. -/
noncomputable def oneOk (i : Nat) : Bool :=
  small 216 145 101 (onP intAr D.W D.R2 D.la (ptD D) (prD D) (diD D) i (at3 216 1 5 25))

end
end T21.Ref.Cert
