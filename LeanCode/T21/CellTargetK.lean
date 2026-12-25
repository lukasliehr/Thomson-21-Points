module
public import T21.CellStepK
@[expose] public section
namespace T21.Ref.Cell.Target
open CAP
structure Cert where
  den : Nat
  w : Nat
  mat : Nat
  perm : Nat
  inv : Nat
  errs : Nat
  e : Nat
noncomputable def Cert.a (z : Cert) (k j : Nat) := slot z.w z.mat (3*k+j)
noncomputable def Cert.pi (z : Cert) (i : Nat) := slot 5 z.perm i
noncomputable def Cert.ii (z : Cert) (i : Nat) := slot 5 z.inv i
noncomputable def Cert.err (z : Cert) (i k : Nat) := slot 24 z.errs (3*i+k)
noncomputable def code (X i k : Nat) := slot 37 X (3*i+k)
noncomputable def rows (z : Cert) (k : Nat) := z.a k 0 + z.a k 1 + z.a k 2
noncomputable def dp (f g : Nat → Nat) := f 0 * g 0 + f 1 * g 1 + f 2 * g 2
noncomputable def ort (z : Cert) (j k : Nat) :=
  dp (z.a j) (z.a k) + 3*z.den^2 == z.den*(rows z j+rows z k)+(if j=k then z.den^2 else 0)
noncomputable def cc (z : Cert) (X C i k : Nat) : Bool :=
  let x := code X (z.pi i)
  let L := dp (z.a k) x + 3*z.den*2^36 + z.den*2^35
  let H := z.den*(x 0+x 1+x 2)+2^36*rows z k+z.den*2^14*slot 22 C (3*i+k)
  decide (L+3*z.den ≤ H+z.den*z.err i k) && decide (H+3*z.den ≤ L+z.den*z.err i k)
noncomputable def imageK (z : Cert) (X C : Nat) : Bool :=
  decide (0<z.den) && (al (fun j => al (fun k => decide (z.a j k ≤ 2*z.den) && ort z j k) 3) 3 &&
  (al (fun i => decide (z.pi i < 21) && (decide (z.ii i < 21) && (decide (z.pi (z.ii i) = i) && decide (z.ii (z.pi i) = i)))) 21 &&
  (al (fun i => al (cc z X C i) 3) 21 &&
  decide (sm (fun i => dp (z.err i) (z.err i)) 21 ≤ z.e^2))))
noncomputable def radiusK (z : Cert) (q rad : Nat) : Bool :=
  let d := rad * 2^34
  let e := 100000*z.e
  decide (e ≤ d) && decide (q * 100000^2 * 2^28 ≤ (d-e)^2)
end T21.Ref.Cell.Target
