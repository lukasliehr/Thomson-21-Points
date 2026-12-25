module
public import T21.UTraceK
@[expose] public section
namespace T21.Ref.Cell.K.UTrace
open CAP
def incAt (i j t : Nat) := T.inc i j (T.loc t).1 (T.loc t).2
noncomputable def gapOK (s i j k z v : Nat) : Bool :=
  (s != k+z) && ((incAt i j (k+z)).1 + (incAt i j (k+z)).2 == 0) && (slot 82 v z == 2^66)
noncomputable def valid (s i j : Nat) : List Item → Nat → Bool
  | [], k => k == 231
  | .run n off m v :: l, k => (off == 82*k) && (m == mask (82*n)) && al (fun z => gapOK s i j k z v) n && valid s i j l (k+n)
  | .hit t u v p n :: l, k => (t == k) && (T.loc t == (u,v)) && (T.inc i j u v == (p,n)) && (p+n != 0) && valid s i j l (k+1)
end T21.Ref.Cell.K.UTrace
