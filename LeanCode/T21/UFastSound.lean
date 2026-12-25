import T21.UFastK
import T21.UFinal
namespace T21.Ref.Cell.K.UTrace
theorem fast_eq (R : Rg) (l a b nu : Nat) (P : T.ProofData) :
    fast R l a b nu P = T.traces (T.data R l a b nu) P := check_eq_traces _ _
theorem fastSq_eq (R : Rg) (l a b nu : Nat) (P : T.ProofData) :
    fastSq R l a b nu P = sqK R l a b nu P :=
  congrArg (fun v => Block126.first24 R.M P.W && v) (fast_eq R l a b nu P)
theorem checked {R : Rg} {l a b nu : Nat} {P : T.ProofData} (h : fastSq R l a b nu P = true) :
    sqK R l a b nu P = true := (fastSq_eq _ _ _ _ _ _) ▸ h
end T21.Ref.Cell.K.UTrace
#print axioms T21.Ref.Cell.K.UTrace.fast_eq
#print axioms T21.Ref.Cell.K.UTrace.checked
