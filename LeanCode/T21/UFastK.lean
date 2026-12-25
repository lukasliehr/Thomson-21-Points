module
public import T21.UTrace
public import T21.CellRegCheckK
@[expose] public section
namespace T21.Ref.Cell.K.UTrace
noncomputable def fast (R : Rg) (l a b nu : Nat) (P : T.ProofData) := check (T.data R l a b nu) P
noncomputable def fastSq (R : Rg) (l a b nu : Nat) (P : T.ProofData) :=
  Block126.first24 R.M P.W && fast R l a b nu P
end T21.Ref.Cell.K.UTrace
