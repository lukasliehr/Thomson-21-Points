module
public import T21.CellRegTraceK
public import T21.Cell126K
@[expose] public section
namespace T21.Ref.Cell.K
noncomputable def sqK (R : Rg) (l a b nu : Nat) (P : T.ProofData) : Bool :=
  Block126.first24 R.M P.W && T.traces (T.data R l a b nu) P
end T21.Ref.Cell.K
