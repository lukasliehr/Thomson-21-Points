module
public import T21.CellTargetK
@[expose] public section
namespace T21.Ref.Cell.Target
noncomputable def rowK (C q c cap : Nat) : Bool := decide (C=c) && decide (q≤cap)
end T21.Ref.Cell.Target
