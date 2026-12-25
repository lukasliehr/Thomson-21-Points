module
public import T21.CellStepK
@[expose] public section
namespace T21.Ref.Cert
open CAP Cell
noncomputable def mx (x k i : Nat) := slot 37 x (3*i+k)
noncomputable def momNatK (x k l v : Nat) : Bool :=
  decide (sm (fun i => mx x k i * mx x l i) 21 + 21*2^72+2^80 =
          2^36*sm (fun i => mx x k i + mx x l i) 21+v)
end T21.Ref.Cert
