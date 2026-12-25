module

public import T21.EndNum

@[expose] public section
namespace T21.Ref.Lift.End
open T21.Ref.Cert T21.Ref.Lift CAP.PSD
set_option Elab.async false
theorem coef : allN (coefOk tab dat) 69 = true := by decide +kernel
theorem node : allN (nodeOk tab dat) 21 = true := by decide +kernel
theorem coup : allN (coupOk dat) 63 = true := by decide +kernel
theorem own : allN (ownOk tab dat) 21 = true := by decide +kernel
theorem cross : allN (fun j => allN (fun i => crossOk tab dat i j) j) 21 = true := by decide +kernel
end T21.Ref.Lift.End
