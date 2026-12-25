import T21.RefData

/-! Certificate C01 of the blueprint, kernel check: second derivatives of the energy on the box of `Critical`, second part. (Without Mathlib.) -/

namespace T21.Ref
set_option maxRecDepth 100000
theorem hess7 : hessRow 7 = true := by decide +kernel
theorem hess8 : hessRow 8 = true := by decide +kernel
theorem hess9 : hessRow 9 = true := by decide +kernel
end T21.Ref
