import T21.RefData

/-! Certificate C01 of the blueprint, kernel check: second derivatives of the energy on the box of `Critical`, first part. (Without Mathlib.) -/

namespace T21.Ref
set_option maxRecDepth 100000
theorem flag_ok : flagCheck = true := by decide +kernel
theorem hess0 : hessRow 0 = true := by decide +kernel
theorem hess1 : hessRow 1 = true := by decide +kernel
theorem hess2 : hessRow 2 = true := by decide +kernel
theorem hess3 : hessRow 3 = true := by decide +kernel
theorem hess4 : hessRow 4 = true := by decide +kernel
theorem hess5 : hessRow 5 = true := by decide +kernel
theorem hess6 : hessRow 6 = true := by decide +kernel
end T21.Ref
