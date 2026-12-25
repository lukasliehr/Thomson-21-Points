import T21.RefData

/-! Certificate C01 of the blueprint, kernel check: the gradient at the stored centre. (Without Mathlib.) -/

namespace T21.Ref
set_option maxRecDepth 100000
theorem mid_ok : midCheck = true := by decide +kernel
end T21.Ref
