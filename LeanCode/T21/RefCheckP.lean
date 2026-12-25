import T21.RefData

/-! Certificate C01 of the blueprint, kernel check: inner products of all pairs. (Without Mathlib.) -/

namespace T21.Ref
set_option maxRecDepth 100000
theorem pair_ok : pairCheck = true := by decide +kernel
end T21.Ref
