import T21.RefData

/-! Certificate C01 of the blueprint, kernel check: digits of the parameters and of the energy. (Without Mathlib.) -/

namespace T21.Ref
set_option maxRecDepth 100000
theorem digit_ok : digitCheck = true := by decide +kernel
theorem energy_ok : energyCheck = true := by decide +kernel
end T21.Ref
