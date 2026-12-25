import T21.TwoCap
import T21.TwoC06

namespace T21.Two

theorem s10 : S10 := by
  intro Y hY hU
  have h := cap_of_check C06 hY hU
  norm_num [capData] at h ⊢
  exact h

end T21.Two
