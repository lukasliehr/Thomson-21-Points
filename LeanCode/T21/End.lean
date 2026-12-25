import T21.RegAllZ
import T21.RegAllT
import T21.RegAllW1
import T21.RegAllW2
import T21.RegAllV1
import T21.RegAllV2
import T21.RegAllV3
import T21.RegAllV4
import T21.RegAllV5
import T21.RegAllV6
import T21.BallAll

/-! # The end of the proof -/

namespace T21

/-- **The Thomson problem for 21 points**, in the notation of `T21/Model.lean`; `Showcase.lean` has the statement without own definitions. -/
theorem thomson21 : Thm21 :=
  thomson21_of_ball fun p cr => ball_all Start.Z.regs Start.T.regs Start.W1.regs Start.W2.regs Start.V1.regs Start.V2.regs Start.V3.regs Start.V4.regs Start.V5.regs Start.V6.regs p cr
end T21
#print axioms T21.thomson21
