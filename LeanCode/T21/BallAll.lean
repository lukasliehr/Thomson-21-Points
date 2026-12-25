import T21.OfBall
import T21.BallV1
import T21.BallV2
import T21.BallV3
import T21.BallV4
import T21.BallV5
import T21.BallV6
import T21.BallW1
import T21.BallW2
import T21.BallT
import T21.BallZ

/-! # The ten balls together -/

namespace T21
open T21.Ref

/-- A minimizer in the ball of a table is congruent to the reference or lies in the ball of an earlier table. -/
theorem ball_all (z : Start.Z.Regs) (t : Start.T.Regs) (w1 : Start.W1.Regs) (w2 : Start.W2.Regs) (v1 : Start.V1.Regs) (v2 : Start.V2.Regs)
    (v3 : Start.V3.Regs) (v4 : Start.V4.Regs) (v5 : Start.V5.Regs) (v6 : Start.V6.Regs) (p : PN) (cr : Critical p) :
    ∀ (t : Fin 10) (Y : Config), minimizes Y → mass (Y - (Glue.T t).X) ≤ Glue.startR t →
      Congruent Y (conf p) ∨ ∃ s, s < t ∧ Glue.Phys (Glue.T s).X (Glue.startR s) Y
  | 0, _, h, m => Start.Z.ball z cr h m
  | 1, _, h, m => Start.T.ball t cr h m
  | 2, _, h, m => Start.W1.ball w1 cr h m
  | 3, _, h, m => Start.W2.ball w2 cr h m
  | 4, _, h, m => Start.V1.ball v1 cr h m
  | 5, _, h, m => Start.V2.ball v2 cr h m
  | 6, _, h, m => Start.V3.ball v3 cr h m
  | 7, _, h, m => Start.V4.ball v4 cr h m
  | 8, _, h, m => Start.V5.ball v5 cr h m
  | 9, _, h, m => Start.V6.ball v6 cr h m
end T21
