import T21.CellGoalsK
import T21.CellWireZ
import T21.CellWireT
import T21.CellWireW1
import T21.CellWireW2
import T21.CellWireV1
import T21.CellWireV2
import T21.CellWireV3
import T21.CellWireV4
import T21.CellWireV5
import T21.CellWireV6
namespace T21.Ref.Cell.Target
theorem goal_sound (t : Fin 10) {p : PN} {Y : Config} {C q : ℕ} (cr : Critical p) (hm : minimizes Y)
    (hb : InB C q Y) (ht : Data.goal t C q = true) :
    Congruent Y (conf p) ∨ ∃ s : Fin 10, s<t ∧ Glue.Phys (Glue.T s).X (Glue.startR s) Y := by
  obtain ⟨t,ht10⟩ := t
  interval_cases t
  exacts [wireZ_sound cr hm hb ht, wireT_sound cr hm hb ht, wireW1_sound cr hm hb ht, wireW2_sound cr hm hb ht, wireV1_sound cr hm hb ht, wireV2_sound cr hm hb ht, wireV3_sound cr hm hb ht, wireV4_sound cr hm hb ht, wireV5_sound cr hm hb ht, wireV6_sound cr hm hb ht]
end T21.Ref.Cell.Target
#print axioms T21.Ref.Cell.Target.goal_sound
