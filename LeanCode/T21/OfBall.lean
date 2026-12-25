import T21.HullPlug
import T21.KnownAll
import T21.NearRows
import T21.QuadAll
import T21.CellEntries
import T21.BallPhys
/-! # The assembly: everything except the ten start balls -/

namespace T21
open T21.Gen

/-- Everything except the ten balls. -/
theorem thomson21_of_ball
    (ball : ∀ p, Critical p → ∀ t Y, minimizes Y → Ref.mass (Y - (Glue.T t).X) ≤ Glue.startR t →
      Congruent Y (conf p) ∨ ∃ s, s < t ∧ Glue.Phys (Glue.T s).X (Glue.startR s) Y) : Thm21 :=
  thomson21_of (Dom := Near.InBoxes Dom.all) (FL := Near.FL)
    { known := known, hulls := fun h => hulls_rest h Near.rows, near := fun h => Near.near h,
      ends := Glue.ends_phys Glue.T (fun t => Glue.Phys (Glue.T t).X (Glue.startR t)) Quad.quad Glue.entry
        fun p cr t _ hY h => Glue.ball_of_aligned (X := fun t => (Glue.T t).X) (R := Glue.startR) (ball p cr t) hY h }
end T21
