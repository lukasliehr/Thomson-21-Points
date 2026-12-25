import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Definitions of the statement of `Showcase.lean`: configurations of 21 unit vectors, the energy
and the reference family. -/

open scoped BigOperators

namespace T21

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 21
abbrev Config := Fin 21 → V

noncomputable def energy (X : Fin 21 → V) : ℝ :=
  ∑ i : Fin 21, ∑ j : Fin 21, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 21 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

/-- Directions of the points of the reference family with ten parameters. The family is preserved by the changes of the signs of
the first two coordinates: `17` is on the axis, `0, 2`, `6, 16`, `13, 15` are pairs in the plane `x = 0`, `1, 5`, `7, 20`, `12, 14`
are pairs in the plane `y = 0`, and `3, 4, 9, 18` and `8, 10, 11, 19` are orbits of four points. -/
def coords (p : Fin 10 → ℝ) : Fin 21 → Fin 3 → ℝ := ![
  ![0, p 0, -1], ![p 1, 0, -1], ![0, -p 0, -1],
  ![-1, -p 2, p 3], ![-1, p 2, p 3], ![-p 1, 0, -1],
  ![0, p 4, 1], ![-p 5, 0, 1], ![1, p 6, p 7],
  ![1, -p 2, p 3], ![-1, p 6, p 7], ![-1, -p 6, p 7],
  ![-1, 0, p 8], ![0, -1, p 9], ![1, 0, p 8],
  ![0, 1, p 9], ![0, -p 4, 1], ![0, 0, 1],
  ![1, p 2, p 3], ![1, -p 6, p 7], ![p 5, 0, 1]]

/-- The reference family: the directions `coords p i`, scaled to the sphere. -/
noncomputable def conf (p : Fin 10 → ℝ) (i : Fin 21) : V :=
  WithLp.toLp 2 fun m => coords p i m / Real.sqrt (coords p i 0 ^ 2 + coords p i 1 ^ 2 + coords p i 2 ^ 2)

/-- The energy of the reference family. -/
noncomputable def F (p : Fin 10 → ℝ) : ℝ := energy (conf p)

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 21)), ∀ i, Y i = R (X (σ i))

end T21
