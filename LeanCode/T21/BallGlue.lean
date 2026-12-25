import T21.Main
import T21.NearDom
import T21.RefAlign
import T21.QuadA

/-! # From the boxes to the reference configuration: how the four-point part and the ten balls fit together

The four-point part shows that a minimizer in one of the boxes lies in one of the ten start balls (a table `X`, a bound `G` for the squared Gram
distance), after a relabelling. The ball part shows for every start ball: the minimizer is a copy of the reference, or it lies in an earlier ball. -/

namespace T21.Glue
open Finset
open scoped RealInnerProductSpace

/-- A start ball: a table of unit vectors and a bound for the squared Gram distance. -/
structure Ball where
  X : Config
  G : ℝ

/-- After a relabelling, `Y` lies in the ball. -/
def Ball.Has (b : Ball) (Y : Config) : Prop := ∃ σ : Equiv.Perm Label, Ref.gram b.X (Y ∘ σ) < b.G

/-- The Gram distance to a table, from the distance `dev` to rounded inner products. -/
theorem gram_lt_of_dev {c : Label → Label → ℝ} {X Y : Config} {ε r2 G : ℝ} (h0 : 0 ≤ ε) (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1)
    (hc : ∀ i j : Label, i < j → |⟪X i, X j⟫ - c i j| ≤ ε) (h : Quad.dev c Y < r2) (hG : r2 + 210 * (ε * (4 + ε)) ≤ G) : Ref.gram X Y < G := by
  have one : ∀ e ∈ Quad.E, (⟪Y e.1, Y e.2⟫ - ⟪X e.1, X e.2⟫) ^ 2 ≤ (⟪Y e.1, Y e.2⟫ - c e.1 e.2) ^ 2 + ε * (4 + ε) := by
    intro e he
    have hlt : e.1 < e.2 := by simpa [Quad.E] using he
    have a := abs_le.mp (hc e.1 e.2 hlt)
    have y := abs_le.mp (abs_real_inner_le_norm (Y e.1) (Y e.2))
    have x := abs_le.mp (abs_real_inner_le_norm (X e.1) (X e.2))
    rw [hY, hY] at y
    rw [hX, hX] at x
    generalize ⟪Y e.1, Y e.2⟫ = t at *
    generalize ⟪X e.1, X e.2⟫ = u at *
    generalize c e.1 e.2 = v at *
    have p1 : (v - u) * (2 * t - u - v) ≤ ε * (4 + ε) := by
      have q : |(v - u) * (2 * t - u - v)| ≤ ε * (4 + ε) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) h0
      exact le_trans (le_abs_self _) q
    nlinarith
  have card : (Quad.E).card = 210 := by decide +kernel
  have eq : Ref.gram X Y = ∑ e ∈ Quad.E, (⟪Y e.1, Y e.2⟫ - ⟪X e.1, X e.2⟫) ^ 2 := by
    rw [Ref.gram, Quad.E, sum_filter, ← univ_product_univ, sum_product]
  have s := sum_le_sum one
  rw [sum_add_distrib, sum_const, card, nsmul_eq_mul] at s
  rw [eq]
  have d : Quad.dev c Y = ∑ e ∈ Quad.E, (⟪Y e.1, Y e.2⟫ - c e.1 e.2) ^ 2 := rfl
  push_cast at s
  linarith

/-- **The boxes lead to the reference.** `quad` is the four-point part, `ball` the part of the ten balls. -/
theorem ends {n : ℕ} (T : Fin n → Ball) {Bs : List (List (ℕ × ℕ))}
    (quad : ∀ B ∈ Bs, ∀ Y, minimizes Y → InBox B Y → ∃ t, (T t).Has Y)
    (ball : ∀ p, Critical p → ∀ t, ∀ Y, minimizes Y → Ref.gram (T t).X Y < (T t).G → Congruent Y (conf p) ∨ ∃ s, s < t ∧ (T s).Has Y) :
    SEnd (Near.InBoxes Bs) := by
  intro p cr Y hY ⟨B, hB, hb⟩
  obtain ⟨t, ht⟩ := quad B hB Y hY hb
  clear hb
  induction t using WellFoundedLT.induction generalizing Y with
  | _ t ih =>
    obtain ⟨σ, hs⟩ := ht
    rcases ball p cr t (Y ∘ σ) (minimizes_perm hY σ) hs with h | ⟨s, hst, τ, hτ⟩
    · exact congruent_perm σ h
    · exact ih s hst Y hY ⟨τ.trans σ, by simpa [Function.comp_def] using hτ⟩

end T21.Glue
