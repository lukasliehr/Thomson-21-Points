import T21.BallGlue
import T21.BallTab
import T21.RefDuel

/-! # The induction over the ten balls, with distances instead of Gram distances

The four-point part ends in a ball for the Gram distance (`Ball.Has`). From there on the balls are balls for the distance after a rotation and a
relabelling (`Phys`): the cells of one ball end in such balls of earlier tables. -/

namespace T21.Glue
open Finset

/-- After a relabelling and an isometry the squared distance to the table is at most `R`. -/
def Phys (X : Config) (R : ℝ) (Y : Config) : Prop := ∃ (σ : Equiv.Perm Label) (Q : V ≃ₗᵢ[ℝ] V), Ref.mass (Q ∘ Y ∘ σ - X) ≤ R

theorem Phys.mono {X Y : Config} {R R' : ℝ} (h : Phys X R Y) (l : R ≤ R') : Phys X R' Y :=
  let ⟨σ, Q, m⟩ := h; ⟨σ, Q, m.trans l⟩

/-- **The boxes lead to the reference.** `quad` is the four-point part, `entry` the way from the Gram distance to the distance, `ball` the part
of the ten balls; `P t` is any property of the ball `t`, for instance `Phys (T t).X (R t)`. -/
theorem ends_phys {n : ℕ} (T : Fin n → Ball) (P : Fin n → Config → Prop) {Bs : List (List (ℕ × ℕ))}
    (quad : ∀ B ∈ Bs, ∀ Y, minimizes Y → InBox B Y → ∃ t, (T t).Has Y)
    (entry : ∀ t Y, minimizes Y → (T t).Has Y → P t Y)
    (ball : ∀ p, Critical p → ∀ t Y, minimizes Y → P t Y → Congruent Y (conf p) ∨ ∃ s, s < t ∧ P s Y) :
    SEnd (Near.InBoxes Bs) := by
  intro p cr Y hY ⟨B, hB, hb⟩
  obtain ⟨t, ht⟩ := quad B hB Y hY hb
  have h := entry t Y hY ht
  clear hb ht
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    rcases ball p cr t Y hY h with h | ⟨s, hst, hs⟩
    · exact h
    · exact ih s hst hs

theorem minimizes_iso {Y : Config} (h : minimizes Y) (Q : V ≃ₗᵢ[ℝ] V) : minimizes (Q ∘ Y) :=
  ⟨⟨Q.injective.comp h.1.1, fun i => by rw [Function.comp_apply, Q.norm_map, h.1.2]⟩, fun Z hZ => by rw [Ref.energy_map]; exact h.2 Z hZ⟩

theorem congruent_iso {X Y : Config} (Q : V ≃ₗᵢ[ℝ] V) (h : Congruent (Q ∘ Y) X) : Congruent Y X :=
  let ⟨R, σ, e⟩ := h; ⟨R.trans Q.symm, σ, fun i => by have := e i; simp only [Function.comp_apply] at this; simp [← this]⟩

/-- The ball for aligned and relabelled configurations suffices. -/
theorem ball_of_aligned {n : ℕ} {X : Fin n → Config} {R : Fin n → ℝ} {p : Fin 10 → ℝ} {t : Fin n}
    (h : ∀ Y, minimizes Y → Ref.mass (Y - X t) ≤ R t → Congruent Y (conf p) ∨ ∃ s, s < t ∧ Phys (X s) (R s) Y)
    {Y : Config} (hY : minimizes Y) (hP : Phys (X t) (R t) Y) : Congruent Y (conf p) ∨ ∃ s, s < t ∧ Phys (X s) (R s) Y := by
  obtain ⟨σ, Q, m⟩ := hP
  rcases h (Q ∘ Y ∘ σ) (minimizes_iso (minimizes_perm hY σ) Q) m with h | ⟨s, hst, τ, Q', m'⟩
  · exact Or.inl (congruent_perm σ (congruent_iso Q h))
  · exact Or.inr ⟨s, hst, τ.trans σ, Q.trans Q', by simpa [Function.comp_def] using m'⟩
end T21.Glue
#print axioms T21.Glue.ends_phys
#print axioms T21.Glue.ball_of_aligned
