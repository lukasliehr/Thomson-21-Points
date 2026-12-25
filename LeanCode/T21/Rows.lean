import T21.GenBase
import T21.RefStatement

/-! # The interface between the hull part, the ball part and the main theorem

`FL` is the list of the hulls (numbers in the format of `adjacent`) that are left after the search. `Dom` is the domain of the ball part: a set of
labelled configurations around the exchange configuration. -/
noncomputable section
namespace T21
open CaseGeometry

/-- The hull is the given one, after a relabelling. -/
def IsRow {Y : Config} (A : Faceted Y) (r : ℕ) : Prop :=
  ∃ σ : Equiv.Perm Label, ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j

/-- The hull of every minimizer is a row of the list. -/
def SHull (FL : List ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∃ r ∈ FL, IsRow A r
/-- The hull `r` is impossible for a minimizer. -/
def Out (r : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ¬ IsRow A r
/-- A minimizer with the hull `r` lies in the domain, after a relabelling. -/
def SNear (Dom : Config → Prop) (r : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, IsRow A r → ∃ σ : Equiv.Perm Label, Dom (Y ∘ σ)
/-- Every minimizer in the domain is a copy of the critical configuration. -/
def SEnd (Dom : Config → Prop) : Prop := ∀ p, Critical p → ∀ Y, minimizes Y → Dom Y → Congruent Y (conf p)

/-- A hull that is impossible satisfies the statement for every domain. -/
theorem Out.near {r : ℕ} (h : Out r) (Dom : Config → Prop) : SNear Dom r := fun Y hy A a => absurd a (h Y hy A)
/-- One domain may be replaced by a larger one. -/
theorem SNear.mono {D D' : Config → Prop} (h : ∀ Y, D Y → D' Y) {r : ℕ} (hn : SNear D r) : SNear D' r :=
  fun Y hy A a => (hn Y hy A a).imp fun σ => h (Y ∘ σ)
theorem SEnd.anti {D D' : Config → Prop} (h : ∀ Y, D Y → D' Y) (he : SEnd D') : SEnd D := fun p cr Y ad d => he p cr Y ad (h Y d)

theorem energy_perm (Y : Config) (σ : Equiv.Perm Label) : energy (Y ∘ σ) = energy Y :=
  energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩
theorem admissible_perm {Y : Config} (h : admissible Y) (σ : Equiv.Perm Label) : admissible (Y ∘ σ) :=
  ⟨h.1.comp σ.injective, fun i => h.2 (σ i)⟩
theorem minimizes_perm {Y : Config} (h : minimizes Y) (σ : Equiv.Perm Label) : minimizes (Y ∘ σ) :=
  ⟨admissible_perm h.1 σ, fun Z hz => (energy_perm Y σ).trans_le (h.2 Z hz)⟩
theorem congruent_perm {X Y : Config} (σ : Equiv.Perm Label) (h : Congruent (Y ∘ σ) X) : Congruent Y X := by
  obtain ⟨R, τ, e⟩ := h
  exact ⟨R, σ.symm.trans τ, fun i => by simpa using e (σ.symm i)⟩

end T21
