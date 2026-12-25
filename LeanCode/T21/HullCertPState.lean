import T21.GenRow
import T21.Interface

/-! # Statements about the long edges of the four special hulls

`es` lists the 57 edges `(i, j)`, `i < j`, of the row `r` in lexicographic order. An entry `p` of the list `K` has the mask `p.1` of edges that are long and the
mask `p.2` of edges that are short; for an exact set the two masks are complementary. -/
noncomputable section
namespace T21.HC1
open CaseGeometry

/-- The edges of the row -/
def EdgesOf (r : ℕ) (es : List (Label × Label)) : Prop := ∀ i j, i < j → (adjacent r i j = true ↔ (i, j) ∈ es)

/-- **The long edges of a minimizer with the hull `r`** are, after a relabelling, those of an entry of the list `K`. For `K = []` the hull is impossible. -/
def RowList (r : ℕ) (es : List (Label × Label)) (K : List (ℕ × ℕ)) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, Gen.IsRow A r → ∃ σ : Equiv.Perm Label, (∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) ∧
    ∃ p ∈ K, ∀ e i j, es[e]? = some (i, j) →
      (p.1.testBit e = true → con% < chord Y (σ i) (σ j)) ∧ (p.2.testBit e = true → chord Y (σ i) (σ j) ≤ con%)

theorem RowList.none {r : ℕ} {es : List (Label × Label)} (h : RowList r es []) : ∀ Y, minimizes Y → ∀ A : Faceted Y, ¬ Gen.IsRow A r := by
  intro Y hY A k
  obtain ⟨σ, -, p, hp, -⟩ := h Y hY A k
  simp at hp
end T21.HC1
