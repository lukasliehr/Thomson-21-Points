import T21.Rows

/-! # Boxes: intervals for the inner products of all 210 pairs

The pairs `i < j` stand in lexicographic order. The numbers have the unit `10^-6` and bound `10^6 (1 + t)`, `t` the inner product. -/
noncomputable section
namespace T21
open CaseGeometry

/-- the number of the pair `i < j` -/
def pno (i j : ℕ) : ℕ := i * (41 - i) / 2 + (j - i - 1)
/-- **The inner products of `Y` are in the box `B`.** -/
def InBox (B : List (ℕ × ℕ)) (Y : Config) : Prop :=
  ∀ i j : Label, i < j → ((B.getD (pno i j) (0, 0)).1 : ℝ) ≤ 1000000 * (1 + product Y i j) ∧ 1000000 * (1 + product Y i j) ≤ (B.getD (pno i j) (0, 0)).2
end T21
