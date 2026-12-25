import T21.ClassLamK
import T21.CellRegS

/-! # The meaning of one lane of the class test -/
namespace T21.Ref.Lam
open T21.Ref.Cell

/-- `cos` of the angle between the direction and the difference -/
noncomputable def ang (w z : ℝ) : ℝ := w - z * (1 - w ^ 2) / 2

/-- What the 14 numbers of a lane say about `w` and `z`. -/
structure Fac (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : ℕ) (w z : ℝ) : Prop where
  low : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α ^ 2 + β ^ 2 = 1 ∧ α ≤ |ang w z| ∧ (v0 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2) ∧ 2 ^ 26 * (2 * α ^ 2) ≤ (v0 : ℝ) + 1 ∧
    (v1 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2 - 1) ^ 2 ∧ (v2 : ℝ) ≤ 2 ^ 26 * (2 * α * β) ∧ 2 ^ 26 * (2 * α * β) ≤ (v2 : ℝ) + 1 ∧
    2 ^ 26 * ((2 * α ^ 2 - 1) * (2 * α * β) + 1) ≤ (v3 : ℝ) + 1
  up : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α ^ 2 + β ^ 2 = 1 ∧ |ang w z| ≤ α ∧ (v4 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2) ∧ 2 ^ 26 * (2 * α ^ 2) ≤ (v4 : ℝ) + 1 ∧
    (v5 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2 - 1) ^ 2 ∧ (v6 : ℝ) ≤ 2 ^ 26 * (2 * α * β) ∧ 2 ^ 26 * (2 * α * β) ≤ (v6 : ℝ) + 1 ∧
    (v7 : ℝ) ≤ 2 ^ 26 * ((2 * α ^ 2 - 1) * (2 * α * β) + 1)
  l : 2 ^ 26 * lam w (1 + w * z) ≤ (v8 : ℝ) - v9
  k : 2 ^ 26 * kap w (1 + w * z) ≤ (v10 : ℝ) - v11
  q : v10 * v10 ≤ v12 * 67108864
  r : 2 ^ 26 * (1 + w * z) ≤ (v13 : ℝ)
end T21.Ref.Lam
