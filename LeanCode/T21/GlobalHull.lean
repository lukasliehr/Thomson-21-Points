import T21.Model
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

namespace T21
open scoped RealInnerProductSpace
open Finset Metric
/-- A uniform lower bound on the support function gives ball containment. -/
theorem mem_hull_of_cap (X : Fin 21 → V) {h : ℝ}
    (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < inner ℝ n (X i)) (y : V) (hy : ‖y‖ ≤ h) :
    y ∈ convexHull ℝ (Set.range X) := by
  by_contra no
  obtain ⟨f,b,below,above⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range X))
    (((Set.finite_range X).isCompact_convexHull ℝ).isClosed) no
  let z := (InnerProductSpace.toDual ℝ V).symm f
  have ev (w : V) : inner ℝ z w = f w := InnerProductSpace.toDual_symm_apply
  have edge (i : Fin 21) := below (X i) (subset_convexHull ℝ (Set.range X) (Set.mem_range_self i))
  have hz : z ≠ 0 := by
    intro ez
    have eh := (edge 0).trans above
    rw [← ev, ← ev, ez] at eh
    simpa using eh
  obtain ⟨i,hi⟩ := cap (‖z‖⁻¹ • z) (norm_smul_inv_norm (𝕜:=ℝ) hz)
  have hh : h < inner ℝ z (X i) / ‖z‖ := by simpa only [real_inner_smul_left, div_eq_inv_mul] using hi
  have up := (real_inner_le_norm z y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg z))
  have down := (lt_div_iff₀ (norm_pos_iff.mpr hz)).mp hh
  rw [ev] at up down
  linarith [edge i,mul_comm h ‖z‖]

theorem exposed_by_label {X : Fin 21 → V} (ha : admissible X) {i j : Fin 21} (hij : i ≠ j) :
    inner ℝ (X i) (X j) < 1 := by
  have hd := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hij)))
  rw [norm_sub_sq_real,ha.2 i,ha.2 j] at hd
  linarith

theorem edge_product_of_support {n x y : V} {h : ℝ} (hn : ‖n‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hh : 0 ≤ h) (left : h < inner ℝ n x) (right : h < inner ℝ n y) :
    2*h^2-1 < inner ℝ x y := by
  have hb := real_inner_le_norm n (x+y)
  rw [inner_add_right,hn,one_mul] at hb
  have hl : 2*h < ‖x+y‖ := by linarith
  have hs := mul_self_lt_mul_self (show 0 ≤ 2*h by linarith) hl
  have e := norm_add_sq_real x y
  rw [hx,hy] at e
  nlinarith

end T21
