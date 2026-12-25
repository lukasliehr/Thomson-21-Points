import T21.RefCertS
import T21.RefAlign

/-! Coordinates of vectors of the space. -/

namespace T21.Ref.Cert
open scoped RealInnerProductSpace

theorem inner_xyz (u v : V) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem norm_xyz (v : V) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]; ring

theorem abs_unit {v : V} (h : ‖v‖ = 1) (k : Fin 3) : |v k| ≤ 1 := by
  have n := norm_xyz v
  rw [h] at n
  rw [← sq_le_one_iff_abs_le_one]
  fin_cases k
  · show v 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  · show v 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  · show v 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 1), sq_nonneg (v 0)]

end T21.Ref.Cert
