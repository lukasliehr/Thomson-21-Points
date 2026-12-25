import T21.CellStep
import T21.BallPhys
import T21.EndBall
import T21.CellTargetK
namespace T21.Ref.Cell.Target
open Finset CAP Ref.Cert Glue
open scoped RealInnerProductSpace Matrix
noncomputable section

theorem mass_triangle {a b : Config} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : mass a ≤ r^2) (hb : mass b ≤ s^2) : mass (a+b) ≤ (r+s)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset Label) (fun i => ‖a i‖) (fun i => ‖b i‖)
  have h0 : 0 ≤ mass b := sum_nonneg fun i _ => sq_nonneg _
  have prod := mul_le_mul ha hb h0 (sq_nonneg r)
  change _ ≤ mass a * mass b at cs
  have hcross : ∑ i, ‖a i‖ * ‖b i‖ ≤ r*s :=
    le_of_sq_le_sq (by nlinarith) (mul_nonneg hr hs)
  calc
    _ ≤ ∑ i, (‖a i‖ + ‖b i‖)^2 := sum_le_sum fun i _ => by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a i) (b i)) 2
    _ = mass a + mass b + 2 * ∑ i, ‖a i‖*‖b i‖ := by
      simp only [mass, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by linarith

theorem inB_mass {C q : Nat} {Y : Config} (h : InB C q Y) : mass (Y - rc C) ≤ q / 2^40 := by
  unfold InB at h
  rw [show 63 = 3*21 from rfl, sum_mul_range] at h
  unfold mass
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) h
  have hi' := i.isLt
  rw [norm_xyz]
  have d1 : (i.val*3+1)/3 = i.val := by omega
  have d2 : (i.val*3+2)/3 = i.val := by omega
  simp [sum_range_succ, yc, co, kz, zz, kk, Nat.mul_comm, Fin.ofNat, d1, d2, rc, Nat.mod_eq_of_lt hi'] <;> rfl

end
end T21.Ref.Cell.Target
