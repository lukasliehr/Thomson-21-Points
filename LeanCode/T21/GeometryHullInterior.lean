import T21.Minimizer
import T21.GlobalHull
import Mathlib.Topology.Order.Lattice

open Finset Metric
open scoped RealInnerProductSpace
noncomputable section
namespace T21

/-- Compactness turns a strict directional cap into a strict margin valid in
every direction, including those supporting a face through a boundary point. -/
theorem cap_uniform {X : Config} (ha : admissible X) {h : ℝ}
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (X i)) :
    ∃ ρ : ℝ, h<ρ ∧ ∀ n : V, ‖n‖=1 → ∃ i, ρ < inner ℝ n (X i) := by
  let F (n : V) := univ.sup' univ_nonempty (fun i => inner ℝ n (X i))
  have hc : Continuous F := Continuous.finset_sup'_apply univ_nonempty
    (fun i _ => continuous_id.inner continuous_const)
  have hn : (sphere (0:V) 1).Nonempty := ⟨X 0,by simpa [mem_sphere] using ha.2 0⟩
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn hn hc.continuousOn
  obtain ⟨i,hi⟩ := cap v (by simpa [mem_sphere] using hv)
  have hF : h<F v := hi.trans_le (le_sup' (fun k => inner ℝ v (X k)) (mem_univ i))
  refine ⟨(h+F v)/2,by linarith,?_⟩
  intro n hnorm
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => inner ℝ n (X i))
  refine ⟨j,?_⟩
  have hh : F v ≤ F n := hmin (by simpa [mem_sphere] using hnorm)
  change F n = _ at hj
  linarith only [hF,hh,hj]

theorem closedBall_interior_hull {X : Config} (ha : admissible X) {h : ℝ}
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (X i)) :
    closedBall (0:V) h ⊆ interior (convexHull ℝ (Set.range X)) := by
  obtain ⟨ρ,hρ,hcap⟩ := cap_uniform ha cap
  intro y hy
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨ρ-h,sub_pos.mpr hρ,?_⟩
  intro z hz
  have hnorm : ‖y‖≤h := by simpa [mem_closedBall] using hy
  have hdist : ‖z-y‖<ρ-h := by simpa [mem_ball,dist_eq_norm] using hz
  exact mem_hull_of_cap X hcap z (by linarith only [norm_sub_norm_le z y,hnorm,hdist])

end T21
