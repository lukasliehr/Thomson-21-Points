import T21.HullBoundarySimplex
import Mathlib.Analysis.Convex.GaugeRescale
namespace T21.CaseGeometry
open Set Metric Filter
open scoped Topology RealInnerProductSpace
noncomputable section

theorem radial_boundary {Y : Config} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    let K := convexHull ℝ (range Y)
    ∃ F : V ≃ₜ V, F '' frontier K = sphere 0 1 ∧
      ∀ x∈frontier K,F x=‖x‖⁻¹ • x := by
  let K := convexHull ℝ (range Y)
  let B := ball (0:V) 1
  have kc : Convex ℝ K := convex_convexHull _ _
  have origin : K ∈ 𝓝 0 := mem_interior_iff_mem_nhds.mp (closedBall_interior_hull hy cap (mem_closedBall_self hh))
  have kb := NormedSpace.isVonNBounded_of_isBounded ℝ ((finite_range Y).isCompact_convexHull ℝ).isBounded
  have bc : Convex ℝ B := convex_ball 0 1
  have bo : B ∈ 𝓝 0 := ball_mem_nhds _ (by norm_num : (0:ℝ)<1)
  have bb := NormedSpace.isVonNBounded_ball ℝ V 1
  let F := gaugeRescaleHomeomorph K B kc origin kb bc bo bb
  have im : F '' frontier K=frontier B := by
    have a := image_gaugeRescaleHomeomorph_interior kc origin kb bc bo bb
    have b := image_gaugeRescaleHomeomorph_closure kc origin kb bc bo bb
    change F '' interior K=interior B at a
    change F '' closure K=closure B at b
    rw [←closure_sdiff_interior, image_sdiff F.injective, b, a, closure_sdiff_interior]
  refine ⟨F,im.trans (frontier_ball (0:V) (by norm_num : (1:ℝ) ≠ 0)),?_⟩
  intro x hx
  change (gauge K x/gauge B x) • x = _
  rw [(gauge_eq_one_iff_mem_frontier kc origin).mpr hx,gauge_unit_ball,one_div]

theorem radial_unique {Y : Config} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {v : V} (hv : ‖v‖=1) :
    ∃! x : V, x ∈ frontier (convexHull ℝ (range Y)) ∧ ‖x‖⁻¹ • x=v := by
  obtain ⟨F,im,eval⟩ := radial_boundary hy hh cap
  have member : v ∈ F '' frontier (convexHull ℝ (range Y)) := by
    rw [im]; simpa using hv
  obtain ⟨p,hp,eq⟩ := member
  refine ⟨p,⟨hp,(eval p hp).symm.trans eq⟩,?_⟩
  intro p' hp'
  apply F.injective
  exact (eval _ hp'.1).trans (hp'.2.trans eq.symm)


end
end T21.CaseGeometry
