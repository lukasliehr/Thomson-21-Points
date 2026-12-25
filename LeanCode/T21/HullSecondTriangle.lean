import T21.HullEdgeNeighborhood
namespace T21.CaseGeometry
open Finset Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section

theorem side_product (Y : Config) (i j k : Label) {p : V} (hp : p∈geomCell Y {i,j,k}) :
    0 ≤ sideMap (Y i) (Y j) (Y k)*sideMap (Y i) (Y j) p := by
  let f := sideMap (Y i) (Y j)
  let g : V →ₗ[ℝ] ℝ := (f (Y k)) • f
  have meet : (Y '' (({i,j,k}:Finset Label):Set Label)) ⊆ {x | 0≤g x} := by
    rintro _ ⟨v,hv,rfl⟩
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hv
    change 0≤f (Y k)*f (Y v)
    rcases hv with rfl|rfl|rfl
    · simp [f,side_first]
    · simp [f,side_second]
    · exact mul_self_nonneg _
  exact (convexHull_min meet (convex_halfSpace_ge g.isLinear 0)) hp

theorem Faceted.other_side {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Label} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ l, i≠l ∧ j≠l ∧ k≠l ∧ {i,j,l}∈A.tiles ∧ sideMap (Y i) (Y j) (Y k)*sideMap (Y i) (Y j) (Y l)<0 := by
  classical
  let m := edgeMid (Y i) (Y j)
  have mt : m ∈ geomCell Y {i,j,k} := cell_mono Y (by intro v hv; simp at hv ⊢; grind) (midpoint_mem Y i j)
  have mb := A.tile_boundary hy hh cap tile mt
  have m0 : m≠0 := fun e => mb.2 (e ▸ closedBall_interior_hull hy cap (mem_closedBall_self hh))
  obtain ⟨F,image,radial⟩ := radial_boundary hy hh cap
  let q (t : ℝ) := m - t • Y k
  let unit (t : ℝ) := ‖q t‖⁻¹ • q t
  let X (t : ℝ) := F.symm (unit t)
  have q0 : q 0=m := by simp [q]
  have base : X 0=m := by
    change F.symm (‖q 0‖⁻¹ • q 0)=m
    rw [q0,←radial m mb,F.symm_apply_apply]
  have cq : Continuous q := by dsimp [q]; fun_prop
  have norm0 : ‖q 0‖≠0 := by rw [q0];exact norm_ne_zero_iff.mpr m0
  have cx : ContinuousAt X 0 := by
    apply F.symm.continuous.continuousAt.comp
    exact ((cq.continuousAt.norm.inv₀ norm0).smul cq.continuousAt)
  have near : ∀ᶠ x in 𝓝 (X 0), x∈frontier (convexHull ℝ (range Y)) → ∃ s∈A.tiles,i∈s ∧ j∈s ∧ x∈geomCell Y s := by
    rw [base]; exact A.near_edge hy hh cap tile ij ik jk
  have nn : ∀ᶠ t in 𝓝 (0:ℝ),q t≠0 := cq.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds (q0 ▸ m0))
  have germ := nn.and (cx.tendsto.eventually near)
  obtain ⟨ε,ep,ev⟩ := Metric.eventually_nhds_iff.mp germ
  let t := ε/2
  have tp : 0<t := by dsimp [t]; linarith
  have td : dist t 0<ε := by rw [Real.dist_0_eq_abs,abs_of_pos tp];dsimp [t];linarith
  obtain ⟨nonzero,loc⟩ := ev td
  have mem : unit t∈F '' frontier (convexHull ℝ (range Y)) := by
    rw [image,Metric.mem_sphere,dist_zero_right]
    change ‖(‖q t‖⁻¹:ℝ) • q t‖=1
    exact norm_smul_inv_norm (𝕜:=ℝ) nonzero
  obtain ⟨v,hv,eq⟩ := mem
  have actual : X t=v := by change F.symm (unit t)=v; rw [←eq,F.symm_apply_apply]
  obtain ⟨s,hs,si,sj,hit⟩ := loc (actual ▸ hv)
  obtain ⟨l,il,jl,rfl⟩ := third_of_tile (A.tile_card hs) ij si sj
  let f := sideMap (Y i) (Y j)
  have sc : f (Y k) ≠0 := A.side_nonzero hy hh cap tile ij ik jk
  have sl : f (Y l) ≠0 := A.side_nonzero hy hh cap hs ij il jl
  have dir : f m=0 := by simp only [m,edgeMid,map_add,map_smul,f,side_first,side_second,smul_zero,add_zero]
  have nr : ‖X t‖⁻¹ • X t=unit t := (radial (X t) (actual ▸ hv)).symm.trans (F.apply_symm_apply (unit t))
  have scaled := mul_nonneg (inv_nonneg.mpr (norm_nonneg (X t))) (side_product Y i j l hit)
  have bound : 0≤ f (Y l) * f (unit t) := by
    rw [←nr,map_smul,smul_eq_mul]
    change 0≤‖X t‖⁻¹*(f (Y l)*f (X t)) at scaled
    linarith only [scaled]
  have form : f (unit t)=‖q t‖⁻¹*(-t*f (Y k)) := by
    change f (‖q t‖⁻¹ • (m-t • Y k))=_
    rw [map_smul,map_sub,map_smul,dir]; simp only [smul_eq_mul]; ring
  rw [form] at bound
  have sign : f (Y k)*f (Y l) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right (a:=‖q t‖⁻¹*t) _ (mul_pos (inv_pos.mpr (norm_pos_iff.mpr nonzero)) tp)
    linarith only [bound]
  have neg := lt_of_le_of_ne sign (mul_ne_zero sc sl)
  exact ⟨l,il,jl,fun e => (mul_self_nonneg (f (Y l))).not_gt (e ▸ neg),hs,neg⟩

end
end T21.CaseGeometry
