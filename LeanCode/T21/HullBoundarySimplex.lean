import T21.GeometryHullInterior
import T21.Mask
import Mathlib.Analysis.Convex.Caratheodory
namespace T21.CaseGeometry
open Finset Metric
open scoped RealInnerProductSpace
noncomputable section

theorem frontier_normal {Y : Config} (hy : admissible Y) {h : ℝ} (h0 : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h<⟪n,Y i⟫)
    {p : V} (hp : p ∈ frontier (convexHull ℝ (Set.range Y))) :
    ∃ n : V, ‖n‖=1 ∧ h<⟪n,p⟫ ∧ ∀ i, ⟪n,Y i⟫ ≤ ⟪n,p⟫ := by
  let H := convexHull ℝ (Set.range Y)
  have inside : (interior H).Nonempty := ⟨0,closedBall_interior_hull hy cap (mem_closedBall_self h0)⟩
  obtain ⟨f,ne,bound⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ (Set.range Y)) hp.2 inside
  let z := (InnerProductSpace.toDual ℝ V).symm f
  have ze : z ≠ 0 := by
    intro e
    apply ne
    apply (InnerProductSpace.toDual ℝ V).symm.injective
    rw [map_zero]
    exact e
  let n := ‖z‖⁻¹ • z
  have hn : ‖n‖=1 := norm_smul_inv_norm (𝕜:=ℝ) ze
  have upper (i : Label) : ⟪n,Y i⟫≤⟪n,p⟫ := by
    have b := bound (Y i) (subset_convexHull ℝ _ (Set.mem_range_self i))
    have ev (v : V) : ⟪z,v⟫=f v := InnerProductSpace.toDual_symm_apply
    simpa only [n,real_inner_smul_left,ev] using mul_le_mul_of_nonneg_left b (inv_nonneg.mpr (norm_nonneg z))
  obtain ⟨i,hi⟩ := cap n hn
  exact ⟨n,hn,hi.trans_le (upper i),upper⟩

theorem plane_independent {ι : Type*} [Fintype ι] (z : ι → V) (n : V) {s : ℝ} (hs : s ≠ 0)
    (hz : AffineIndependent ℝ z) (plane : ∀ i,⟪n,z i⟫=s) : LinearIndependent ℝ z := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h := congrArg (fun v : V => ⟪n,v⟫) hg
  simp only [inner_sum,real_inner_smul_right,plane,inner_zero_right,←sum_mul] at h
  have zero := (mul_eq_zero.mp h).resolve_right hs
  exact (affineIndependent_iff_of_fintype ℝ z).mp hz g zero (by rw [weightedVSub_eq_linear_combination _ zero]; exact hg)

theorem boundary_simplex {Y : Config} (hy : admissible Y) {h : ℝ} (h0 : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫)
    {p : V} (hp : p ∈ frontier (convexHull ℝ (Set.range Y))) :
    ∃ (n : V) (s : Finset Label), ‖n‖=1 ∧ h<⟪n,p⟫ ∧ s.card ≤ 3 ∧ p ∈ geomCell Y s ∧
      (∀ i∈s,⟪n,Y i⟫=⟪n,p⟫) ∧ ∀ i, ⟪n,Y i⟫≤⟪n,p⟫ := by
  classical
  obtain ⟨n,hn,ht,upper⟩ := frontier_normal hy h0 cap hp
  have closed := ((Set.finite_range Y).isCompact_convexHull ℝ).isClosed
  have hp' := frontier_subset_closure hp
  rw [closed.closure_eq] at hp'
  obtain ⟨ι,inst,z,w,hz,ind,pos,total,repr⟩ := eq_pos_convex_span_of_mem_convexHull hp'
  letI : Fintype ι := inst
  choose idx idxeq using (fun i : ι => hz (Set.mem_range_self i))
  let s := univ.image idx
  have loc (i : ι) : ⟪n,z i⟫≤⟪n,p⟫ := idxeq i ▸ upper (idx i)
  have price : ∑ i,w i*⟪n,z i⟫=⟪n,p⟫ := by
    simpa only [inner_sum,real_inner_smul_right] using congrArg (fun v : V => ⟪n,v⟫) repr
  have mass : ∑ i,w i*(⟪n,p⟫-⟪n,z i⟫)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,total,one_mul,price,sub_self]
  have on (i : ι) : ⟪n,z i⟫=⟪n,p⟫ := by
    have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pos j).le (sub_nonneg.mpr (loc j)))).mp mass i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (pos i).ne')).symm
  have dim := (plane_independent z n (h0.trans_lt ht).ne' ind on).fintype_card_le_finrank
  have n3 : Fintype.card ι ≤ 3 := by simpa using dim
  refine ⟨n,s,hn,ht,card_image_le.trans (by simpa using n3),?_,?_,upper⟩
  · rw [←repr]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) total
    intro i _
    exact subset_convexHull ℝ _ ⟨idx i,mem_image_of_mem _ (mem_univ i),idxeq i⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [idxeq,on]

end
end T21.CaseGeometry
