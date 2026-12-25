import T21.HullFacetPivot
namespace T21.CaseGeometry
open Finset Metric
open scoped RealInnerProductSpace Topology
noncomputable section

namespace SupportingPlane
theorem extend_small {Y : Config} (F : SupportingPlane Y) {h : ℝ} (hh : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) (few : F.labels.card ≤ 2) :
    ∃ Q : SupportingPlane Y,F.labels ⊂ Q.labels := by
  classical
  obtain ⟨a,ha⟩ := F.inhabited
  have pair : ∃ b : Label, ∀ i∈F.labels, i=a ∨ i=b := by
    by_cases many : ∃ b∈F.labels, a≠b
    · obtain ⟨b,hb,ab⟩ := many
      refine ⟨b,fun i hi => ?_⟩
      by_contra! none
      exact (not_lt_of_ge few) (two_lt_card_iff.mpr ⟨a,b,i,ha,hb,hi,ab,Ne.symm none.1,Ne.symm none.2⟩)
    · refine ⟨a,fun i hi => Or.inl (by by_contra bad; exact many ⟨i,hi,Ne.symm bad⟩)⟩
  obtain ⟨b,hb⟩ := pair
  obtain ⟨u,un,orth,uv⟩ := orthogonal_two F.n (Y b-Y a)
  have ex : ∃ v : V, v≠0 ∧ ⟪F.n,v⟫=0 ∧ ⟪v,Y b⟫=⟪v,Y a⟫ ∧ ⟪v,Y a⟫≤0 := by
    rw [inner_sub_right,sub_eq_zero] at uv
    have o : ⟪F.n,u⟫=0 := (real_inner_comm _ _).trans orth
    by_cases sign : ⟪u,Y a⟫≤0
    · exact ⟨u,un,o,uv,sign⟩
    · exact ⟨-u,neg_ne_zero.mpr un,by simp [inner_neg_right,o],by simp [inner_neg_left,uv],
        by simp only [inner_neg_left]; linarith only [lt_of_not_ge sign]⟩
  obtain ⟨v,vn,orth,ab,sign⟩ := ex
  obtain ⟨j,c⟩ := cap (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜:=ℝ) vn)
  rw [real_inner_smul_left] at c
  have pos : 0<⟪v,Y j⟫ := pos_of_mul_pos_right (hh.trans_lt c) (inv_nonneg.mpr (norm_nonneg v))
  apply F.pivot ha v orth _ ⟨j,sign.trans_lt pos⟩
  intro i hi
  rcases hb i hi with rfl|rfl
  · rfl
  · exact ab

theorem extends_to_facet {Y : Config} (F : SupportingPlane Y) {h : ℝ} (hh : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    ∃ Q : SupportingPlane Y, F.labels ⊆ Q.labels ∧ 3 ≤ Q.labels.card := by
  classical
  let all := (univ : Finset (Finset Label)).filter (fun s => ∃ Q : SupportingPlane Y, Q.labels=s ∧ F.labels⊆s)
  have mem (s : Finset Label) : s∈all ↔ ∃ Q : SupportingPlane Y, Q.labels=s ∧ F.labels⊆s := by simp [all]
  obtain ⟨s,sel,most⟩ := exists_max_image all Finset.card ⟨F.labels,(mem _).mpr ⟨F,rfl,Subset.rfl⟩⟩
  obtain ⟨Q,rfl,sub⟩ := (mem _).mp sel
  refine ⟨Q,sub,?_⟩
  by_contra! few
  obtain ⟨R,lt⟩ := Q.extend_small hh cap (by omega)
  have card := most R.labels ((mem _).mpr ⟨R,rfl,sub.trans (Finset.ssubset_iff_subset_ne.mp lt).1⟩)
  exact (not_lt_of_ge card) (Finset.card_lt_card lt)

theorem in_boundary {Y : Config} (F : SupportingPlane Y) :
    geomCell Y F.labels ⊆ frontier (convexHull ℝ (Set.range Y)) := by
  intro p hp
  have cut := cutFace Y univ F.n F.d (fun i _ => F.upper i)
  change p∈geomCell Y (onPlane Y univ F.n F.d) at hp
  rw [cut] at hp
  have base : geomCell Y univ=convexHull ℝ (Set.range Y) := by simp [geomCell]
  rw [base] at hp
  apply (mem_frontier_iff_notMem_interior hp.1).mpr
  intro inside
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let x := p+(ε/2) • F.n
  have hx : x∈Metric.ball p ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp only [x]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),F.unit,mul_one]
    linarith only [hε]
  have bound : convexHull ℝ (Set.range Y) ⊆ {z | ⟪F.n,z⟫≤F.d} :=
    convexHull_min (by rintro _ ⟨i,rfl⟩; exact F.upper i) (convex_halfSpace_le ((innerSL ℝ F.n).isLinear) F.d)
  have b := bound (ball hx)
  change ⟪F.n,p+(ε/2) • F.n⟫≤F.d at b
  have on : ⟪F.n,p⟫=F.d := hp.2
  rw [inner_add_right,real_inner_smul_right,on,real_inner_self_eq_norm_sq,F.unit] at b
  linarith
end SupportingPlane

def facetSets (Y : Config) : Finset (Finset Label) :=
  by classical exact univ.filter fun s => 3 ≤ s.card ∧ ∃ Q : SupportingPlane Y,Q.labels=s

theorem mem_facets (Y : Config) (s : Finset Label) : s∈facetSets Y ↔ 3 ≤ s.card ∧ ∃ Q : SupportingPlane Y,Q.labels=s := by
  classical
  simp [facetSets]

theorem boundary_facets {Y : Config} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    frontier (convexHull ℝ (Set.range Y)) = ⋃ s∈facetSets Y,geomCell Y s := by
  classical
  ext p
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · intro hp
    obtain ⟨n,s,hn,_,_,inside,on,upper⟩ := boundary_simplex hy hh cap hp
    have non : s.Nonempty := by
      by_contra! e
      have emp := Finset.not_nonempty_iff_eq_empty.mp (by simpa using e)
      simp [geomCell,emp] at inside
    obtain ⟨j,hj⟩ := non
    let F : SupportingPlane Y := ⟨n,⟪n,p⟫,hn,upper,j,on j hj⟩
    obtain ⟨Q,sub,h3⟩ := F.extends_to_facet hh cap
    refine ⟨Q.labels,(mem_facets Y _).mpr ⟨h3,Q,rfl⟩,?_⟩
    have labels : (s:Set Label) ⊆ Q.labels := fun i hi => sub ((F.mem_labels i).mpr (on i hi))
    exact convexHull_mono (Set.image_mono labels) inside
  · rintro ⟨s,hs,hp⟩
    obtain ⟨Q,rfl⟩ := ((mem_facets Y s).mp hs).2
    exact Q.in_boundary hp

end
end T21.CaseGeometry
