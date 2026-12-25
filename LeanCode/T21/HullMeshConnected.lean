import T21.HullShortestSector
import T21.GlobalContract
import Mathlib.Analysis.Normed.Module.Connected
namespace T21.CaseGeometry
open Set Finset Metric
open scoped RealInnerProductSpace
noncomputable section

theorem boundary_connected {Y : Config} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) :
    IsConnected (frontier (convexHull ℝ (range Y))) := by
  obtain ⟨F,im,_⟩ := radial_boundary hy hh cap
  have high : 1<Module.rank ℝ V := by rw [←Module.finrank_eq_rank];simp
  have conn := isConnected_sphere high (0:V) (by norm_num : (0:ℝ)≤1)
  have back : F.symm '' (sphere (0:V) 1)=frontier (convexHull ℝ (range Y)) := by
    rw [←im];ext p
    simp
  exact back ▸ conn.image _ F.symm.continuous.continuousOn

theorem Faceted.connected_graph {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) :
    Hull27.Linked (adjacent A.mask) (Hull27.support (adjacent A.mask)) := by
  classical
  let G := adjacent A.mask
  have covered (j : Label) : j∈Hull27.support G := by
    obtain ⟨i,hi⟩ := A.neighbors_nonempty hy hh cap j
    exact Hull27.mem_support.mpr ⟨i,(A.neighbor_iff ..).mp hi⟩
  intro P cl x _ xP y _
  by_contra yP
  let H := frontier (convexHull ℝ (range Y))
  let T (p : Label → Prop) := A.tiles.filter (fun s => ∀ i∈s,p i)
  let U (p : Label → Prop) := ⋃ t∈T p,geomCell Y t
  have faith {t : Finset Label} (ht : t∈A.tiles) {a} (ha : a∈t) (pa : P a) : ∀ b∈t,P b := by
    intro b hb
    by_cases eq : a=b
    · exact eq ▸ pa
    · exact cl a b (covered _) (covered _) ((A.edge ..).mpr ⟨eq,t,ht,ha,hb⟩) pa
  have closed (p) : IsClosed (U p) := (T p).finite_toSet.isClosed_biUnion (fun s _ =>
    ((s.finite_toSet.image Y).isCompact_convexHull ℝ).isClosed)
  have member {p} {v : V} : v∈U p ↔ ∃ s∈A.tiles,(∀ b∈s,p b) ∧ v∈geomCell Y s := by
    simp only [U,T,mem_iUnion,exists_prop,mem_filter]; grind
  let notP := fun i => ¬P i
  have cover : H⊆U P ∪ U notP := by
    intro z hz
    change z∈frontier _ at hz
    rw [A.boundary_tiles hy hh cap] at hz
    simp only [mem_iUnion,exists_prop] at hz
    obtain ⟨t,ht,inside⟩ := hz
    by_cases one : ∃ i∈t,P i
    · obtain ⟨i,hi,pi⟩ := one
      exact Or.inl (member.mpr ⟨t,ht,faith ht hi pi,inside⟩)
    · exact Or.inr (member.mpr ⟨t,ht,fun i hi pi => one ⟨i,hi,pi⟩,inside⟩)
  have point {j t} (ht : t∈A.tiles) (hj : j∈t) : Y j∈H ∩ geomCell Y t := by
    have inside : Y j∈geomCell Y t := subset_convexHull ℝ _ ⟨j,hj,rfl⟩
    exact ⟨A.tile_boundary hy hh cap ht inside,inside⟩
  obtain ⟨a,ha,xa⟩ := A.vertex_tile hy hh cap x
  obtain ⟨b,hb,yb⟩ := A.vertex_tile hy hh cap y
  have xhits : (H∩U P).Nonempty := ⟨Y x,(point ha xa).1,member.mpr ⟨a,ha,faith ha xa xP,(point ha xa).2⟩⟩
  have yhits : (H∩U notP).Nonempty := ⟨Y y,(point hb yb).1,member.mpr
    ⟨b,hb,fun j hj yes => yP (faith hb hj yes _ yb),(point hb yb).2⟩⟩
  have conn := (boundary_connected hy hh cap).isPreconnected
  obtain ⟨z,_,left,right⟩ := isPreconnected_closed_iff.mp conn _ _ (closed P) (closed notP) cover xhits yhits
  obtain ⟨a,ha,pa,za⟩ := member.mp left
  obtain ⟨b,hb,pb,zb⟩ := member.mp right
  have hit : z∈geomCell Y a ∩ geomCell Y b := ⟨za,zb⟩
  rw [A.tile_intersection hy hh cap ha hb] at hit
  have dis : a∩b=∅ := by
    ext i; simp only [Finset.mem_inter,Finset.notMem_empty,iff_false]
    exact fun v => pb i v.2 (pa i v.1)
  simp [dis,geomCell] at hit

end
end T21.CaseGeometry
