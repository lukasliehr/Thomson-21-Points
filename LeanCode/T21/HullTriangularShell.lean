import T21.HullBoundaryTiles
import T21.HullTileIntersections
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem cell_mono (Y : Config) {s t : Finset Label} (sub : s ⊆ t) : geomCell Y s ⊆ geomCell Y t :=
  convexHull_mono (Set.image_mono sub)

private theorem small_intersection {Y : Config} (hy : admissible Y) {s a b : Finset Label}
    (small : s.card ≤ 2) (sa : a⊆s) (sb : b⊆s) : geomCell Y a ∩ geomCell Y b=geomCell Y (a∩b) := by
  classical
  by_cases ab : a⊆b
  · rw [Finset.inter_eq_left.mpr ab,Set.inter_eq_left.mpr (cell_mono Y ab)]
  by_cases ba : b⊆a
  · rw [Finset.inter_eq_right.mpr ba,Set.inter_eq_right.mpr (cell_mono Y ba)]
  obtain ⟨i,ia,ib⟩ := Finset.not_subset.mp ab
  obtain ⟨j,jb,ja⟩ := Finset.not_subset.mp ba
  have ij : i≠j := fun e => ib (e ▸ jb)
  have cover (k : Label) (ks : k∈s) : k=i ∨ k=j := by
    by_contra! bad
    exact (not_lt_of_ge small) (two_lt_card_iff.mpr ⟨i,j,k,sa ia,sb jb,ks,ij,Ne.symm bad.1,Ne.symm bad.2⟩)
  have eqA : a={i} := Finset.ext (fun k => by
    simp only [mem_singleton]
    exact ⟨fun h => (cover k (sa h)).resolve_right (fun e => ja (e ▸ h)),fun e => e ▸ ia⟩)
  have eqB : b={j} := Finset.ext (fun k => by
    simp only [mem_singleton]
    exact ⟨fun h => (cover k (sb h)).resolve_left (fun e => ib (e ▸ h)),fun e => e ▸ jb⟩)
  subst a; subst b
  have dis : ({i}:Finset Label) ∩ {j} = ∅ := by ext k; simp; grind
  rw [dis]
  simp [geomCell,hy.1.ne ij]

private theorem onPlane_inter {Y : Config} (s : Finset Label) (P : SupportingPlane Y) :
    onPlane Y s P.n P.d = s∩P.labels := by
  ext i
  simp only [onPlane,SupportingPlane.labels,mem_filter,mem_univ,true_and,mem_inter]

private theorem intersection_on_plane {Y : Config} (P : SupportingPlane Y) {a b : Finset Label} (h : b⊆P.labels)
    {p : V} (ha : p∈geomCell Y a) (hb : p∈geomCell Y b) : p∈geomCell Y (a∩P.labels) := by
  have point := cell_mono Y h hb
  change p∈geomCell Y (onPlane Y univ P.n P.d) at point
  rw [cutFace Y univ P.n P.d (fun i _ => P.upper i)] at point
  rw [←onPlane_inter,cutFace Y a P.n P.d (fun i _ => P.upper i)]
  exact ⟨ha,point.2⟩

theorem Faceted.tile_intersection {Y} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {a b : Finset Label} (ha : a∈A.tiles) (hb : b∈A.tiles) :
    geomCell Y a ∩ geomCell Y b = geomCell Y (a∩b) := by
  obtain ⟨s,hs,ha⟩ := (A.mem_tiles _).mp ha
  obtain ⟨t,ht,hb⟩ := (A.mem_tiles _).mp hb
  by_cases eq : s=t
  · subst t; exact (A.coordinates s hs).polygon_intersection ha hb
  let P := A.normal s hs; let Q := A.normal t ht
  have sa : a⊆P.labels := A.labels s hs ▸ ((A.coordinates s hs).tile_info ha).1
  have sb : b⊆Q.labels := A.labels t ht ▸ ((A.coordinates t ht).tile_info hb).1
  have different : P.n≠Q.n ∨ P.d≠Q.d := by
    by_contra! bad
    apply eq
    rw [←A.labels s hs,←A.labels t ht]
    change onPlane Y univ P.n P.d=onPlane Y univ Q.n Q.d
    rw [bad.1,bad.2]
  have positive (R : SupportingPlane Y) : 0<R.d := by
    obtain ⟨i,hi⟩ := cap R.n R.unit
    exact hh.trans_lt (hi.trans_le (R.upper i))
  have few := facet_overlap_card hy P.unit Q.unit (positive P) (positive Q) different
  have small := small_intersection (a:=a∩Q.labels) (b:=b∩P.labels) hy few
    (fun i hi => mem_inter.mpr ⟨sa (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
    (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).2,sb (mem_inter.mp hi).1⟩)
  apply Set.Subset.antisymm _ (Set.subset_inter (cell_mono Y (inter_subset_left ..)) (cell_mono Y (inter_subset_right ..)))
  intro p hp
  have hit : p∈geomCell Y (a∩Q.labels) ∩ geomCell Y (b∩P.labels) :=
    ⟨intersection_on_plane Q sb hp.1 hp.2,intersection_on_plane P sa hp.2 hp.1⟩
  rw [small] at hit
  exact cell_mono Y (fun i hi => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1,(mem_inter.mp (mem_inter.mp hi).2).1⟩) hit

end
end T21.CaseGeometry
