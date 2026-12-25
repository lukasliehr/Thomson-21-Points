import T21.HullPolygonTiles
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

structure Faceted (Y : Config) where
  normal : ∀ S∈facetSets Y, SupportingPlane Y
  labels : ∀ S (hS : S∈facetSets Y), (normal S hS).labels=S
  coordinates : ∀ S∈facetSets Y, FanCoordinates Y S

def chooseFacets {Y : Config} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) : Faceted Y := by
  classical
  let N := fun S (hs : S∈facetSets Y) => Classical.choose ((mem_facets Y S).mp hs).2
  have ns (S) (hs : S∈facetSets Y) : (N S hs).labels=S := Classical.choose_spec ((mem_facets Y S).mp hs).2
  refine ⟨N,ns,fun S hs => ?_⟩
  let Q := N S hs
  have positive : 0<Q.d := by
    obtain ⟨i,hi⟩ := cap Q.n Q.unit
    exact hh.trans_lt (hi.trans_le (Q.upper i))
  have h3 := ((mem_facets Y S).mp hs).1
  have eq : Q.labels=S := ns S hs
  exact eq ▸ Classical.choice (Q.coordinates hy (eq ▸ h3) positive)

namespace Faceted
def tiles {Y} (A : Faceted Y) : Finset (Finset Label) :=
  (facetSets Y).attach.biUnion (fun s => (A.coordinates s.val s.property).tiles)

theorem mem_tiles {Y} (A : Faceted Y) (t : Finset Label) : t∈A.tiles ↔
    ∃ (S : Finset Label) (hS : S∈facetSets Y), t∈(A.coordinates S hS).tiles := by
  constructor
  · intro ht
    obtain ⟨s,_,h⟩ := mem_biUnion.mp ht
    exact ⟨s.val,s.property,h⟩
  · rintro ⟨s,hs,h⟩
    exact mem_biUnion.mpr ⟨⟨s,hs⟩,mem_attach ..,h⟩

theorem tile_card {Y} (A : Faceted Y) {t} (ht : t∈A.tiles) : t.card=3 := by
  obtain ⟨S,hs,h⟩ := (A.mem_tiles _).mp ht
  exact ((A.coordinates S hs).tile_info h).2

theorem tile_plane {Y} (A : Faceted Y) {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {t} (ht : t∈A.tiles) :
    ∃ (n : V) (d : ℝ), ‖n‖=1 ∧ h<d ∧ (∀ i∈t,⟪n,Y i⟫=d) ∧ ∀ i,⟪n,Y i⟫≤d := by
  obtain ⟨S,hs,ht⟩ := (A.mem_tiles _).mp ht
  let Q := A.normal S hs
  obtain ⟨i,hi⟩ := cap Q.n Q.unit
  refine ⟨Q.n,Q.d,Q.unit,hi.trans_le (Q.upper i),?_,Q.upper⟩
  intro j hj
  apply (Q.mem_labels j).mp
  rw [show Q.labels=S from A.labels S hs]
  exact ((A.coordinates S hs).tile_info ht).1 hj

theorem boundary_tiles {Y} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    frontier (convexHull ℝ (Set.range Y)) = ⋃ t∈A.tiles,geomCell Y t := by
  rw [boundary_facets hy hh cap]
  ext p
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨s,hs,hp⟩
    rw [(A.coordinates s hs).polygon_cover ((mem_facets Y s).mp hs).1] at hp
    simp only [Set.mem_iUnion,exists_prop] at hp
    obtain ⟨t,ht,hp⟩ := hp
    exact ⟨t,(A.mem_tiles _).mpr ⟨s,hs,ht⟩,hp⟩
  · rintro ⟨t,ht,hp⟩
    obtain ⟨s,hs,h⟩ := (A.mem_tiles _).mp ht
    exact ⟨s,hs,convexHull_mono (Set.image_mono ((A.coordinates s hs).tile_info h).1) hp⟩

end Faceted
end
end T21.CaseGeometry
