import T21.HullFanOverlap
import T21.HullPolygonTiles
namespace T21.CaseGeometry.FanCoordinates
open Finset PlanarFan
noncomputable section
variable {Y : Config} {S : Finset Label}

theorem segment_image (F : FanCoordinates Y S) {j : Label} (hj : j∈S.erase F.anchor) :
    F.map '' convexHull ℝ ({0,rim F.a F.b F.c (F.slope j)} : Set Plane)=geomCell Y {F.anchor,j} := by
  rw [F.map.image_convexHull,geomCell]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,F.origin,F.point j hj]

private theorem ordered_overlap (F : FanCoordinates Y S) {i j k l : Label}
    (hi : i∈S.erase F.anchor) (hj : j∈S.erase F.anchor) (hk : k∈S.erase F.anchor) (hl : l∈S.erase F.anchor)
    (ij : F.slope i < F.slope j) (kl : F.slope k < F.slope l) (order : F.slope j ≤ F.slope k) :
    geomCell Y {F.anchor,i,j} ∩ geomCell Y {F.anchor,k,l} ⊆ geomCell Y ({F.anchor,i,j}∩{F.anchor,k,l}) := by
  classical
  rintro p ⟨hp,hq⟩
  rw [← F.tile_image hi hj] at hp
  rw [← F.tile_image hk hl] at hq
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,eq⟩ := hq
  obtain rfl := F.injective eq
  have a := cell_bounds ij (F.positive _ hi) (F.positive _ hj) hu
  have b := cell_bounds kl (F.positive _ hk) (F.positive _ hl) hv
  rcases lt_or_eq_of_le order with gap|touch
  · have x0 : v.1=0 := by
      by_contra ne
      have lt := mul_lt_mul_of_pos_right gap (lt_of_le_of_ne a.1 (Ne.symm ne))
      linarith only [lt,a.2.2.1,b.2.1]
    have y0 : v.2=0 := by have z := a.2.1; have z' := a.2.2.1; rw [x0] at z z'; linarith only [z,z']
    rw [show v=0 from Prod.ext x0 y0,F.origin]
    exact subset_convexHull ℝ _ ⟨F.anchor,by simp,rfl⟩
  · have same := F.separate hj hk touch
    subst k
    have on : v.2 = F.slope j*v.1 := le_antisymm a.2.2.1 b.2.1
    have hit := endpoint_segment ij (F.positive _ hi) (F.positive _ hj) (Or.inr rfl) hu on
    have seg : F.map v ∈ geomCell Y {F.anchor,j} := F.segment_image hj ▸ (Set.mem_image_of_mem F.map hit)
    apply convexHull_mono (Set.image_mono _) seg
    intro x hx; simp only [Finset.mem_coe,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp

theorem polygon_intersection (F : FanCoordinates Y S) {a b : Finset Label} (ha : a∈F.tiles) (hb : b∈F.tiles) :
    geomCell Y a ∩ geomCell Y b = geomCell Y (a∩b) := by
  classical
  apply Set.Subset.antisymm _ (Set.subset_inter (convexHull_mono (Set.image_mono (Finset.inter_subset_left ..)))
    (convexHull_mono (Set.image_mono (Finset.inter_subset_right ..))))
  obtain ⟨⟨i,j⟩,hit,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨k,l⟩,hits,rfl⟩ := mem_image.mp hb
  obtain ⟨active,h⟩ := mem_filter.mp hit
  obtain ⟨active',g⟩ := mem_filter.mp hits
  obtain ⟨hi,hj⟩ := mem_product.mp active
  obtain ⟨hk,hl⟩ := mem_product.mp active'
  rcases ordered_intervals h g with ⟨u,v⟩|ord|ord
  · have e := F.separate hi hk u
    have d := F.separate hj hl v
    change i=k at e
    change j=l at d
    subst k; subst l
    simp
  · exact F.ordered_overlap hi hj hk hl h.2.2.1 g.2.2.1 ord
  · rw [Set.inter_comm,Finset.inter_comm]
    exact F.ordered_overlap hk hl hi hj g.2.2.1 h.2.2.1 ord

end
end T21.CaseGeometry.FanCoordinates
