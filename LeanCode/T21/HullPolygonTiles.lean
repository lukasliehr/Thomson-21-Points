import T21.HullFanCoordinates
namespace T21.CaseGeometry.FanCoordinates
open Finset PlanarFan
noncomputable section
variable {Y : Config} {S : Finset Label}

def slopes (F : FanCoordinates Y S) := (S.erase F.anchor).image F.slope
def pairs (F : FanCoordinates Y S) : Finset (Label × Label) := by
  classical
  exact ((S.erase F.anchor) ×ˢ (S.erase F.anchor)).filter (fun p => Consecutive F.slopes (F.slope p.1) (F.slope p.2))
def tiles (F : FanCoordinates Y S) : Finset (Finset Label) := F.pairs.image (fun p => {F.anchor,p.1,p.2})
theorem slope_card (F : FanCoordinates Y S) : F.slopes.card=(S.erase F.anchor).card :=
  card_image_of_injOn F.separate

theorem config_image (F : FanCoordinates Y S) : F.map '' fanHull F.a F.b F.c F.slopes = geomCell Y S := by
  classical
  rw [fanHull,F.map.image_convexHull,geomCell]
  congr 1
  ext z
  constructor
  · rintro ⟨p,(rfl|⟨u,hu,rfl⟩),rfl⟩
    · exact ⟨F.anchor,F.member,F.origin.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact ⟨i,(mem_erase.mp hi).2,(F.point i hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    by_cases eq : i=F.anchor
    · exact ⟨0,Set.mem_insert ..,eq ▸ F.origin⟩
    · have e := mem_erase.mpr ⟨eq,hi⟩
      exact ⟨rim F.a F.b F.c (F.slope i),Or.inr ⟨F.slope i,mem_image_of_mem _ e,rfl⟩,F.point i e⟩

theorem tile_image (F : FanCoordinates Y S) {i j : Label} (hi : i∈S.erase F.anchor) (hj : j∈S.erase F.anchor) :
    F.map '' cell F.a F.b F.c (F.slope i) (F.slope j) = geomCell Y {F.anchor,i,j} := by
  rw [cell,F.map.image_convexHull,geomCell]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,F.origin,F.point i hi,F.point j hj]

theorem tile_info (F : FanCoordinates Y S) {t : Finset Label} (ht : t∈F.tiles) :
    t⊆S ∧ t.card=3 := by
  classical
  obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp ht
  obtain ⟨co,gap⟩ := mem_filter.mp p
  obtain ⟨hi,hj⟩ := mem_product.mp co
  have ij : i≠j := fun e => gap.2.2.1.ne (congrArg F.slope e)
  refine ⟨?_,?_⟩
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact F.member
    · exact (mem_erase.mp hi).2
    · exact (mem_erase.mp hj).2
  · change ({F.anchor,i,j}:Finset Label).card=3
    simp [ij,Ne.symm (mem_erase.mp hi).1,Ne.symm (mem_erase.mp hj).1]

theorem polygon_cover (F : FanCoordinates Y S) (h3 : 3≤S.card) :
    geomCell Y S=⋃ t∈F.tiles,geomCell Y t := by
  classical
  ext p
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · intro hp
    rw [←F.config_image] at hp
    obtain ⟨u,hu,rfl⟩ := hp
    have many : 1<F.slopes.card := by rw [F.slope_card,card_erase_of_mem F.member]; omega
    have pos (x : ℝ) (hx : x∈F.slopes) : 0<quad F.a F.b F.c x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact F.positive _ hi
    obtain ⟨l,r,gap,ht⟩ := fan_cover many pos F.curvature hu
    obtain ⟨i,hi,el⟩ := mem_image.mp gap.1
    obtain ⟨j,hj,er⟩ := mem_image.mp gap.2.1
    subst l; subst r
    refine ⟨{F.anchor,i,j},mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,gap⟩,rfl⟩,?_⟩
    rw [←F.tile_image hi hj]
    exact ⟨u,ht,rfl⟩
  · rintro ⟨t,ht,hp⟩
    exact convexHull_mono (Set.image_mono (F.tile_info ht).1) hp

end
end T21.CaseGeometry.FanCoordinates
