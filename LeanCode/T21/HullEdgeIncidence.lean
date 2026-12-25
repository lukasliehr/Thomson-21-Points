import T21.HullSecondTriangle
import T21.HullMask
import T21.HullFaceSupport
namespace T21.CaseGeometry
open Finset
noncomputable section

def Faceted.mask {Y} (A : Faceted Y) := graphWord (tileEdge A.tiles)
theorem Faceted.maskFits {Y} (A : Faceted Y) : Pair.FitsRows A.mask := fits_graphWord _
theorem Faceted.edge {Y} (A : Faceted Y) (i j : Label) :
    adjacent A.mask i j=true ↔ i≠j ∧ ∃ t∈A.tiles,i∈t ∧ j∈t := by
  rw [Faceted.mask,adjacent_graphWord,tileEdge_true]
theorem Faceted.mask_sym {Y} (A : Faceted Y) (i j : Label) : adjacent A.mask i j=adjacent A.mask j i := by
  rw [Faceted.mask,adjacent_graphWord,adjacent_graphWord,tile_edge_sym]
theorem Faceted.mask_loop {Y} (A : Faceted Y) (i : Label) : adjacent A.mask i i=false := by
  rw [Faceted.mask,adjacent_graphWord,tile_edge_loop]
theorem Faceted.face_eq {Y} (A : Faceted Y) (facial : faces A.mask ⊆ A.tiles) : faces A.mask=A.tiles :=
  Finset.Subset.antisymm facial (fun t ht => tile_is_clique A t ht)
theorem Faceted.tile_triangle {Y} (A : Faceted Y) {i j k : Label}
    (hi : i≠j) (hk : i≠k) (hj : j≠k) (t : {i,j,k}∈A.tiles) : triangle A.mask i j k := by
  refine ⟨hi,hj,hk.symm,(A.edge ..).mpr ⟨hi,_,t,by simp,by simp⟩,(A.edge ..).mpr ⟨hj,_,t,by simp,by simp⟩,
    (A.edge ..).mpr ⟨hk.symm,_,t,by simp,by simp⟩⟩

theorem Faceted.two_incident {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (i j : Label) (edge : adjacent A.mask i j=true) :
    ((univ : Finset Label).filter fun k => triangle A.mask i j k).card=2 := by
  obtain ⟨ij,s,hs,hi,hj⟩ := (A.edge i j).mp edge
  obtain ⟨k,ik,jk,rfl⟩ := third_of_tile (A.tile_card hs) ij hi hj
  obtain ⟨l,il,jl,kl,hother,across⟩ := A.other_side hy hh cap hs ij ik jk
  have eq : (univ.filter fun z => triangle A.mask i j z) = {k,l} := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hz
      by_contra! diff
      have zt := facial (triangle_in_faces A.mask_sym hz)
      have zk := A.opposite_sides hy hh cap hs zt ij ik jk hz.2.2.1.symm hz.2.1 diff.1.symm
      have zl := A.opposite_sides hy hh cap hother zt ij il jl hz.2.2.1.symm hz.2.1 diff.2.symm
      rcases mul_neg_iff.mp across with ac|ac <;> rcases mul_neg_iff.mp zk with v|v <;>
        rcases mul_neg_iff.mp zl with w|w <;> obtain ⟨a,b⟩ := ac <;> obtain ⟨c,d⟩ := v <;>
        obtain ⟨e,f⟩ := w <;> linarith
    · rintro (rfl|rfl)
      · exact A.tile_triangle ij ik jk hs
      · exact A.tile_triangle ij il jl hother
  rw [eq]
  simp [kl]

end
end T21.CaseGeometry
