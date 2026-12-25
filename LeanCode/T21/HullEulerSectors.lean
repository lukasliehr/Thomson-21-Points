import T21.HullDartEncoding
import T21.HullLinkCycle
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem avoid_planes {ι : Type} (g : ι → V →ₗ[ℝ] ℝ) (nz : ∀ i,∃ p,g i p≠0) (s : Finset ι) :
    ∃ v : V,∀ i∈s,g i v≠0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := nz i
    let bad := (insert i s).image (fun j => -g j p/g j q)
    obtain ⟨t,good⟩ := Infinite.exists_notMem_finset bad
    refine ⟨p+t • q,fun j hj => ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    intro e
    by_cases zero : g j q=0
    · rw [zero,mul_zero,add_zero] at e
      rcases mem_insert.mp hj with rfl|inside
      · exact hq zero
      · exact hp j inside e
    · apply good
      exact mem_image.mpr ⟨j,hj,(div_eq_iff zero).mpr (by linarith only [e])⟩

namespace Faceted
variable {Y : Config} (A : Faceted Y)

def Generic (v : V) := ∀ i j, adjacent A.mask i j=true → sideMap (Y i) (Y j) v≠0

theorem generic_dir (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) :
    ∃ v : V,v≠0 ∧ A.Generic v := by
  classical
  let E := Hull27.Ends A.atlas
  let g (e : E) := sideMap (Y e.val.1) (Y e.val.2)
  have nz (e : E) : ∃ p,g e p≠0 := by
    obtain ⟨ne,f,hf,i,j⟩ := (A.edge ..).mp e.2
    obtain ⟨k,a,b,rfl⟩ := third_of_tile (A.tile_card hf) ne i j
    exact ⟨Y k,A.side_nonzero hy hh cap hf ne a b⟩
  obtain ⟨v,ok⟩ := avoid_planes g nz univ
  have good : A.Generic v := fun i j e => ok ⟨(i,j),e⟩ (mem_univ _)
  obtain ⟨j,hj⟩ := A.neighbors_nonempty hy hh cap 0
  have test := good _ _ ((A.neighbor_iff ..).mp hj)
  exact ⟨v,fun e => test (by rw [e,map_zero]),good⟩

theorem strict_tile {i j k : Label} {t : Finset Label} {a b c u : ℝ}
    (nz : sideMap (Y i) (Y j) (Y k)≠0) (up : 0<u) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (inside : u • (a • Y i+b • Y j+c • Y k)∈geomCell Y t)
    (sub : t⊆{i,j,k}) : {i,j,k}⊆t := by
  have hi : i∈t := by
    by_contra miss
    have incl : t⊆{j,k} := by intro l hl; have := sub hl; simp at this ⊢;grind
    have e : sideMap (Y j) (Y k) (u • (a • Y i+b • Y j+c • Y k))=0 :=
      span_pair_side Y j k (cell_mono Y incl inside)
    rw [map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second,side_cyclic] at e
    simp [up.ne',ap.ne',nz] at e
  have hj : j∈t := by
    by_contra miss
    have incl : t⊆{k,i} := by intro l hl; have := sub hl; simp at this ⊢;grind
    have e : sideMap (Y k) (Y i) (u • (a • Y i+b • Y j+c • Y k))=0 :=
      span_pair_side Y k i (cell_mono Y incl inside)
    rw [map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second,side_cyclic,side_cyclic] at e
    simp [up.ne',bp.ne',nz] at e
  have hk : k∈t := by
    by_contra miss
    have incl : t⊆{i,j} := by intro l hl; have := sub hl; simp at this ⊢;grind
    have e : sideMap (Y i) (Y j) (u • (a • Y i+b • Y j+c • Y k))=0 :=
      span_pair_side Y i j (cell_mono Y incl inside)
    rw [map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second] at e
    simp [up.ne',cp.ne',nz] at e
  exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))

def hitSector (v : V) (i j k : Label) := 0<sideMap (Y i) (Y j) v ∧ 0<sideMap (Y k) (Y i) v

theorem sector_coeff {v : V} {i j k : Label} (p : A.positiveFace i j k) (hit : hitSector (Y:=Y) v i j k) :
    ∃ a b c : ℝ, 0<b ∧ 0<c ∧ v=a • Y i+b • Y j+c • Y k := by
  have e := basis_expand (Y i) (Y j) (Y k) v p.2.ne'
  exact ⟨_,_,_,div_pos ((side_cyclic (Y k) (Y i) v).symm ▸ hit.2) p.2,div_pos hit.1 p.2,e⟩

theorem unique_sector (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (facial : faces A.mask⊆A.tiles) {v : V} {i j k l m : Label}
    (p : A.positiveFace i j k) (q : A.positiveFace i l m)
    (one : hitSector (Y:=Y) v i j k) (two : hitSector (Y:=Y) v i l m) :
    ({i,j,k}:Finset Label)={i,l,m} := by
  obtain ⟨a,b,c,hb,hc,ex⟩ := A.sector_coeff p one
  obtain ⟨d,e,f,he,hf,ey⟩ := A.sector_coeff q two
  let z := max (-a) (-d) + 1
  have ha : 0<z+a := by dsimp [z];linarith only [le_max_left (-a) (-d)]
  have hd : 0<z+d := by dsimp [z];linarith only [le_max_right (-a) (-d)]
  let w := z • Y i+v
  have hv : w=(z+a) • Y i+b • Y j+c • Y k := by unfold w;rw [ex,add_smul z a];abel
  have hw : w=(z+d) • Y i+e • Y l+f • Y m := by unfold w;rw [ey,add_smul z d];abel
  have h1 := add_pos (add_pos ha hb) hc
  have h2 := add_pos (add_pos hd he) hf
  have a1 : (z+a+b+c)⁻¹ • w∈geomCell Y {i,j,k} :=
    hv.symm ▸ normalized_triple Y i j k ha.le hb.le hc.le h1
  have a2 : (z+d+e+f)⁻¹ • w∈geomCell Y {i,l,m} :=
    hw.symm ▸ normalized_triple Y i l m hd.le he.le hf.le h2
  have left := facial (triangle_in_faces A.mask_sym p.1)
  have right := facial (triangle_in_faces A.mask_sym q.1)
  have eq := boundary_same_ray hy hh cap (inv_pos.mpr h1) (inv_pos.mpr h2) w
    (A.tile_boundary hy hh cap left a1) (A.tile_boundary hy hh cap right a2)
  have inside : (z+a+b+c)⁻¹ • w∈geomCell Y {i,j,k} ∩ geomCell Y {i,l,m} := ⟨a1,eq.symm ▸ a2⟩
  rw [A.tile_intersection hy hh cap left right,hv] at inside
  have sub := strict_tile p.2.ne' (inv_pos.mpr h1) ha hb hc inside (inter_subset_left ..)
  exact Finset.eq_of_subset_of_card_le (sub.trans (inter_subset_right ..)) (by rw [A.tile_card left,A.tile_card right])

end Faceted
end
end T21.CaseGeometry
