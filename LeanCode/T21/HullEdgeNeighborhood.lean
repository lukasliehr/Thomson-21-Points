import T21.HullOrientedSides
namespace T21.CaseGeometry
open Finset Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section

theorem third_of_tile {s : Finset Label} (sz : s.card=3) {i j : Label} (ij : i≠j) (hi : i∈s) (hj : j∈s) :
    ∃ k, i≠k ∧ j≠k ∧ s={i,j,k} := by
  have no : ¬s⊆{i,j} := fun sub => by have := (Finset.card_le_card sub).trans (Finset.card_le_two); omega
  obtain ⟨k,hk,ne⟩ := Finset.not_subset.mp no
  have ki : k≠i := fun e => ne (by simp [e])
  have kj : k≠j := fun e => ne (by simp [e])
  refine ⟨k,ki.symm,kj.symm,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  · rw [sz]; simp [ij,ki.symm,kj.symm]

def edgeMid (a b : V) := (1/2:ℝ) • a+(1/2:ℝ) • b
theorem midpoint_mem (Y : Config) (i j : Label) : edgeMid (Y i) (Y j)∈geomCell Y {i,j} := by
  have v (l : Label) (h : l∈({i,j}:Finset Label)) : Y l∈geomCell Y {i,j} := subset_convexHull ℝ _ ⟨l,h,rfl⟩
  exact (convex_convexHull ℝ (Y '' (({i,j}:Finset Label):Set Label))) (v i (by simp)) (v j (by simp))
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)

private theorem midpoint_vertex {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Label} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) {s : Finset Label} (hs : s∈A.tiles)
    (hp : edgeMid (Y i) (Y j)∈geomCell Y s) : i∈s := by
  have t : edgeMid (Y i) (Y j)∈geomCell Y {i,j,k} := cell_mono Y (by intro x hx; simp at hx ⊢; grind) (midpoint_mem Y i j)
  have both : edgeMid (Y i) (Y j)∈ geomCell Y {i,j,k} ∩ geomCell Y s := ⟨t,hp⟩
  rw [A.tile_intersection hy hh cap tile hs] at both
  by_contra missing
  have sub : ({i,j,k}:Finset Label)∩s ⊆ {j,k} := by intro x hx; simp at hx ⊢; grind
  have z := span_pair_side Y j k (cell_mono Y sub both)
  change sideMap (Y j) (Y k) ((1/2:ℝ) • Y i+(1/2:ℝ) • Y j)=0 at z
  rw [map_add,map_smul,map_smul,side_first,side_cyclic] at z
  have nz := A.side_nonzero hy hh cap tile ij ik jk
  simp only [smul_eq_mul,mul_zero,add_zero] at z
  exact nz (by linarith only [z])

theorem Faceted.midpoint_labels {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Label} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) {s : Finset Label} (hs : s∈A.tiles)
    (hp : edgeMid (Y i) (Y j)∈geomCell Y s) : i∈s ∧ j∈s := by
  refine ⟨midpoint_vertex A hy hh cap tile ij ik jk hs hp,?_⟩
  have rev : ({j,i,k}:Finset Label)={i,j,k} := by ext p; simp [or_left_comm]
  apply midpoint_vertex A hy hh cap (rev ▸ tile) ij.symm jk ik hs
  simpa [edgeMid,add_comm] using hp

theorem Faceted.near_edge {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Label} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∀ᶠ p in 𝓝 (edgeMid (Y i) (Y j)), p∈frontier (convexHull ℝ (range Y)) →
      ∃ s∈A.tiles,i∈s ∧ j∈s ∧ p∈geomCell Y s := by
  classical
  let discarded := A.tiles.filter (fun s => ¬(i∈s ∧ j∈s))
  let D := ⋃ s∈discarded, geomCell Y s
  have cl : IsClosed D := discarded.finite_toSet.isClosed_biUnion fun s _ =>
    ((s.finite_toSet.image Y).isCompact_convexHull ℝ).isClosed
  have absent : edgeMid (Y i) (Y j) ∉ D := by
    simp only [D,Set.mem_iUnion,exists_prop,not_exists]
    rintro s ⟨hs,hp⟩
    exact (mem_filter.mp hs).2 (A.midpoint_labels hy hh cap tile ij ik jk (mem_filter.mp hs).1 hp)
  filter_upwards [cl.isOpen_compl.mem_nhds absent] with p outside hp
  rw [A.boundary_tiles hy hh cap] at hp
  simp only [Set.mem_iUnion,exists_prop] at hp
  obtain ⟨s,hs,atS⟩ := hp
  have good : i∈s ∧ j∈s := by
    by_contra no
    apply outside
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hs,no⟩,atS⟩⟩
  exact ⟨s,hs,good.1,good.2,atS⟩

end
end T21.CaseGeometry
