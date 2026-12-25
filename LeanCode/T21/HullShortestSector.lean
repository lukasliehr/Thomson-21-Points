import T21.HullCircularGaps
namespace T21.CaseGeometry
open Finset
open T21.TangentCircle
open scoped RealInnerProductSpace
noncomputable section
def Faceted.neighbors {Y} (A : Faceted Y) (i : Label) := univ.filter fun j => adjacent A.mask i j=true
theorem Faceted.neighbor_iff {Y} (A : Faceted Y) (i j : Label) : j∈A.neighbors i ↔ adjacent A.mask i j=true := by simp [Faceted.neighbors]

theorem Faceted.vertex_tile {Y} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Label) : ∃ s∈A.tiles,i∈s := by
  classical
  have self : ⟪Y i,Y i⟫=1 := by simp [real_inner_self_eq_norm_sq,hy.2]
  let P : SupportingPlane Y := ⟨Y i,1,hy.2 _,fun j => by simpa [hy.2] using real_inner_le_norm (Y i) (Y j),i,self⟩
  have v : Y i ∈ frontier (convexHull ℝ (Set.range Y)) :=
    P.in_boundary (subset_convexHull ℝ _ ⟨i,(P.mem_labels i).mpr self,rfl⟩)
  rw [A.boundary_tiles hy hh cap] at v
  simp only [Set.mem_iUnion,exists_prop] at v
  obtain ⟨s,hs,inside⟩ := v
  refine ⟨s,hs,?_⟩
  by_contra missing
  have cut : geomCell Y s ⊆ {x | ⟪Y i,x⟫<1} := convexHull_min (by
    rintro _ ⟨j,hj,rfl⟩
    exact exposed_by_label hy (fun eq => missing (eq ▸ hj))) (convex_halfSpace_lt ((innerSL ℝ (Y i)).isLinear) 1)
  have bad : ⟪Y i,Y i⟫<1 := cut inside
  exact self.not_lt bad

theorem Faceted.neighbors_nonempty {Y} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Label) : (A.neighbors i).Nonempty := by
  obtain ⟨s,hs,hi⟩ := A.vertex_tile hy hh cap i
  have non : ¬s⊆{i} := fun incl => by have n := Finset.card_le_card incl; rw [A.tile_card hs,card_singleton] at n; omega
  obtain ⟨j,hj,ji⟩ := Finset.not_subset.mp non
  have ij : i≠j := fun eq => ji (by simp [eq])
  exact ⟨j,(A.neighbor_iff ..).mpr ((A.edge ..).mpr ⟨ij,s,hs,hi,hj⟩)⟩

def az {Y : Config} {i : Label} (F : TangentFrame (Y i)) (j : Label) := (F.project (Y j)).arg
def turn {Y : Config} {i : Label} (F : TangentFrame (Y i)) (j k : Label) := gap (az F j) (az F k)
theorem turn_pos {Y : Config} {i : Label} (F : TangentFrame (Y i)) {j k}
    (ne : az F j≠az F k) : 0<turn F j k ∧ turn F j k<2*Real.pi :=
  gap_positive (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) ne

theorem Faceted.not_straight {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Label} (F : TangentFrame (Y i))
    (t : {i,j,k}∈A.tiles) (ij : i≠j) (ik : i≠k) (jk : j≠k) : turn F j k≠Real.pi := by
  intro eq
  let u := F.project (Y j); let v := F.project (Y k)
  have ep := A.tile_triangle ij ik jk t
  have uj : u≠0 := A.nonzero_projection hy hh cap F ep.2.2.2.1
  have vj : v≠0 := A.nonzero_projection hy hh cap F ((A.mask_sym ..).trans ep.2.2.2.2.2)
  have opp : ray v.arg= -ray u.arg := by
    rw [←shifted u.arg v.arg,show gap u.arg v.arg=Real.pi from eq]
    apply Complex.ext <;> simp [ray]
  let w := -(‖v‖/‖u‖)
  have proj : v=w • u+(0:ℝ) • u := by
    rw [zero_smul,add_zero]
    calc
      v = ‖v‖ • ray v.arg := (ray_arg v).symm
      _ = w • (‖u‖ • ray u.arg) := by
        rw [opp,smul_neg,smul_smul,show w*‖u‖= -‖v‖ by dsimp [w]; field_simp [norm_ne_zero_iff.mpr uj]]; simp
      _ = _ := by rw [ray_arg]
  obtain ⟨z,model⟩ := F.combination (hy.2 i) proj
  rw [zero_smul,add_zero] at model
  have nz := A.side_nonzero hy hh cap t ij ik jk
  apply nz
  rw [model,map_add,map_smul,map_smul,side_first,side_second,smul_zero,zero_add]
  simp

theorem Faceted.minimal_short {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Label} (F : TangentFrame (Y i))
    (t : {i,j,k}∈A.tiles) (ij : i≠j) (ik : i≠k) (jk : j≠k) (short : turn F j k < Real.pi)
    {l : Label} (adj : adjacent A.mask i l=true) (jl : j≠l) : turn F j k ≤ turn F j l := by
  by_contra! between
  have kl : k≠l := fun e => by subst l; exact (lt_irrefl _) between
  have tri := A.tile_triangle ij ik jk t
  have qj := tri.2.2.2.1
  have qk : adjacent A.mask i k=true := (A.mask_sym ..).trans tri.2.2.2.2.2
  have u := A.nonzero_projection hy hh cap F qj
  have v := A.nonzero_projection hy hh cap F qk
  have z := A.nonzero_projection hy hh cap F adj
  have delta := (turn_pos F (fun eq => jl (A.azimuth_injective hy hh cap F qj adj eq))).1
  obtain ⟨s,t',sp,tp,eq⟩ := inside_positive_cone u v z delta between short
  obtain ⟨r,model⟩ := F.combination (hy.2 i) eq
  exact A.no_inner_ray hy hh cap t ij ik jk jl kl adj sp tp model

end
end T21.CaseGeometry
