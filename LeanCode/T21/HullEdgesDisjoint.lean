import T21.HullEdgeIncidence
import T21.HullSecondTriangle
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem first_label {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Label} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) {s : Finset Label} (hs : s∈A.tiles)
    {u v : ℝ} (up : 0<u) (vp : 0<v) (hp : u • Y i + v • Y j ∈ geomCell Y s)
    (own : u • Y i + v • Y j∈geomCell Y {i,j,k}) : i∈s := by
  have both : u • Y i + v • Y j∈ geomCell Y {i,j,k} ∩ geomCell Y s := ⟨own,hp⟩
  rw [A.tile_intersection hy hh cap tile hs] at both
  by_contra missing
  have sub : ({i,j,k}:Finset Label)∩s ⊆ {j,k} := by intro x hx; simp at hx ⊢; grind
  have z := span_pair_side Y j k (cell_mono Y sub both)
  change sideMap (Y j) (Y k) (u • Y i+v • Y j)=0 at z
  rw [map_add,map_smul,map_smul,side_first,side_cyclic] at z
  have nz := A.side_nonzero hy hh cap tile ij ik jk
  simpa only [smul_eq_mul,mul_zero,add_zero,mul_eq_zero,up.ne',nz,false_or] using z

theorem Faceted.no_crossing_edges {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k l : Label}
    (e : adjacent A.mask i j=true) (f : adjacent A.mask k l=true)
    (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l)
    {u v x z : ℝ} (up : 0<u) (vp : 0<v) (xp : 0<x) (zp : 0<z) :
    u • Y i+v • Y j≠x • Y k+z • Y l := by
  intro eq
  obtain ⟨ij,s,st,si,sj⟩ := (A.edge ..).mp e
  obtain ⟨kl,t,tt,tk,tl⟩ := (A.edge ..).mp f
  obtain ⟨a,ia,ja,rfl⟩ := third_of_tile (A.tile_card st) ij si sj
  obtain ⟨b,kb,lb,rfl⟩ := third_of_tile (A.tile_card tt) kl tk tl
  have uv := add_pos up vp; have xz := add_pos xp zp
  let p := u • Y i+v • Y j
  have own : (u+v)⁻¹ • p∈geomCell Y {i,j,a} := by
    simpa only [p,add_zero,zero_smul] using normalized_triple Y i j a up.le vp.le (by norm_num : (0:ℝ)≤0) (by linarith only [uv] : 0<u+v+0)
  have other : (x+z)⁻¹ • p∈geomCell Y {k,l,b} := by
    change (x+z)⁻¹ • (u • Y i+v • Y j) ∈ _
    rw [eq]
    simpa only [add_zero,zero_smul] using normalized_triple Y k l b xp.le zp.le (by norm_num : (0:ℝ)≤0) (by linarith only [xz] : 0<x+z+0)
  have same := boundary_same_ray hy hh cap (inv_pos.mpr uv) (inv_pos.mpr xz) p
    (A.tile_boundary hy hh cap st own) (A.tile_boundary hy hh cap tt other)
  have shared := same.symm ▸ other
  change (u+v)⁻¹ • (u • Y i+v • Y j)∈geomCell Y {k,l,b} at shared
  change (u+v)⁻¹ • (u • Y i+v • Y j)∈geomCell Y {i,j,a} at own
  rw [smul_add,smul_smul,smul_smul] at own shared
  have positive1 := mul_pos (inv_pos.mpr uv) up
  have positive2 := mul_pos (inv_pos.mpr uv) vp
  have m1 := first_label A hy hh cap st ij ia ja tt positive1 positive2 shared own
  have rev : ({j,i,a}:Finset Label)={i,j,a} := by ext v; simp [or_left_comm]
  have flip {C : Set V} {x y : V} (h : x+y∈C) : y+x∈C := (add_comm x y) ▸ h
  have m2 := first_label A hy hh cap (rev ▸ st) ij.symm ja ia tt positive2 positive1 (flip shared) (rev ▸ flip own)
  simp only [mem_insert,mem_singleton] at m1 m2
  grind

end
end T21.CaseGeometry
