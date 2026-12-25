import T21.HullEdgeIncidence
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem step_one (x : ℝ) : ∃ e : ℝ,0<e ∧ 0<1+e*x := by
  let d := 1+|x|
  have dp : 0<d := by dsimp [d]; positivity
  refine ⟨1/d,one_div_pos.mpr dp,?_⟩
  rw [show 1+1/d*x=(d+x)/d by field_simp <;> ring]
  apply div_pos _ dp
  dsimp [d]; linarith only [neg_abs_le x]

theorem Faceted.no_inner_ray {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (Y i)) {i j k l : Label} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (jl : j≠l) (kl : k≠l) (edge : adjacent A.mask i l=true)
    {r s t : ℝ} (sp : 0<s) (tp : 0<t) :
    Y l ≠ r • Y i+s • Y j+t • Y k := by
  intro eq
  obtain ⟨il,u,hu,iu,lu⟩ := (A.edge i l).mp edge
  obtain ⟨g,ig,lg,rfl⟩ := third_of_tile (A.tile_card hu) il iu lu
  obtain ⟨e,ep,cost⟩ := step_one r
  let x := Y i+e • Y l
  let u := 1+e*r; let v := e*s; let w := e*t
  have vp : 0<v := mul_pos ep sp
  have wp : 0<w := mul_pos ep tp
  have total : 0<u+v+w := by linarith only [cost,vp,wp]
  have xu : x=u • Y i+v • Y j+w • Y k := by
    dsimp [x,u,v,w]; rw [eq]; simp only [smul_add,smul_smul,add_smul,one_smul]; abel
  have a : (u+v+w)⁻¹ • x ∈ geomCell Y {i,j,k} := xu.symm ▸ normalized_triple Y i j k cost.le vp.le wp.le total
  have sum2 : 0<1+e := by linarith only [ep]
  have b : (1+e)⁻¹ • x∈geomCell Y {i,l,g} := by
    simpa only [x,one_smul,add_zero,zero_smul] using normalized_triple Y i l g (by norm_num : (0:ℝ)≤1) ep.le (by norm_num : (0:ℝ)≤0) (by linarith only [ep] : 0<1+e+0)
  have same := boundary_same_ray hy hh cap (inv_pos.mpr total) (inv_pos.mpr sum2) x
    (A.tile_boundary hy hh cap tile a) (A.tile_boundary hy hh cap hu b)
  have both : (u+v+w)⁻¹ • x ∈ geomCell Y {i,j,k} ∩ geomCell Y {i,l,g} := ⟨a,same.symm ▸ b⟩
  rw [A.tile_intersection hy hh cap tile hu] at both
  have nz := A.side_nonzero hy hh cap tile ij ik jk
  have part (a b : V) : sideMap (Y i) a b = -sideMap (Y i) b a := by
    change PhysicalFace.oriented _ _ _ = -PhysicalFace.oriented _ _ _
    unfold PhysicalFace.oriented; ring
  by_cases ge : g=j
  · have sub : ({i,j,k}:Finset Label) ∩ {i,l,g} ⊆ {i,j} := by intro p hv; simp at hv ⊢; grind
    have z := span_pair_side Y i j (cell_mono Y sub both)
    change sideMap (Y i) (Y j) ((u+v+w)⁻¹ • x)=0 at z
    rw [xu,map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second] at z
    simp only [smul_eq_mul,mul_zero,add_zero,zero_add] at z
    exact (mul_ne_zero (inv_ne_zero total.ne') (mul_ne_zero wp.ne' nz)) z
  · have sub : ({i,j,k}:Finset Label) ∩ {i,l,g} ⊆ {i,k} := by intro p hv; simp at hv ⊢; grind
    have z := span_pair_side Y i k (cell_mono Y sub both)
    change sideMap (Y i) (Y k) ((u+v+w)⁻¹ • x)=0 at z
    rw [xu,map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second,part (Y k) (Y j)] at z
    simp only [smul_eq_mul,mul_zero,add_zero,zero_add] at z
    exact (mul_ne_zero (inv_ne_zero total.ne') (mul_ne_zero vp.ne' (neg_ne_zero.mpr nz))) z

end
end T21.CaseGeometry
