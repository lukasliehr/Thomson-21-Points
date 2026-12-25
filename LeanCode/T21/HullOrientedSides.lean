import T21.HullTileCones
import T21.HullTriangularShell
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem choose_step (a b : ℝ) : ∃ t : ℝ, 0<t ∧ 0<1+t*a ∧ 0<1+t*b := by
  let d := 1+|a|+|b|
  have pos : 0<d := by dsimp [d]; positivity
  refine ⟨1/d,one_div_pos.mpr pos,?_,?_⟩
  · rw [show 1+1/d*a=(d+a)/d by field_simp <;> ring]
    apply div_pos _ pos
    dsimp [d]; linarith only [neg_abs_le a,abs_nonneg b]
  · rw [show 1+1/d*b=(d+b)/d by field_simp <;> ring]
    apply div_pos _ pos
    dsimp [d]; linarith only [neg_abs_le b,abs_nonneg a]

theorem Faceted.side_nonzero {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Label}
    (tri : {i,j,k}∈A.tiles) (ij : i≠j) (ik : i≠k) (jk : j≠k) : sideMap (Y i) (Y j) (Y k)≠0 := by
  obtain ⟨n,s,hn,high,on,_⟩ := A.tile_plane cap tri
  exact face_orientation_ne hy ij ik jk hn (hh.trans_lt high) (on i (by simp)) (on j (by simp)) (on k (by simp))

theorem Faceted.opposite_sides {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k l : Label}
    (t1 : {i,j,k}∈A.tiles) (t2 : {i,j,l}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (il : i≠l) (jl : j≠l) (kl : k≠l) :
    sideMap (Y i) (Y j) (Y k)*sideMap (Y i) (Y j) (Y l)<0 := by
  let a := Y i; let b := Y j; let c := Y k; let d := Y l
  let sc := sideMap a b c; let sd := sideMap a b d
  have nc : sc≠0 := A.side_nonzero hy hh cap t1 ij ik jk
  have nd : sd≠0 := A.side_nonzero hy hh cap t2 ij il jl
  by_contra! same
  have prod : 0<sc*sd := lt_of_le_of_ne same (Ne.symm (mul_ne_zero nc nd))
  let u := sideMap d b c/sc; let v := sideMap a d c/sc; let w := sd/sc
  have wp : 0<w := by
    rcases mul_pos_iff.mp prod with ⟨p,q⟩|⟨p,q⟩
    · exact div_pos q p
    · exact div_pos_of_neg_of_neg q p
  obtain ⟨e,ep,l0,r0⟩ := choose_step u v
  let x := a+b+e • d
  let x1 := 1+e*u; let x2 := 1+e*v; let x3 := e*w
  have epos : 0<x3 := mul_pos ep wp
  have defx : x=x1 • a+x2 • b+x3 • c := by
    change a+b+e • d = (1+e*u) • a+(1+e*v) • b+(e*w) • c
    have ex : d=u • a+v • b+w • c := basis_expand a b c d nc
    rw [ex]
    simp only [smul_add,smul_smul,add_smul,one_smul]
    abel
  have p1 : (x1+x2+x3)⁻¹ • x ∈ geomCell Y {i,j,k} :=
    defx.symm ▸ normalized_triple Y i j k l0.le r0.le epos.le (by linarith only [l0,r0,epos])
  have dt : 0<1+1+e := by linarith only [ep]
  have p2 : (1+1+e)⁻¹ • x∈geomCell Y {i,j,l} := by
    simpa only [x,one_smul] using normalized_triple Y i j l (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1) ep.le dt
  have eq := boundary_same_ray hy hh cap (inv_pos.mpr (by linarith only [l0,r0,epos] : 0<x1+x2+x3))
    (inv_pos.mpr dt) x (A.tile_boundary hy hh cap t1 p1) (A.tile_boundary hy hh cap t2 p2)
  have both : (1+1+e)⁻¹ • x∈geomCell Y {i,j,k} ∩ geomCell Y {i,j,l} := ⟨eq ▸ p1,p2⟩
  rw [A.tile_intersection hy hh cap t1 t2] at both
  have sub : ({i,j,k}:Finset Label)∩{i,j,l} ⊆ {i,j} := by intro p hp; simp at hp ⊢; grind
  have zero := span_pair_side Y i j (cell_mono Y sub both)
  change sideMap a b ((1+1+e)⁻¹ • (a+b+e • d))=0 at zero
  simp only [map_smul,map_add,side_first,side_second,zero_add,smul_eq_mul] at zero
  exact (mul_ne_zero (inv_ne_zero dt.ne') (mul_ne_zero ep.ne' nd)) zero

end
end T21.CaseGeometry
