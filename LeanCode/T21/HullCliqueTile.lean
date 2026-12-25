import T21.HullCliqueBasis
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

def EmptyCycle (Y : Config) (i j k : Label) : Prop := ∀ l : Label,i≠l → j≠l → k≠l →
    ∀ r s t : ℝ,0<r → 0<s → 0<t → Y l≠r • Y i+s • Y j+t • Y k

private theorem no_sector {Y : Config} (A : Faceted Y) (hy : admissible Y)
    {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k l : Label} (cy : triangle A.mask i j k)
    (empty : EmptyCycle Y i j k) (il : i≠l) (jl : j≠l) (kl : k≠l) (adj : adjacent A.mask i l=true)
    {r s t : ℝ} (sp : 0<s) (tp : 0<t) : Y l≠r • Y i+s • Y j+t • Y k := by
  intro eq
  rcases lt_trichotomy r 0 with neg|zero|pos
  · have cross : (-r) • Y i+(1:ℝ) • Y l=s • Y j+t • Y k := by
      rw [one_smul,eq,neg_smul]; abel
    exact A.no_crossing_edges hy hh cap adj cy.2.2.2.2.1 cy.1 cy.2.2.1.symm jl.symm kl.symm
      (neg_pos.mpr neg) (by norm_num : (0:ℝ)<1) sp tp cross
  · rw [zero,zero_smul,zero_add] at eq
    exact A.not_edge_cone hy hh cap cy.2.2.2.2.1 jl.symm kl.symm sp tp eq
  · exact empty _ il jl kl _ _ _ pos sp tp eq

theorem Faceted.cycle_tile {Y : Config} (A : Faceted Y) (hy : admissible Y)
    {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Label} (cy : triangle A.mask i j k)
    (empty : EmptyCycle Y i j k) (hh : 0≤h := by norm_num) (h2 : 1≤2*h^2 := by norm_num) : {i,j,k}∈A.tiles := by
  have ej := cy.2.2.2.1
  have ek : adjacent A.mask i k=true := (A.mask_sym ..).trans cy.2.2.2.2.2
  let det (p : Label) := sideMap (Y i) (Y j) (Y p)
  have ck : det k≠0 := A.clique_side_nonzero hy cap cy hh h2
  obtain ⟨ij,s,hs,si,sj⟩ := (A.edge ..).mp ej
  obtain ⟨z,iz,jz,rfl⟩ := third_of_tile (A.tile_card hs) ij si sj
  have nz : det z≠0 := A.side_nonzero hy hh cap hs ij iz jz
  have choose : ∃ x : Label, i≠x ∧ j≠x ∧ {i,j,x}∈A.tiles ∧ 0<det x*det k := by
    rcases lt_or_gt_of_ne (mul_ne_zero nz ck) with neg|pos
    · obtain ⟨y,iy,jy,_,face,opp⟩ := A.other_side hy hh cap hs ij iz jz
      refine ⟨y,iy,jy,face,?_⟩
      change det z*det y<0 at opp
      rcases mul_neg_iff.mp opp with ⟨a,b⟩|⟨a,b⟩ <;> rcases mul_neg_iff.mp neg with ⟨c,d⟩|⟨c,d⟩ <;>
        first | exact mul_pos b d | exact mul_pos_of_neg_of_neg b d | linarith only [a,c]
    · exact ⟨z,iz,jz,hs,pos⟩
  obtain ⟨x,ix,jx,tile,pos⟩ := choose
  by_cases same : x=k
  · exact same ▸ tile
  exfalso
  let u := sideMap (Y x) (Y j) (Y k)/det k
  let v := sideMap (Y i) (Y x) (Y k)/det k
  let w := det x/det k
  have wp : 0<w := by rcases mul_pos_iff.mp pos with ⟨a,b⟩|⟨a,b⟩; exact div_pos a b; exact div_pos_of_neg_of_neg a b
  have model : Y x=u • Y i+v • Y j+w • Y k := basis_expand _ _ _ _ ck
  have ex : adjacent A.mask i x=true := (A.edge ..).mpr ⟨ix,_,tile,by simp,by simp⟩
  rcases lt_trichotomy v 0 with neg|zero|pp
  · have solved : Y k=(-u/w) • Y i+(-v/w) • Y j+(1/w) • Y x := by
      rw [model,smul_add,smul_add,smul_smul,smul_smul,smul_smul,one_div,inv_mul_cancel₀ wp.ne',one_smul,
        show -u/w= -(w⁻¹*u) by ring,show -v/w= -(w⁻¹*v) by ring,neg_smul,neg_smul]
      abel
    exact A.no_inner_ray hy hh cap tile ij ix jx cy.2.1 same ek (div_pos (neg_pos.mpr neg) wp) (one_div_pos.mpr wp) solved
  · obtain ⟨F⟩ := tangent_frame (Y i) (hy.2 i)
    rw [zero,zero_smul,add_zero] at model
    have proj := congrArg F.project model
    simp only [map_add,map_smul,F.root (hy.2 i),smul_zero,zero_add] at proj
    have arg : (F.project (Y x)).arg=(F.project (Y k)).arg := by
      rw [proj,Complex.real_smul,Complex.arg_real_mul _ wp]
    exact same (A.azimuth_injective hy hh cap F ex ek arg)
  · exact no_sector A hy hh cap cy empty ix jx (Ne.symm same) ex pp wp model

end
end T21.CaseGeometry
