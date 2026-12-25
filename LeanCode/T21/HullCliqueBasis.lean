import T21.HullEdgesDisjoint
import T21.HullNeighborAzimuth
/-! `h` is any support height with `2 h² ≥ 1` (0.7072 is enough): then the product of an edge is positive. -/
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem Faceted.edge_positive {Y : Config} (A : Faceted Y) (hy : admissible Y)
    {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j : Label} (e : adjacent A.mask i j=true) (hh : 0≤h := by norm_num) (h2 : 1≤2*h^2 := by norm_num) :
    0 < inner ℝ (Y i) (Y j) := by
  obtain ⟨n,s,hn,hs,a,b,_⟩ := A.edge_support cap e
  have lower := edge_product_of_support hn (hy.2 i) (hy.2 j) hh (hs.trans_eq a.symm) (hs.trans_eq b.symm)
  linarith only [lower,h2]

theorem Faceted.clique_not_linear {Y : Config} (A : Faceted Y) (hy : admissible Y)
    {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Label} (cy : triangle A.mask i j k) (u v : ℝ) (hh : 0≤h := by norm_num) (h2 : 1≤2*h^2 := by norm_num) :
    Y k≠u • Y i+v • Y j := by
  intro eq
  obtain ⟨ij,jk,ki,e,f,g⟩ := cy
  have ac : adjacent A.mask i k=true := (A.mask_sym ..).trans g
  have rel := congrArg (fun p : V => ⟪Y i,p⟫) eq
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hy.2,one_pow,mul_one] at rel
  have sig : 0<u ∨ 0<v := by
    by_contra! bad
    have m := mul_nonpos_of_nonpos_of_nonneg bad.2 (A.edge_positive hy cap e hh h2).le
    linarith only [m,bad.1,rel,A.edge_positive hy cap ac hh h2]
  obtain ⟨n,d,_,hd,ni,nj,nmax⟩ := A.edge_support cap e
  have up := nmax k
  rw [eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,ni,nj,←add_mul] at up
  have d0 : 0<d := by linarith only [hd,hh]
  have total : u+v≤1 := by
    by_contra! gt; linarith only [up,mul_lt_mul_of_pos_right gt d0]
  have lower : 1≤u+v := by
    rcases sig with pu|pv
    · obtain ⟨m,q,_,high,mj,mk,upper⟩ := A.edge_support cap f
      have q0 : 0<q := by linarith only [high,hh]
      have ev := congrArg (fun x : V => ⟪m,x⟫) eq
      simp only [inner_add_right,real_inner_smul_right,mj,mk] at ev
      by_contra! lt
      have sm := mul_lt_mul_of_pos_right lt q0
      have lo := mul_le_mul_of_nonneg_left (upper i) pu.le
      linarith only [sm,ev,lo]
    · obtain ⟨m,q,_,high,mi,mk,upper⟩ := A.edge_support cap ac
      have q0 : 0<q := by linarith only [high,hh]
      have ev := congrArg (fun x : V => ⟪m,x⟫) eq
      simp only [inner_add_right,real_inner_smul_right,mi,mk] at ev
      by_contra! lt
      have sm := mul_lt_mul_of_pos_right lt q0
      have lo := mul_le_mul_of_nonneg_left (upper j) pv.le
      linarith only [sm,ev,lo]
  have weights := le_antisymm total lower
  have norm := norm_add_sq_real (u • Y i) (v • Y j)
  rw [←eq,hy.2] at norm
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hy.2,one_pow,mul_one,real_inner_smul_left,real_inner_smul_right] at norm
  have gap := (sub_pos.mpr (exposed_by_label hy ij)).ne'
  have cross : u*v*(1-⟪Y i,Y j⟫)=0 := by nlinarith only [congrArg (fun t : ℝ => t^2) weights,norm]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp cross).resolve_right gap) with zu|zv
  · rw [zu,zero_add] at weights
    rw [zu,weights,zero_smul,one_smul,zero_add] at eq
    exact jk (hy.1 eq.symm)
  · rw [zv,add_zero] at weights
    rw [zv,weights,zero_smul,one_smul,add_zero] at eq
    exact ki (hy.1 eq)

theorem Faceted.clique_side_nonzero {Y : Config} (A : Faceted Y) (hy : admissible Y)
    {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Label} (cy : triangle A.mask i j k) (hh : 0≤h := by norm_num) (h2 : 1≤2*h^2 := by norm_num) :
    sideMap (Y i) (Y j) (Y k) ≠ 0 := by
  obtain ⟨_,s,hs,si,sj⟩ := (A.edge ..).mp cy.2.2.2.1
  obtain ⟨l,il,jl,rfl⟩ := third_of_tile (A.tile_card hs) cy.1 si sj
  have nz := A.side_nonzero hy hh cap hs cy.1 il jl
  have sp := basis_expand (Y i) (Y j) (Y l) (Y k) nz
  intro e
  rw [e,zero_div,zero_smul,add_zero] at sp
  exact A.clique_not_linear hy cap cy _ _ hh h2 sp

end
end T21.CaseGeometry
