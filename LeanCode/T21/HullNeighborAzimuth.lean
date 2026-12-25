import T21.HullTangentFrame
namespace T21.CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem Faceted.edge_support {Y : Config} (A : Faceted Y) {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (Y i))
    {i j : Label} (edge : adjacent A.mask i j=true) :
    ∃ n : V, ∃ d : ℝ, ‖n‖=1 ∧ h<d ∧ ⟪n,Y i⟫=d ∧ ⟪n,Y j⟫=d ∧ ∀ k,⟪n,Y k⟫≤d := by
  obtain ⟨_,s,hs,hi,hj⟩ := (A.edge ..).mp edge
  obtain ⟨n,d,hn,hd,on,bound⟩ := A.tile_plane cap hs
  exact ⟨n,d,hn,hd,on _ hi,on _ hj,bound⟩

theorem Faceted.not_edge_cone {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (h0 : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Label} (edge : adjacent A.mask i j=true)
    (ki : k≠i) (kj : k≠j) {s t : ℝ} (hs : 0<s) (ht : 0<t) : Y k≠s • Y i+t • Y j := by
  intro eq
  obtain ⟨n,d,_,high,ni,nj,upper⟩ := A.edge_support cap edge
  have one := upper k
  rw [eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,ni,nj,←add_mul] at one
  have sum : s+t≤1 := by
    by_contra! big
    have bad := mul_lt_mul_of_pos_right big (h0.trans_lt high)
    linarith only [one,bad]
  have v := congrArg (fun x : V => ⟪Y k,x⟫) eq
  simp only [real_inner_self_eq_norm_sq,hy.2,one_pow,inner_add_right,real_inner_smul_right] at v
  have a := mul_lt_mul_of_pos_left (exposed_by_label hy ki) hs
  have b := mul_lt_mul_of_pos_left (exposed_by_label hy kj) ht
  linarith only [a,b,v,sum]

theorem Faceted.nonzero_projection {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (h0 : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j : Label} (frame : TangentFrame (Y i))
    (edge : adjacent A.mask i j=true) : frame.project (Y j)≠0 := by
  intro zero
  obtain ⟨n,d,_,high,ni,nj,_⟩ := A.edge_support cap edge
  have e := frame.kernel_line (hy.2 i) zero
  have nr := congrArg (fun x : V => ⟪n,x⟫) e
  simp only [ni,nj,real_inner_smul_right] at nr
  have one : ⟪Y i,Y j⟫=1 := mul_right_cancel₀ (h0.trans_lt high).ne' (by simpa using nr.symm)
  rw [one,one_smul] at e
  exact ((A.edge ..).mp edge).1 (hy.1 e.symm)

theorem Faceted.azimuth_injective {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (h0 : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i : Label} (frame : TangentFrame (Y i))
    {j k : Label} (jedge : adjacent A.mask i j=true) (kedge : adjacent A.mask i k=true)
    (eq : (frame.project (Y j)).arg=(frame.project (Y k)).arg) : j=k := by
  have nzj := A.nonzero_projection hy h0 cap frame jedge
  have nzk := A.nonzero_projection hy h0 cap frame kedge
  let t := ‖frame.project (Y k)‖/‖frame.project (Y j)‖
  have tp : 0<t := div_pos (norm_pos_iff.mpr nzk) (norm_pos_iff.mpr nzj)
  have proj : frame.project (Y k) = t • frame.project (Y j)+ (0:ℝ) • frame.project (Y j) := by
    rw [zero_smul,add_zero,Complex.real_smul]
    simpa only [t,Complex.ofReal_div] using ((Complex.arg_eq_arg_iff nzj nzk).mp eq).symm
  obtain ⟨w,sp⟩ := frame.combination (hy.2 i) proj
  rw [zero_smul,add_zero] at sp
  by_contra diff
  rcases lt_trichotomy w 0 with neg|zero|pos
  · have back : Y j = ((-w)/t) • Y i+t⁻¹ • Y k := by
      rw [sp,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ tp.ne',one_smul]
      rw [show -w/t= -(t⁻¹*w) by ring,neg_smul]
      abel
    exact A.not_edge_cone hy h0 cap kedge ((A.edge ..).mp jedge).1.symm diff (div_pos (neg_pos.mpr neg) tp) (inv_pos.mpr tp) back
  · rw [zero,zero_smul,zero_add] at sp
    have unit := congrArg norm sp
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos tp,hy.2,mul_one] at unit
    rw [←unit,one_smul] at sp
    exact diff (hy.1 sp.symm)
  · exact A.not_edge_cone hy h0 cap jedge ((A.edge ..).mp kedge).1.symm (Ne.symm diff) pos tp sp

end
end T21.CaseGeometry
