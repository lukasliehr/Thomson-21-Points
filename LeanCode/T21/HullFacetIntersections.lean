import T21.HullSupportingCells
import T21.PhysicalOrientation
import T21.GlobalHull
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem face_orientation_ne {Y : Config} (hy : admissible Y) {i j k : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {n : V} {s : ℝ} (hn : ‖n‖=1) (s0 : 0<s) (a : ⟪n,Y i⟫=s) (b : ⟪n,Y j⟫=s) (c : ⟪n,Y k⟫=s) :
    PhysicalFace.oriented (Y i) (Y j) (Y k) ≠ 0 := by
  have det := PhysicalFace.oriented_sq (Y i) (Y j) (Y k) (hy.2 _) (hy.2 _) (hy.2 _)
  have bound := PhysicalFace.plane_identity n (Y i) (Y j) (Y k) hn (hy.2 _) (hy.2 _) (hy.2 _) a b c
  dsimp only at bound
  have x := sub_pos.mpr (exposed_by_label hy ij)
  have y := sub_pos.mpr (exposed_by_label hy ik)
  have z := sub_pos.mpr (exposed_by_label hy jk)
  have p : 0 < 2*s^2*(1-⟪Y j,Y k⟫)*(1-⟪Y i,Y k⟫)*(1-⟪Y i,Y j⟫) := by positivity
  intro e
  rw [e,zero_pow (by decide : 2≠0)] at det
  have d : 1-⟪Y j,Y k⟫^2-⟪Y i,Y k⟫^2-⟪Y i,Y j⟫^2+2*⟪Y j,Y k⟫*⟪Y i,Y k⟫*⟪Y i,Y j⟫=0 := by linarith only [det]
  rw [d,mul_zero] at bound
  exact p.ne' bound.symm

theorem normal_unique {a b c n m : V} {t s : ℝ} (hn : ‖n‖=1) (hm : ‖m‖=1)
    (t0 : 0<t) (s0 : 0<s) (ori : PhysicalFace.oriented a b c ≠ 0)
    (na : ⟪n,a⟫=t) (nb : ⟪n,b⟫=t) (nc : ⟪n,c⟫=t)
    (ma : ⟪m,a⟫=s) (mb : ⟪m,b⟫=s) (mc : ⟪m,c⟫=s) : n=m ∧ t=s := by
  let w := s • n - t • m
  have vz (x : V) (y : ⟪n,x⟫=t) (z : ⟪m,x⟫=s) : ⟪w,x⟫=0 := by simp [w,inner_sub_left,real_inner_smul_left,y,z,mul_comm]
  have e := PhysicalFace.four_vectors w a b c w
  rw [vz a na ma,vz b nb mb,vz c nc mc,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at e
  have w0 : w=0 := inner_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ori)
  have hsm : s • n=t • m := sub_eq_zero.mp w0
  have st : s=t := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos s0,abs_of_pos t0,hn,hm,mul_one] using congrArg norm hsm
  rw [←st] at hsm
  exact ⟨(smul_right_injective _ s0.ne') hsm,st.symm⟩

theorem facet_overlap_card {Y : Config} (hy : admissible Y) {n m : V} {s t : ℝ}
    (hn : ‖n‖=1) (hm : ‖m‖=1) (hs : 0<s) (ht : 0<t) (distinct : n≠m ∨ s≠t) :
    ((onPlane Y univ n s) ∩ (onPlane Y univ m t)).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,a,b,c,ij,ik,jk⟩ := two_lt_card_iff.mp h
  have eqs (i : Label) (h : i ∈ (onPlane Y univ n s) ∩ (onPlane Y univ m t)) : ⟪n,Y i⟫=s ∧ ⟪m,Y i⟫=t := by
    simpa only [onPlane,mem_inter,mem_filter,mem_univ,true_and] using h
  obtain ⟨ia,ib⟩ := eqs i a
  obtain ⟨ja,jb⟩ := eqs j b
  obtain ⟨ka,kb⟩ := eqs k c
  have ori := face_orientation_ne hy ij ik jk hn hs ia ja ka
  have eq := normal_unique hn hm hs ht ori ia ja ka ib jb kb
  exact distinct.elim (fun v => v eq.1) (fun v => v eq.2)

end
end T21.CaseGeometry
