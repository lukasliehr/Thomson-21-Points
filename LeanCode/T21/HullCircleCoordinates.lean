import T21.HullFacetIntersections
import T21.HullFanCover
namespace T21.CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def chordWeight (a b : V) := 1-⟪a,b⟫
def chordDirection (a b : V) := (chordWeight a b)⁻¹ • (b-a)
theorem chordWeight_pos {Y : Config} (h : admissible Y) {a i : Label} (ne : a≠i) :
    0<chordWeight (Y a) (Y i) := sub_pos.mpr (exposed_by_label h ne)

theorem direction_sq {a b : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (pos : 0<chordWeight a b) :
    ‖chordDirection a b‖^2 = 2/chordWeight a b := by
  have q : ‖b-a‖^2=2*chordWeight a b := by
    rw [norm_sub_sq_real,ha,hb]; unfold chordWeight; rw [real_inner_comm a b]; ring
  rw [chordDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),mul_pow,q]
  field_simp
  <;> ring

theorem reconstruct (a b : V) (h : 0<chordWeight a b) : b=a+chordWeight a b • chordDirection a b := by
  rw [chordDirection,smul_smul,mul_inv_cancel₀ h.ne',one_smul]; abel

theorem direction_injective {Y : Config} (hy : admissible Y) {a i j : Label} (ai : a≠i) (aj : a≠j)
    (eq : chordDirection (Y a) (Y i)=chordDirection (Y a) (Y j)) : i=j := by
  have pi := chordWeight_pos hy ai; have pj := chordWeight_pos hy aj
  have p := direction_sq (hy.2 a) (hy.2 i) pi
  rw [eq,direction_sq (hy.2 a) (hy.2 j) pj] at p
  have w : chordWeight (Y a) (Y i)=chordWeight (Y a) (Y j) := by
    field_simp [pi.ne',pj.ne'] at p; linarith only [p]
  apply hy.1
  calc
    Y i = _ := reconstruct _ _ pi
    _ = _ := by rw [w,eq]
    _ = Y j := (reconstruct _ _ pj).symm

theorem direction_eqs {a x n : V} {d : ℝ} (ha : ‖a‖=1) (h : 0<chordWeight a x)
    (na : ⟪n,a⟫=d) (nx : ⟪n,x⟫=d) : ⟪n,chordDirection a x⟫=0 ∧ ⟪a,chordDirection a x⟫= -1 := by
  simp only [chordDirection,real_inner_smul_right,inner_sub_right,na,nx,sub_self,mul_zero,real_inner_self_eq_norm_sq,ha,one_pow,true_and]
  have q : ⟪a,x⟫-1= -chordWeight a x := by unfold chordWeight; ring
  rw [q,mul_neg,inv_mul_cancel₀ h.ne']

private theorem gram (a b c : V) :
    (PhysicalFace.oriented a b c)^2 = ⟪a,a⟫*⟪b,b⟫*⟪c,c⟫-⟪a,a⟫*⟪b,c⟫^2-⟪b,b⟫*⟪a,c⟫^2-
    ⟪c,c⟫*⟪a,b⟫^2+2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ := by
  simp only [PhysicalFace.oriented,←Harmonic.dot3_inner,Harmonic.dot3]
  ring

private theorem orth_zero {v a b c : V} (ori : PhysicalFace.oriented a b c≠0)
    (ha : ⟪v,a⟫=0) (hb : ⟪v,b⟫=0) (hc : ⟪v,c⟫=0) : v=0 := by
  have e := PhysicalFace.four_vectors v a b c v
  simp only [ha,hb,hc,zero_mul,add_zero] at e
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ori)

theorem chord_line {n a B D H : V} {s : ℝ} (hn : ‖n‖=1) (ha : ‖a‖=1) (hs : ⟪n,a⟫=s)
    (low : 0<s) (top : s<1) (nonzero : D≠0) (nd : ⟪n,D⟫=0) (ad : ⟪a,D⟫=0)
    (nh : ⟪n,H-B⟫=0) (ah : ⟪a,H-B⟫=0) :
    H = B + (⟪H-B,D⟫/‖D‖^2) • D := by
  have ds := sq_pos_of_pos (norm_pos_iff.mpr nonzero)
  have lam : 0<1-s^2 := by nlinarith only [mul_pos (sub_pos.mpr top) (by linarith only [low] : 0<1+s)]
  have g := gram n a D
  simp only [nd,ad,hs,real_inner_self_eq_norm_sq,hn,ha,one_pow,mul_one,one_mul,zero_pow (by decide : 2≠0),mul_zero,sub_zero,add_zero] at g
  have ori : PhysicalFace.oriented n a D≠0 := by
    intro e; rw [e,zero_pow (by decide : 2≠0)] at g
    nlinarith only [g,mul_pos lam ds]
  let t := ⟪H-B,D⟫/‖D‖^2
  have z : H-B-t • D = 0 := by
    apply orth_zero (a:=n) (b:=a) (c:=D) ori
    · rw [real_inner_comm,inner_sub_right,nh,real_inner_smul_right,nd]; ring
    · rw [real_inner_comm,inner_sub_right,ah,real_inner_smul_right,ad]; ring
    · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ds.ne').symm
  change H=B+t • D
  have := sub_eq_zero.mp z
  rw [←this]; abel

end
end T21.CaseGeometry
