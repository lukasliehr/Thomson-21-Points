import T21.PhysicalFace
namespace T21.PhysicalFace
open scoped RealInnerProductSpace
noncomputable section

def oriented (a b c : V) := a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

theorem four_vectors (n a b c d : V) :
    ⟪n,d⟫ * oriented a b c = ⟪n,a⟫ * oriented d b c + ⟪n,b⟫ * oriented a d c + ⟪n,c⟫ * oriented a b d := by
  simp only [← Harmonic.dot3_inner,Harmonic.dot3,oriented]
  ring

theorem oriented_sq (a b c : V) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    (oriented a b c)^2 = 1-⟪a,b⟫^2-⟪a,c⟫^2-⟪b,c⟫^2+2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ := by
  have detg : (oriented a b c)^2 =
    ⟪a,a⟫*⟪b,b⟫*⟪c,c⟫-⟪a,a⟫*⟪b,c⟫^2-⟪b,b⟫*⟪a,c⟫^2-⟪c,c⟫*⟪a,b⟫^2+
    2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ := by
    simp only [← Harmonic.dot3_inner,Harmonic.dot3,oriented]
    ring
  simp only [real_inner_self_eq_norm_sq,ha,hb,hc,one_pow,mul_one,one_mul] at detg
  linarith only [detg]

def chordNumerator (a b c : V) := 1+⟪a,b⟫-⟪a,c⟫-⟪b,c⟫

theorem normal_comparison (a b c d n : V) {s : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1) (s0 : 0<s)
    (na : ⟪n,a⟫=s) (nb : ⟪n,b⟫=s) (nc : ⟪n,c⟫=s) (nd : ⟪n,d⟫≤s) (et : -1<⟪a,b⟫)
    (opp : oriented a b c*oriented a b d<0) :
    0 ≤ chordNumerator a b c/|oriented a b c| + chordNumerator a b d/|oriented a b d| := by
  let T := 1+⟪a,b⟫
  let v := (T/s) • n - a - b
  have sf : (T/s)*s=T := div_mul_cancel₀ _ s0.ne'
  have form (p : V) : ⟪v,p⟫ = (T/s)*⟪n,p⟫-⟪a,p⟫-⟪b,p⟫ := by
    simp only [v,inner_sub_left,real_inner_smul_left]
  have za : ⟪v,a⟫=0 := by rw [form,na,sf,real_inner_self_eq_norm_sq,ha,real_inner_comm a b]; dsimp [T]; ring
  have zb : ⟪v,b⟫=0 := by rw [form,nb,sf,real_inner_self_eq_norm_sq,hb]; dsimp [T]; ring
  have zc : ⟪v,c⟫=chordNumerator a b c := by rw [form,nc,sf]; rfl
  have zd : ⟪v,d⟫ ≤ chordNumerator a b d := by
    have h := mul_le_mul_of_nonneg_left nd (div_nonneg (show 0≤T by dsimp [T]; linarith only [et]) s0.le)
    rw [sf] at h
    rw [form]
    unfold chordNumerator T at *
    linarith only [h]
  have eq := four_vectors v a b c d
  rw [za,zb,zc,zero_mul,zero_add,zero_mul,zero_add] at eq
  rcases (mul_neg_iff.mp opp) with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rw [abs_of_pos hc,abs_of_neg hd]
    have t := mul_le_mul_of_nonneg_right zd hc.le
    rw [eq] at t
    rw [div_add_div _ _ hc.ne' (neg_ne_zero.mpr hd.ne)]
    exact div_nonneg (by linarith only [t]) (mul_nonneg hc.le (neg_nonneg.mpr hd.le))
  · rw [abs_of_neg hc,abs_of_pos hd]
    have t := mul_le_mul_of_nonpos_right zd hc.le
    rw [eq] at t
    rw [div_add_div _ _ (neg_ne_zero.mpr hc.ne) hd.ne']
    exact div_nonneg (by linarith only [t]) (mul_nonneg (neg_nonneg.mpr hc.le) hd.le)
end
end T21.PhysicalFace
