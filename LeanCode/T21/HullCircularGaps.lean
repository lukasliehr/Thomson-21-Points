import T21.HullNeighborAzimuth
namespace T21.TangentCircle
open Real
noncomputable section

def ray (x : ℝ) : ℂ := ⟨cos x,sin x⟩
def gap (a b : ℝ) := if a<b then b-a else b-a+2*π
theorem ray_arg (z : ℂ) : ‖z‖ • ray z.arg=z := by
  by_cases nz : z=0
  · subst z; simp
  apply Complex.ext
  · simp only [Complex.smul_re,ray,smul_eq_mul]
    rw [Complex.cos_arg nz]; field_simp
  · simp only [Complex.smul_im,ray,smul_eq_mul]
    rw [Complex.sin_arg]; field_simp

theorem shifted (a b : ℝ) : ray (a+gap a b)=ray b := by
  unfold gap
  split
  · rw [show a+(b-a)=b by ring]
  · rw [show a+(b-a+2*π)=b+2*π by ring]
    apply Complex.ext <;> simp [ray]

theorem gap_cos (a b : ℝ) : cos (gap a b)=cos (a-b) := by
  have rev : cos (b-a)=cos (a-b) := by rw [←Real.cos_neg (b-a),neg_sub]
  unfold gap; split
  · exact rev
  · rw [Real.cos_add_two_pi]; exact rev

theorem gap_positive {a b : ℝ} (ai : a∈Set.Ioc (-π) π) (bi : b∈Set.Ioc (-π) π) (ab : a≠b) :
    0<gap a b ∧ gap a b<2*π := by
  rcases lt_or_gt_of_ne ab with lt|gt
  · rw [gap,if_pos lt]; constructor <;> linarith [ai.1,ai.2,bi.1,bi.2]
  · rw [gap,if_neg gt.not_gt]; constructor <;> linarith [ai.1,ai.2,bi.1,bi.2]

theorem gap_reverse {a b : ℝ} (ab : a≠b) : gap a b+gap b a=2*π := by
  rcases lt_or_gt_of_ne ab with lt|gt
  · simp only [gap,if_pos lt,if_neg lt.not_gt]; ring
  · simp only [gap,if_pos gt,if_neg gt.not_gt]; ring

theorem between_gap {a b c : ℝ} (ai : a∈Set.Ioc (-π) π) (bi : b∈Set.Ioc (-π) π) (ci : c∈Set.Ioc (-π) π)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (order : gap a b < gap a c) :
    gap b c=gap a c-gap a b := by
  rcases lt_or_gt_of_ne ab with ab|ab <;> rcases lt_or_gt_of_ne ac with ac|ac <;> rcases lt_or_gt_of_ne bc with bc|bc <;>
    unfold gap at * <;> split_ifs at * <;> linarith [ai.1,ai.2,bi.1,bi.2,ci.1,ci.2,Real.pi_pos]

theorem angles_between {a b x : ℝ} (ax : a<x) (xb : x<b) (short : b-a<π) :
    ∃ s t : ℝ, 0<s ∧ 0<t ∧ ray x=s • ray a+t • ray b := by
  have ab := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (ax.trans xb)) short
  have xa := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ax) (by linarith only [short,xb])
  have bx := sin_pos_of_pos_of_lt_pi (sub_pos.mpr xb) (by linarith only [short,ax])
  refine ⟨sin (b-x)/sin (b-a),sin (x-a)/sin (b-a),div_pos bx ab,div_pos xa ab,?_⟩
  apply Complex.ext
  · simp only [Complex.add_re,Complex.smul_re,ray,smul_eq_mul]
    field_simp [ab.ne']; simp only [sin_sub];ring
  · simp only [Complex.add_im,Complex.smul_im,ray,smul_eq_mul]
    field_simp [ab.ne']; simp only [sin_sub];ring

theorem inside_positive_cone {a b z : ℂ} (an : a≠0) (bn : b≠0) (zn : z≠0)
    (positive : 0<gap a.arg z.arg) (inner : gap a.arg z.arg < gap a.arg b.arg) (short : gap a.arg b.arg < π) :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ z=u • a+v • b := by
  obtain ⟨p,q,hp,hq,comb⟩ := angles_between
    (show a.arg < a.arg+gap a.arg z.arg by linarith)
    (show a.arg+gap a.arg z.arg<a.arg+gap a.arg b.arg by linarith)
    (by linarith only [short] : (a.arg+gap a.arg b.arg)-a.arg<π)
  rw [shifted,shifted] at comb
  have ap := norm_pos_iff.mpr an; have bp := norm_pos_iff.mpr bn; have zp := norm_pos_iff.mpr zn
  refine ⟨‖z‖*p/‖a‖,‖z‖*q/‖b‖,div_pos (mul_pos zp hp) ap,div_pos (mul_pos zp hq) bp,?_⟩
  calc
    z = ‖z‖ • ray z.arg := (ray_arg z).symm
    _ = (‖z‖*p) • ray a.arg + (‖z‖*q) • ray b.arg := by rw [comb,smul_add,smul_smul,smul_smul]
    _ = _ := by
      calc
        _ = (‖z‖*p/‖a‖) • (‖a‖ • ray a.arg)+(‖z‖*q/‖b‖) • (‖b‖ • ray b.arg) := by
          rw [smul_smul,smul_smul,div_mul_cancel₀ _ ap.ne',div_mul_cancel₀ _ bp.ne']
        _ = _ := by rw [ray_arg,ray_arg]

end
end T21.TangentCircle
