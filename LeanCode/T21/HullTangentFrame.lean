import T21.HullTangentSectors
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
namespace T21.CaseGeometry
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

structure TangentFrame (r : V) where
  project : V →ₗ[ℝ] ℂ
  dot : ∀ a c, (project a*conj (project c)).re=⟪a,c⟫-⟪r,a⟫*⟪r,c⟫

theorem tangent_frame (r : V) (hr : ‖r‖=1) : Nonempty (TangentFrame r) := by
  have hv : Orthonormal ℝ (({0}:Set (Fin 3)).domRestrict fun _ => r) :=
    ⟨fun _ => hr,fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 := hb 0 (Set.mem_singleton 0)
  let z : V →ₗ[ℝ] ℂ := {
    toFun := fun x => ⟨⟪b 1,x⟫,⟪b 2,x⟫⟩
    map_add' := by intro x y; apply Complex.ext <;> simp [inner_add_right]
    map_smul' := by intro t x; apply Complex.ext <;> simp [real_inner_smul_right] }
  refine ⟨⟨z,fun x y => ?_⟩⟩
  have eq := b.sum_inner_mul_inner x y
  rw [Fin.sum_univ_three,b0,real_inner_comm r x,real_inner_comm (b 1) x,real_inner_comm (b 2) x] at eq
  change (⟨⟪b 1,x⟫,⟪b 2,x⟫⟩ * conj (⟨⟪b 1,y⟫,⟪b 2,y⟫⟩:ℂ)).re = _
  simp [Complex.mul_re]; linarith only [eq]

namespace TangentFrame
variable {r : V} (F : TangentFrame r)
theorem norm_sq (a : V) : ‖F.project a‖^2=‖a‖^2-⟪r,a⟫^2 := by
  have h := F.dot a a
  simpa only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,real_inner_self_eq_norm_sq,sq] using h

theorem kernel_line (hr : ‖r‖=1) {a : V} (zero : F.project a=0) : a=⟪r,a⟫ • r := by
  have h := F.norm_sq a
  rw [zero,norm_zero,zero_pow (by decide : 2≠0)] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have k := norm_sub_sq_real a (⟪r,a⟫ • r)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hr,one_pow,mul_one,real_inner_smul_right,real_inner_comm r a] at k
  nlinarith only [h,k]

theorem root (hr : ‖r‖=1) : F.project r=0 := by
  have h := F.norm_sq r
  rw [real_inner_self_eq_norm_sq,hr] at h
  exact norm_eq_zero.mp (by nlinarith only [h])

theorem combination (hr : ‖r‖=1) {a b c : V} {s t : ℝ}
    (eq : F.project c=s • F.project a+t • F.project b) :
    ∃ w : ℝ,c=w • r+s • a+t • b := by
  let v := c-s • a-t • b
  have zz : F.project v=0 := by simp only [v,map_sub,map_smul,eq]; abel
  have h := F.kernel_line hr zz
  refine ⟨⟪r,v⟫,?_⟩
  rw [←h]; dsimp [v]; abel

theorem angle_at {a b : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (na : F.project a≠0) (nb : F.project b≠0)
    {δ : ℝ} (d0 : 0≤δ) (dπ : δ≤Real.pi) (c : Real.cos δ=Real.cos ((F.project a).arg-(F.project b).arg)) :
    angle ⟪a,b⟫ ⟪r,a⟫ ⟪r,b⟫ = δ := by
  have sa := F.norm_sq a; have sb := F.norm_sq b
  rw [ha,one_pow] at sa; rw [hb,one_pow] at sb
  have ds : Real.sqrt ((1-⟪r,a⟫^2)*(1-⟪r,b⟫^2))=‖F.project a‖*‖F.project b‖ := by
    rw [←sa,←sb,←mul_pow,Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have x := F.dot a b
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] at x
  unfold angle
  rw [ds,←x]
  have eq := c
  rw [Real.cos_sub,Complex.cos_arg na,Complex.cos_arg nb,Complex.sin_arg,Complex.sin_arg] at eq
  have ratio : ((F.project a).re*(F.project b).re + (F.project a).im*(F.project b).im) /
      (‖F.project a‖*‖F.project b‖)=Real.cos δ := by
    rw [eq];field_simp [norm_ne_zero_iff.mpr na,norm_ne_zero_iff.mpr nb] <;> ring
  rw [ratio,Real.arccos_cos d0 dπ]

end TangentFrame
end
end T21.CaseGeometry
