import T21.PhysicalOrientation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace T21.PhysicalFace
open scoped RealInnerProductSpace
noncomputable section

def normalized (u : ℝ) := u/Real.sqrt (1+u^2)
private theorem normalized_mono : Monotone normalized := by
  apply monotone_of_deriv_nonneg
  · intro u
    unfold normalized
    fun_prop (disch := positivity)
  · intro u
    have hp : 0 < 1+u^2 := by positivity
    have hs := Real.sqrt_pos.mpr hp
    have hq := ((hasDerivAt_id' u).pow 2).const_add 1
    have dh := (hasDerivAt_id' u).fun_div (hq.sqrt hp.ne') hs.ne'
    have d : HasDerivAt normalized (1/(Real.sqrt (1+u^2))^3) u := by
      apply dh.congr_deriv
      dsimp
      field_simp [hs.ne']
      nlinarith only [Real.sq_sqrt hp.le]
    rw [d.deriv]
    positivity

theorem normalized_sum {a b : ℝ} (h : 0≤a+b) : 0≤normalized a+normalized b := by
  have g := normalized_mono (show -a ≤ b by linarith)
  have n : normalized (-a) = -normalized a := by simp [normalized,neg_div]
  rw [n] at g
  linarith only [g]

private theorem scaled {N d q g : ℝ} (hd : 0<d) (hq : 0<q) (hg : 0<g)
    (eq : (q*g)^2 = d^2+N^2) : N/q = g*normalized (N/d) := by
  have hh : 0 < 1+(N/d)^2 := by positivity
  let z := Real.sqrt (1+(N/d)^2)
  have zz : z^2 = 1+(N/d)^2 := Real.sq_sqrt hh.le
  have hz : 0<z := Real.sqrt_pos.mpr hh
  have same : q*g=d*z := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (mul_nonneg hd.le hz.le)
      rw [eq,mul_pow,zz]
      field_simp; ring_nf <;> norm_num
    · apply le_of_sq_le_sq _ (mul_nonneg hq.le hg.le)
      rw [eq,mul_pow,zz]
      field_simp; ring_nf <;> norm_num
  change N/q = g*((N/d)/z)
  field_simp [hq.ne',hd.ne',hz.ne']
  <;> nlinarith only [congrArg (fun t => N*t) same]

theorem chi_normalized (a b c : V) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (ac : ⟪a,c⟫ < 1) (bc : ⟪b,c⟫ < 1) (ab : -1 < ⟪a,b⟫) (nz : oriented a b c ≠ 0) :
    TwoFace.chi ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ =
      Real.sqrt ((1+⟪a,b⟫)/2)*normalized (chordNumerator a b c/|oriented a b c|) := by
  let x := ⟪a,c⟫; let y := ⟪b,c⟫; let t := ⟪a,b⟫
  have px : 0<1-x := sub_pos.mpr ac
  have py : 0<1-y := sub_pos.mpr bc
  have pt : 0<(1+t)/2 := by dsimp [t]; linarith only [ab]
  apply scaled (abs_pos.mpr nz) (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr px)) (Real.sqrt_pos.mpr py)) (Real.sqrt_pos.mpr pt)
  change ((2*Real.sqrt (1-x)*Real.sqrt (1-y))*Real.sqrt ((1+t)/2))^2 = |oriented a b c|^2+(1+t-x-y)^2
  simp only [mul_pow,Real.sq_sqrt px.le,Real.sq_sqrt py.le,Real.sq_sqrt pt.le,sq_abs]
  have e := oriented_sq a b c ha hb hc
  change (oriented a b c)^2 = 1-t^2-x^2-y^2+2*t*x*y at e
  rw [e]; ring

theorem paired_chi (a b c d n : V) {s : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (s0 : 0<s) (na : ⟪n,a⟫=s) (nb : ⟪n,b⟫=s) (nc : ⟪n,c⟫=s) (nd : ⟪n,d⟫≤s)
    (ab : -1 < ⟪a,b⟫) (ac : ⟪a,c⟫<1) (bc : ⟪b,c⟫<1) (ad : ⟪a,d⟫<1) (bd : ⟪b,d⟫<1)
    (opp : oriented a b c*oriented a b d<0) :
    0 ≤ TwoFace.chi ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ + TwoFace.chi ⟪a,b⟫ ⟪a,d⟫ ⟪b,d⟫ := by
  have nn := mul_ne_zero_iff.mp opp.ne
  rw [chi_normalized a b c ha hb hc ac bc ab nn.1,chi_normalized a b d ha hb hd ad bd ab nn.2,←mul_add]
  exact mul_nonneg (Real.sqrt_nonneg _) (normalized_sum (normal_comparison a b c d n ha hb s0 na nb nc nd ab opp))

end
end T21.PhysicalFace
