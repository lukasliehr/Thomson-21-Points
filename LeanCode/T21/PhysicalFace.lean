import T21.Mask
import T21.Mask
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
namespace T21.PhysicalFace
open Matrix
open scoped RealInnerProductSpace
noncomputable section

def gram4 (u v w s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,w,v,s; w,1,u,s; v,u,1,s; s,s,s,1]
private def D (u v w : ℝ) := 1-u^2-v^2-w^2+2*u*v*w
private def P (u v w : ℝ) := (1-u)*(1-v)*(1-w)

private theorem det4 (u v w s : ℝ) :
    (gram4 u v w s).det = (1-s^2)*D u v w-2*s^2*P u v w := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-1:ℝ)^0*1*(1*1*1-1*s*s-u*u*1+u*s*s+s*u*s-s*1*s)+
    (-1:ℝ)^1*w*(w*1*1-w*s*s-u*v*1+u*s*s+s*v*s-s*1*s)+
    (-1:ℝ)^2*v*(w*u*1-w*s*s-1*v*1+1*s*s+s*v*s-s*u*s)+
    (-1:ℝ)^3*s*(w*u*s-w*1*s-1*v*s+1*1*s+u*v*s-u*u*s) = _
  unfold D P
  ring

private theorem gram_singular (a : Fin 4 → V) :
    (Matrix.of (fun i j : Fin 4 => inner ℝ (a i) (a j))).det=0 := by
  let A : Matrix (Fin 4) (Fin 3) ℝ := fun i j => a i j
  have e : Matrix.of (fun i j : Fin 4 => inner ℝ (a i) (a j)) = A * A.transpose := by
    funext i j
    change inner ℝ (a i) (a j) = (A * A.transpose) i j
    rw [Matrix.mul_apply,← Harmonic.dot3_inner,Fin.sum_univ_three]
    rfl
  rw [e]
  by_contra ne
  have rank := Matrix.rank_of_det_ne_zero ne
  have low := (Matrix.rank_mul_le_left A A.transpose).trans A.rank_le_width
  simp only [Fintype.card_fin] at rank
  omega

theorem plane_identity (n x y z : V) {s : ℝ}
    (hn : ‖n‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (nx : ⟪n,x⟫=s) (ny : ⟪n,y⟫=s) (nz : ⟪n,z⟫=s) :
    let u := ⟪y,z⟫; let v := ⟪x,z⟫; let w := ⟪x,y⟫
    (1-s^2)*(1-u^2-v^2-w^2+2*u*v*w)=2*s^2*(1-u)*(1-v)*(1-w) := by
  let a : Fin 4 → V := ![x,y,z,n]
  have h := gram_singular a
  have e : Matrix.of (fun i j : Fin 4 => inner ℝ (a i) (a j)) = gram4 ⟪y,z⟫ ⟪x,z⟫ ⟪x,y⟫ s := by
    funext i j
    fin_cases i <;> fin_cases j
    · change ⟪x,x⟫ = 1
      rw [real_inner_self_eq_norm_sq,hx]; norm_num
    · rfl
    · rfl
    · exact (real_inner_comm n x).trans nx
    · exact real_inner_comm x y
    · change ⟪y,y⟫ = 1
      rw [real_inner_self_eq_norm_sq,hy]; norm_num
    · rfl
    · exact (real_inner_comm n y).trans ny
    · exact real_inner_comm x z
    · exact real_inner_comm y z
    · change ⟪z,z⟫ = 1
      rw [real_inner_self_eq_norm_sq,hz]; norm_num
    · exact (real_inner_comm n z).trans nz
    · exact nx
    · exact ny
    · exact nz
    · change ⟪n,n⟫ = 1
      rw [real_inner_self_eq_norm_sq,hn]; norm_num
  rw [e,det4] at h
  dsimp only [D,P] at h
  dsimp
  linarith only [h]

theorem support_from_plane (n x y z : V) {s h : ℝ}
    (hn : ‖n‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (xy : x ≠ y)
    (nx : ⟪n,x⟫=s) (ny : ⟪n,y⟫=s) (nz : ⟪n,z⟫=s) (hh : 0 ≤ h) (hs : h ≤ s) (h1 : h < 1) :
    0 ≤ CaseGeometry.supportPoly ⟪y,z⟫ ⟪x,z⟫ ⟪x,y⟫ h := by
  have cap (a b : V) (a0 : ‖a‖=1) (b0 : ‖b‖=1) : ⟪a,b⟫ ≤ 1 := by
    simpa only [a0,b0,one_mul] using real_inner_le_norm a b
  have su : s ≤ 1 := nx ▸ cap n x hn hx
  have top : s<1 := by
    apply lt_of_le_of_ne su
    intro e
    have eq (a : V) (ha : ‖a‖=1) (na : ⟪n,a⟫=s) : n=a := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have q := norm_sub_sq_real n a
      rw [hn,ha,na,e] at q
      nlinarith only [q]
    exact xy ((eq x hx nx).symm.trans (eq y hy ny))
  let u := ⟪y,z⟫; let v := ⟪x,z⟫; let w := ⟪x,y⟫
  have pp : 0 ≤ P u v w := mul_nonneg (mul_nonneg (sub_nonneg.mpr (cap y z hy hz))
    (sub_nonneg.mpr (cap x z hx hz))) (sub_nonneg.mpr (cap x y hx hy))
  have e := plane_identity n x y z hn hx hy hz nx ny nz
  change (1-s^2)*D u v w = 2*s^2*(1-u)*(1-v)*(1-w) at e
  have e' : (1-s^2)*D u v w = 2*s^2*P u v w := by rw [e]; unfold P; ring
  have den : 0<1-s^2 := by nlinarith only [mul_pos (sub_pos.mpr top) (by linarith only [hs,hh] : 0<1+s)]
  have denh : 0<1-h^2 := by nlinarith only [mul_pos (sub_pos.mpr h1) (by linarith only [hh] : 0<1+h)]
  have dpos : 0 ≤ D u v w := by
    apply nonneg_of_mul_nonneg_right (a:=1-s^2) _ den
    rw [e']
    positivity
  have cmp := pow_le_pow_left₀ hh hs 2
  have lag := mul_nonneg (sub_nonneg.mpr cmp) (add_nonneg dpos (show 0 ≤ 2*P u v w by positivity))
  have cert : 0 ≤ (1-h^2)*D u v w-2*h^2*P u v w := by nlinarith only [e',lag]
  have z := div_nonneg cert denh.le
  calc
    0 ≤ ((1-h^2)*D u v w-2*h^2*P u v w)/(1-h^2) := z
    _ = _ := by
      change _ = D u v w-2*h^2/(1-h^2)*(1-u)*(1-v)*(1-w)
      unfold P
      field_simp [denh.ne']
      <;> ring

end
end T21.PhysicalFace
