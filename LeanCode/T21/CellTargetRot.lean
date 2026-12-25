import T21.BallPhys
import T21.CellStep
import T21.CellTargetK
namespace T21.Ref.Cell.Target
open Finset CAP Glue Matrix
open scoped RealInnerProductSpace Matrix
noncomputable section
variable {z : Cert} {X C : Nat}
def matR (z : Cert) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ((z.a i j : ℝ) - z.den) / z.den
theorem orth (h : imageK z X C = true) : matR z ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hd : 0 < z.den := of_decide_eq_true (bt h).1
  apply (Matrix.mem_orthogonalGroup_iff _ _).2
  ext j k
  have H := (bt (al_sound (al_sound (bt (bt h).2).1 j.isLt) k.isLt)).2
  have H := (beq_iff_eq.mp H)
  change dp (z.a j) (z.a k) + 3*z.den^2 = z.den*(rows z j+rows z k)+(if (j:ℕ)=k then z.den^2 else 0) at H
  have D : (z.den : ℝ) ≠ 0 := by positivity
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply,matR, Matrix.one_apply]
  unfold dp rows at H
  by_cases e : j=k
  · subst k; simp only [if_pos rfl] at H ⊢
    have t := congrArg (fun n : Nat => (n : ℝ)) H
    push_cast at t
    field_simp; norm_num <;> linear_combination t
  · have e' : (j:ℕ)≠k := fun v => e (Fin.ext v)
    simp only [if_neg e'] at H
    rw [if_neg e]
    have t := congrArg (fun n : Nat => (n : ℝ)) H
    push_cast at t
    field_simp; norm_num <;> linear_combination t
private theorem orth_inner {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x y : V) :
    ⟪(toLpLin 2 2 U) x, (toLpLin 2 2 U) y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU, one_mulVec]

def iso {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) : V ≃ₗᵢ[ℝ] V :=
  let f := (toLpLin 2 2 U).isometryOfInner (orth_inner hU)
  LinearIsometryEquiv.ofSurjective f
    (fun y => ⟨(toLpLin 2 2 Uᵀ) y, show (toLpLin 2 2 U) _ = y from by
       simp only [toLpLin_apply, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, WithLp.toLp_ofLp]⟩)


def permE (h : imageK z X C = true) : Equiv.Perm Label :=
  let K := fun (i : Label) => al_sound (bt (bt (bt h).2).2).1 i.isLt
  { toFun := fun i => ⟨z.pi i, of_decide_eq_true (bt (K i)).1⟩
    invFun := fun i => ⟨z.ii i, of_decide_eq_true (bt (bt (K i)).2).1⟩
    left_inv := fun i => Fin.ext (of_decide_eq_true (bt (bt (bt (K i)).2).2).2)
    right_inv := fun i => Fin.ext (of_decide_eq_true (bt (bt (bt (K i)).2).2).1) }

theorem iso_coord (h : imageK z X C = true) (v : V) (k : Fin 3) :
    iso (orth h) v k = ∑ j : Fin 3, matR z k j * v j := rfl
end
end T21.Ref.Cell.Target
