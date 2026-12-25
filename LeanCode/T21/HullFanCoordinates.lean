import T21.HullCircleCoordinates
namespace T21.CaseGeometry
open Finset PlanarFan
open scoped RealInnerProductSpace
noncomputable section

def planeLinear (B D : V) : Plane →ₗ[ℝ] V where
  toFun p := p.1 • B+p.2 • D
  map_add' p q := by change (p.1+q.1) • B+(p.2+q.2) • D=_; rw [add_smul,add_smul]; abel
  map_smul' r p := by change (r*p.1) • B+(r*p.2) • D = r • (p.1 • B+p.2 • D); simp only [smul_add,smul_smul]
def chartMap (a B D : V) : Plane →ᵃ[ℝ] V := AffineMap.const ℝ Plane a + (planeLinear B D).toAffineMap
theorem chart_eq (a B D : V) (p : Plane) : chartMap a B D p = a+(p.1 • B+p.2 • D) := rfl

theorem chart_injective {a B D : V} (hB : ⟪a,B⟫= -1) (hD : ⟪a,D⟫=0) (ne : D≠0) :
    Function.Injective (chartMap a B D) := by
  intro p q eq
  simp only [chart_eq,add_right_inj] at eq
  have x := congrArg (fun z => ⟪a,z⟫) eq
  simp only [inner_add_right,real_inner_smul_right,hB,hD,mul_zero,add_zero,mul_neg,mul_one,neg_inj] at x
  have v := congrArg (fun z => ⟪D,z⟫) eq
  simp only [inner_add_right,real_inner_smul_right,x,add_right_inj] at v
  exact Prod.ext x (mul_right_cancel₀ (by rwa [inner_self_ne_zero]) v)

theorem quad_norm (B D : V) (t : ℝ) :
    quad (‖B‖^2/2) ⟪B,D⟫ (‖D‖^2/2) t = ‖B+t • D‖^2/2 := by
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
  unfold quad; ring

structure FanCoordinates (Y : Config) (S : Finset Label) where
  anchor : Label
  member : anchor∈S
  slope : Label → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  map : Plane →ᵃ[ℝ] V
  origin : map 0=Y anchor
  injective : Function.Injective map
  positive : ∀ i∈S.erase anchor, 0<quad a b c (slope i)
  curvature : 0≤c
  separate : Set.InjOn slope (S.erase anchor : Set Label)
  point : ∀ i∈S.erase anchor, map (rim a b c (slope i))=Y i

theorem SupportingPlane.coordinates {Y : Config} (F : SupportingPlane Y) (hy : admissible Y)
    (h3 : 3≤F.labels.card) (height : 0<F.d) : Nonempty (FanCoordinates Y F.labels) := by
  classical
  let S := F.labels
  let a := S.min' F.inhabited
  have ha : a∈S := min'_mem _ _
  have sz : 1<(S.erase a).card := by rw [card_erase_of_mem ha]; dsimp [S]; omega
  obtain ⟨b,c,hb,hc,bc⟩ := one_lt_card_iff.mp sz
  let v (i : Label) := chordDirection (Y a) (Y i)
  let B := v b
  let D := v c-B
  let t (i : Label) := ⟪v i-B,D⟫/‖D‖^2
  have pos (i) (h : i∈S.erase a) := chordWeight_pos hy (mem_erase.mp h).1.symm
  have on (i) (h : i∈S) := (F.mem_labels i).mp h
  have dirs (i) (h : i∈S.erase a) : ⟪F.n,v i⟫=0 ∧ ⟪Y a,v i⟫= -1 :=
    direction_eqs (hy.2 _) (pos i h) (on _ ha) (on i (mem_erase.mp h).2)
  have dne : D≠0 := by
    intro eq
    have eq' : v c=v b := sub_eq_zero.mp eq
    exact bc (direction_injective hy (mem_erase.mp hb).1.symm (mem_erase.mp hc).1.symm eq'.symm)
  have orth : ⟪F.n,D⟫=0 ∧ ⟪Y a,D⟫=0 := by
    simp [D,B,inner_sub_right,dirs b hb,dirs c hc]
  have top : F.d<1 := by
    have le : F.d≤1 := (on a ha) ▸ (by simpa [F.unit,hy.2] using real_inner_le_norm F.n (Y a))
    apply lt_of_le_of_ne le
    intro eq
    have same (i) (h : i∈S) : F.n=Y i := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have q := norm_sub_sq_real F.n (Y i)
      rw [F.unit,hy.2,on i h,eq] at q
      nlinarith only [q]
    exact (mem_erase.mp hb).1 (hy.1 ((same b (mem_erase.mp hb).2).symm.trans (same a ha)))
  have expr (i) (h : i∈S.erase a) : v i=B+t i • D :=
    chord_line F.unit (hy.2 _) (on a ha) height top dne orth.1 orth.2
      (by rw [inner_sub_right,(dirs i h).1,(dirs b hb).1]; ring)
      (by rw [inner_sub_right,(dirs i h).2,(dirs b hb).2]; ring)
  let qa := ‖B‖^2/2; let qb := ⟪B,D⟫; let qc := ‖D‖^2/2
  have qi (i) (h : i∈S.erase a) : quad qa qb qc (t i)=(chordWeight (Y a) (Y i))⁻¹ := by
    rw [show quad qa qb qc (t i)=‖B+t i • D‖^2/2 from quad_norm ..,←expr i h]
    have val := direction_sq (hy.2 a) (hy.2 i) (pos i h)
    change ‖v i‖^2 = _ at val
    rw [val]; ring
  refine ⟨⟨a,ha,t,qa,qb,qc,chartMap (Y a) B D,by simp [chart_eq],chart_injective (dirs b hb).2 orth.2 dne,
    fun i h => (qi i h).symm ▸ inv_pos.mpr (pos i h),by dsimp [qc]; positivity,?_,?_⟩⟩
  · intro i hi j hj eq
    apply direction_injective hy (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm
    exact (expr i hi).trans ((congrArg (fun t => B+t • D) eq).trans (expr j hj).symm)
  · intro i hi
    rw [chart_eq,rim,qi i hi]
    simp only [inv_inv]
    calc
      _ = Y a+chordWeight (Y a) (Y i) • v i := by
        rw [expr i hi,smul_add,smul_smul,mul_comm (t i) (chordWeight (Y a) (Y i))]
      _ = Y i := (reconstruct _ _ (pos i hi)).symm

end
end T21.CaseGeometry
