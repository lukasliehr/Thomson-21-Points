import T21.HullFacetIntersections
import T21.HullRadialProjection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
namespace T21.CaseGeometry
open Finset Submodule
open scoped RealInnerProductSpace
noncomputable section

theorem orthogonal_two (x y : V) : ∃ v : V, v≠0 ∧ ⟪v,x⟫=0 ∧ ⟪v,y⟫=0 := by
  classical
  let s : Finset V := {x,y}
  let K := span ℝ (s : Set V)
  have small : Module.finrank ℝ K ≤ 2 := by
    calc
      _ ≤ s.card := by simpa [K] using (finrank_span_le_card (R:=ℝ) (s : Set V))
      _ ≤ 2 := Finset.card_le_two
  have dim := K.finrank_add_finrank_orthogonal
  have vdim : Module.finrank ℝ V=3 := by simp
  rw [vdim] at dim
  have pos : 0<Module.finrank ℝ Kᗮ := by omega
  haveI : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos pos
  obtain ⟨v,hv⟩ := exists_ne (0 : Kᗮ)
  have hx : x∈K := subset_span (by simp [s])
  have hy : y∈K := subset_span (by simp [s])
  exact ⟨v,fun e => hv (Subtype.ext e),(K.mem_orthogonal' _).mp v.property x hx,
    (K.mem_orthogonal' _).mp v.property y hy⟩

structure SupportingPlane (Y : Config) where
  n : V
  d : ℝ
  unit : ‖n‖=1
  upper : ∀ i,⟪n,Y i⟫≤d
  attained : ∃ i,⟪n,Y i⟫=d

namespace SupportingPlane
def labels {Y} (F : SupportingPlane Y) := onPlane Y univ F.n F.d
@[simp] theorem mem_labels {Y} (F : SupportingPlane Y) (i : Label) : i∈F.labels ↔ ⟪F.n,Y i⟫=F.d := by
  simp [labels,onPlane]
theorem inhabited {Y} (F : SupportingPlane Y) : F.labels.Nonempty := by
  obtain ⟨i,hi⟩ := F.attained
  exact ⟨i,(F.mem_labels i).2 hi⟩

theorem pivot {Y : Config} (F : SupportingPlane Y) {a : Label} (ha : a∈F.labels)
    (v : V) (orth : ⟪F.n,v⟫=0) (constant : ∀ i∈F.labels,⟪v,Y i⟫=⟪v,Y a⟫)
    (rises : ∃ i, ⟪v,Y a⟫<⟪v,Y i⟫) : ∃ Q : SupportingPlane Y, F.labels ⊂ Q.labels := by
  classical
  let J := univ.filter (fun i => ⟪v,Y a⟫<⟪v,Y i⟫)
  let t (i : Label) := (F.d-⟪F.n,Y i⟫)/(⟪v,Y i⟫-⟪v,Y a⟫)
  have memJ (i : Label) : i∈J ↔ ⟪v,Y a⟫<⟪v,Y i⟫ := by simp [J]
  obtain ⟨j,rj⟩ := rises
  obtain ⟨k,hk,least⟩ := exists_min_image J t ⟨j,(memJ j).mpr rj⟩
  have slope := sub_pos.mpr ((memJ k).mp hk)
  have fresh : k∉F.labels := fun h => ((memJ k).mp hk).ne (constant k h).symm
  have gap : 0<F.d-⟪F.n,Y k⟫ := sub_pos.mpr (lt_of_le_of_ne (F.upper k) (fun he => fresh ((F.mem_labels k).mpr he)))
  have tpos : 0<t k := div_pos gap slope
  let z := F.n+t k • v
  have zne : z≠0 := by
    intro ez
    have h : ⟪F.n,z⟫=1 := by simp [z,inner_add_right,real_inner_smul_right,orth,real_inner_self_eq_norm_sq,F.unit]
    rw [ez,inner_zero_right] at h; norm_num at h
  let hgt := F.d+t k*⟪v,Y a⟫
  have eval (i : Label) : ⟪z,Y i⟫=⟪F.n,Y i⟫+t k*⟪v,Y i⟫ := by simp [z,inner_add_left,real_inner_smul_left]
  have keep (i : Label) (hi : i∈F.labels) : ⟪z,Y i⟫=hgt := by rw [eval,(F.mem_labels i).mp hi,constant i hi]
  have hit : ⟪z,Y k⟫=hgt := by
    have e : t k*(⟪v,Y k⟫-⟪v,Y a⟫)=F.d-⟪F.n,Y k⟫ := div_mul_cancel₀ _ slope.ne'
    rw [eval]; dsimp [hgt]; linarith only [e]
  have ceil (i : Label) : ⟪z,Y i⟫≤hgt := by
    rw [eval]; dsimp [hgt]
    by_cases inc : i∈J
    · have tbound := (le_div_iff₀ (sub_pos.mpr ((memJ i).mp inc))).mp (least i inc)
      linarith only [tbound]
    · have e := mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => inc ((memJ _).mpr h))) tpos.le
      linarith only [e,F.upper i]
  let Q : SupportingPlane Y := ⟨‖z‖⁻¹ • z,‖z‖⁻¹*hgt,norm_smul_inv_norm (𝕜:=ℝ) zne,
    fun i => by simpa only [real_inner_smul_left] using mul_le_mul_of_nonneg_left (ceil i) (inv_nonneg.mpr (norm_nonneg z)),
    ⟨k,by simp only [real_inner_smul_left,hit]⟩⟩
  have old : F.labels ⊆ Q.labels := by
    intro i hi
    apply (Q.mem_labels i).mpr
    change ⟪‖z‖⁻¹ • z,Y i⟫=‖z‖⁻¹*hgt
    rw [real_inner_smul_left,keep i hi]
  have new : k∈Q.labels := (Q.mem_labels k).mpr (by change ⟪‖z‖⁻¹ • z,Y k⟫=‖z‖⁻¹*hgt; rw [real_inner_smul_left,hit])
  exact ⟨Q,Finset.ssubset_iff_subset_ne.mpr ⟨old,fun eq => fresh (eq ▸ new)⟩⟩

end SupportingPlane
end
end T21.CaseGeometry
