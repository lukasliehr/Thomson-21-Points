import T21.HullBoundarySimplex
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section
def onPlane (Y : Config) (s : Finset Label) (n : V) (d : ℝ) := s.filter fun i => ⟪n,Y i⟫=d

theorem cutFace (Y : Config) (s : Finset Label) (n : V) (d : ℝ) (upper : ∀ i ∈ s,⟪n,Y i⟫≤d) :
    geomCell Y (onPlane Y s n d)=geomCell Y s ∩ {p | ⟪n,p⟫=d} := by
  classical
  ext p
  constructor
  · intro hp
    have sub : (onPlane Y s n d: Set Label) ⊆ s := fun i hi => (mem_filter.mp hi).1
    refine ⟨convexHull_mono (Set.image_mono sub) hp,?_⟩
    refine (convexHull_min ?_ (convex_hyperplane ((innerSL ℝ n).isLinear) d)) hp
    rintro _ ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
  · rintro ⟨hp,on⟩
    obtain ⟨ι,inst,z,w,hz,_,pos,total,repr⟩ := eq_pos_convex_span_of_mem_convexHull hp
    letI : Fintype ι := inst
    choose idx hs he using fun i : ι => hz (Set.mem_range_self i)
    have loc (i : ι) : ⟪n,z i⟫≤d := he i ▸ upper (idx i) (hs i)
    have sum' : ∑ i,w i*⟪n,z i⟫=d := by
      simpa only [inner_sum,real_inner_smul_right] using (congrArg (fun v : V => ⟪n,v⟫) repr).trans on
    have zero : ∑ i,w i*(d-⟪n,z i⟫)=0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,total,one_mul,sum',sub_self]
    have wins (i : ι) : ⟪n,z i⟫=d := by
      have each := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pos j).le (sub_nonneg.mpr (loc j)))).mp zero i (mem_univ i)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp each).resolve_left (pos i).ne')).symm
    rw [←repr]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) total
    intro i _
    exact subset_convexHull ℝ _ ⟨idx i,mem_filter.mpr ⟨hs i,(he i).symm ▸ wins i⟩,he i⟩

theorem supported_intersection (Y : Config) (n q : V) (d e : ℝ)
    (hn : ∀ i,⟪n,Y i⟫≤d) (hq : ∀ i,⟪q,Y i⟫≤e) :
    let S := onPlane Y univ n d; let T := onPlane Y univ q e
    geomCell Y S ∩ geomCell Y T = geomCell Y (S∩T) := by
  classical
  let S := onPlane Y univ n d
  let T := onPlane Y univ q e
  have slice : onPlane Y S q e=S∩T := by ext i; simp [onPlane,S,T,and_assoc]
  change geomCell Y S ∩ geomCell Y T=geomCell Y (S∩T)
  rw [←slice,cutFace Y S q e (fun i _ => hq i)]
  have eq := cutFace Y univ q e (fun i _ => hq i)
  have sub : geomCell Y S ⊆ geomCell Y univ := convexHull_mono (Set.image_mono (by simp))
  change geomCell Y S ∩ geomCell Y (onPlane Y univ q e)=_
  rw [eq]
  ext p
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩



end
end T21.CaseGeometry
