import T21.HullShortestSector
import T21.HullCircularOrder
namespace T21.CaseGeometry
open Finset TangentCircle
noncomputable section

theorem Faceted.short_successor {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    {i j : Label} (F : TangentFrame (Y i)) (ej : adjacent A.mask i j=true) :
    ∃! k : Label,triangle A.mask i j k ∧ turn F j k < Real.pi := by
  classical
  let S := univ.filter (fun k => triangle A.mask i j k)
  have rows : ∀ k, k∈S ↔ triangle A.mask i j k := fun k => by simp [S]
  have count := A.two_incident hy hh cap facial i j ej
  change S.card=2 at count
  obtain ⟨k,l,kl,exactly⟩ := Finset.card_eq_two.mp count
  have tk := (rows k).mp (by simp [exactly])
  have tl := (rows l).mp (by simp [exactly])
  have other (v : Label) (hv : triangle A.mask i j v) : adjacent A.mask i v=true :=
    (A.mask_sym ..).trans hv.2.2.2.2.2
  have tri (v : Label) (hv : triangle A.mask i j v) : {i,j,v}∈A.tiles := facial (triangle_in_faces A.mask_sym hv)
  have inj {p q : Label} (ep : adjacent A.mask i p=true) (eq : adjacent A.mask i q=true) (pq : p≠q) :
      az F p≠az F q := fun az => pq (A.azimuth_injective hy hh cap F ep eq az)
  have impossible (p q : Label) (pface : triangle A.mask i j p) (qface : triangle A.mask i j q) (ne : p≠q)
      (big : Real.pi ≤ turn F j p) (ord : turn F j p < turn F j q) : False := by
    have jp := inj ej (other p pface) pface.2.1
    have jq := inj ej (other q qface) qface.2.1
    have pq := inj (other p pface) (other q qface) ne
    have rev := gap_reverse jp
    change turn F j p+turn F p j=2*Real.pi at rev
    have notπ := A.not_straight hy hh cap F (tri p pface) pface.1 pface.2.2.1.symm pface.2.1
    have short : turn F p j < Real.pi := by linarith only [rev,lt_of_le_of_ne big notπ.symm]
    have swap : ({i,p,j}:Finset Label)={i,j,p} := by ext x; simp [or_comm,or_left_comm]
    have low := A.minimal_short hy hh cap F (swap ▸ tri p pface) pface.2.2.1.symm pface.1 pface.2.1.symm
      short (other q qface) ne
    have diff := between_gap (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) jp jq pq ord
    change turn F p q=turn F j q-turn F j p at diff
    linarith only [rev,low,diff,(turn_pos F jq).2]
  have existsShort : ∃ v, triangle A.mask i j v ∧ turn F j v < Real.pi := by
    by_cases s : turn F j k < Real.pi
    · exact ⟨k,tk,s⟩
    by_cases t : turn F j l < Real.pi
    · exact ⟨l,tl,t⟩
    exfalso
    rcases lt_trichotomy (turn F j k) (turn F j l) with before|eq|after
    · exact impossible k l tk tl kl (le_of_not_gt s) before
    · have same := gap_injective (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) eq
      exact (inj (other k tk) (other l tl) kl) same
    · exact impossible l k tl tk kl.symm (le_of_not_gt t) after
  obtain ⟨v,face,short⟩ := existsShort
  refine ⟨v,⟨face,short⟩,?_⟩
  rintro u ⟨uf,us⟩
  have order (p q) (pf : triangle A.mask i j p) (qf : triangle A.mask i j q) (ss : turn F j p < Real.pi) :
      turn F j p ≤ turn F j q :=
    A.minimal_short hy hh cap F (tri p pf) pf.1 pf.2.2.1.symm pf.2.1 ss (other q qf) qf.2.1
  have same := le_antisymm (order u v uf face us) (order v u face uf short)
  exact A.azimuth_injective hy hh cap F (other u uf) (other v face)
    (gap_injective (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) same)

end
end T21.CaseGeometry
