import T21.PhysicalFace
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem triangle_in_faces {m : ℕ} (symm : ∀ i j, adjacent m i j = adjacent m j i)
    {i j k : Label} (h : triangle m i j k) : {i,j,k} ∈ faces m := by
  classical
  obtain ⟨ij,jk,ki,eij,ejk,eki⟩ := h
  apply mem_filter.mpr
  constructor
  · apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    simp [card_insert_of_notMem,ij,jk,ki.symm]
  · intro a ha b hb ab
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | contradiction | exact eij | exact ejk | exact eki |
        exact (symm _ _).trans eij | exact (symm _ _).trans ejk | exact (symm _ _).trans eki

theorem support_from_facets {m : ℕ} {Y : Config} (hy : admissible Y)
    (symm : ∀ i j, adjacent m i j = adjacent m j i)
    {h : ℝ} (planes : ∀ f ∈ faces m, ∃ (n : V) (s : ℝ), ‖n‖=1 ∧ h<s ∧ ∀ l ∈ f, ⟪n,Y l⟫=s)
    {i j k : Label} (t : triangle m i j k) (hh : 0≤h := by norm_num) (h1 : h<1 := by norm_num) :
    0 ≤ supportPoly (product Y j k) (product Y i k) (product Y i j) h := by
  obtain ⟨n,s,hn,hs,plane⟩ := planes _ (triangle_in_faces symm t)
  exact PhysicalFace.support_from_plane n (Y i) (Y j) (Y k) hn (hy.2 _) (hy.2 _) (hy.2 _)
    (hy.1.ne t.1) (plane i (by simp)) (plane j (by simp)) (plane k (by simp)) hh hs.le h1

end
end T21.CaseGeometry
