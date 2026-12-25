import T21.Stationary
import T21.HullLinkSuccessor
namespace T21.CaseGeometry
open Finset TangentCircle
open scoped RealInnerProductSpace
noncomputable section

private def directed {Y : Config} (A : Faceted Y) {i : Label} (F : TangentFrame (Y i)) (j k : Label) :=
  if triangle A.mask i j k ∧ turn F j k < Real.pi then turn F j k else 0

private theorem directed_sum {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles) (i : Label)
    (F : TangentFrame (Y i)) : (∑ j,∑ k,directed A F j k)=2*Real.pi := by
  classical
  let N := A.neighbors i
  haveI : Nonempty ↥N := (A.neighbors_nonempty hy hh cap i).to_subtype
  have existsNext (j : N) := A.short_successor hy hh cap facial F ((A.neighbor_iff ..).mp j.2)
  let winner (j : N) := Classical.choose (existsNext j)
  have wins (j : N) := Classical.choose_spec (existsNext j)
  have win (j : N) : triangle A.mask i j.val (winner j) ∧ turn F j.val (winner j) < Real.pi := (wins j).1
  let next (j : N) : N := ⟨winner j,(A.neighbor_iff ..).mpr ((A.mask_sym ..).trans (win j).1.2.2.2.2.2)⟩
  let arg (j : N) := az F j.val
  have inj : Function.Injective arg := fun a b same => Subtype.ext (A.azimuth_injective hy hh cap F
    ((A.neighbor_iff ..).mp a.2) ((A.neighbor_iff ..).mp b.2) same)
  have ne (j : N) : next j≠j := fun eq => (win j).1.2.1 (congrArg Subtype.val eq).symm
  have low (j k : N) (jk : j≠k) : gap (arg j) (arg (next j)) ≤ gap (arg j) (arg k) := by
    have t := (win j).1
    exact A.minimal_short hy hh cap F (facial (triangle_in_faces A.mask_sym t)) t.1 t.2.2.1.symm t.2.1 (win j).2
      ((A.neighbor_iff ..).mp k.2) (fun eq => jk (Subtype.ext eq))
  have sum := sum_gaps arg inj (fun _ => Complex.arg_mem_Ioc _) next ne low
  calc
    _ = ∑ j∈N,∑ k,directed A F j k := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ off
      apply sum_eq_zero;intro k _
      have impossible : ¬triangle A.mask i j k := fun t => off ((A.neighbor_iff ..).mpr t.2.2.2.1)
      simp [directed,impossible]
    _ = ∑ j : N,∑ k,directed A F j.val k := (sum_coe_sort N _).symm
    _ = ∑ j : N,gap (arg j) (arg (next j)) := by
      apply sum_congr rfl;intro j _
      rw [sum_eq_single_of_mem (winner j) (mem_univ _) _]
      · simp only [directed,(win j),if_true];rfl
      · intro k _ diff
        apply if_neg
        intro v
        exact diff ((wins j).2 k v)
    _ = _ := sum

private theorem symTri {Y : Config} (A : Faceted Y) {i j k} (t : triangle A.mask i j k) : triangle A.mask i k j := by
  obtain ⟨ij,jk,ki,ej,m,e⟩ := t
  exact ⟨ki.symm,jk.symm,ij.symm,(A.mask_sym ..).trans e,(A.mask_sym ..).trans m,(A.mask_sym ..).trans ej⟩

private theorem pair_charge {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    {i j k : Label} (F : TangentFrame (Y i)) :
    directed A F j k+directed A F k j =
      if triangle A.mask i j k then angle (product Y j k) (product Y i j) (product Y i k) else 0 := by
  by_cases t : triangle A.mask i j k
  · have rev := symTri A t
    have ej := t.2.2.2.1
    have ek := rev.2.2.2.1
    have nj := A.nonzero_projection hy hh cap F ej
    have nk := A.nonzero_projection hy hh cap F ek
    have distinct : az F j≠az F k := fun eq => t.2.1 (A.azimuth_injective hy hh cap F ej ek eq)
    have comp := gap_reverse distinct
    change turn F j k+turn F k j=2*Real.pi at comp
    have straight := A.not_straight hy hh cap F (facial (triangle_in_faces A.mask_sym t)) t.1 t.2.2.1.symm t.2.1
    rw [if_pos t]
    by_cases s : turn F j k < Real.pi
    · have other : ¬turn F k j < Real.pi := by linarith only [comp,s]
      simp only [directed,t,rev,s,other,true_and,if_true,if_false,add_zero]
      exact (F.angle_at (hy.2 _) (hy.2 _) nj nk (turn_pos F distinct).1.le s.le (gap_cos ..)).symm
    · have short : turn F k j < Real.pi := by linarith only [comp,lt_of_le_of_ne (le_of_not_gt s) straight.symm]
      simp only [directed,t,rev,s,short,true_and,if_true,if_false,zero_add]
      apply (F.angle_at (hy.2 _) (hy.2 _) nj nk (turn_pos F distinct.symm).1.le short.le _).symm
      calc
        _ = Real.cos (az F k-az F j) := gap_cos .. 
        _ = _ := by rw [←Real.cos_neg (az F k-az F j),neg_sub];rfl
  · have rev : ¬triangle A.mask i k j := fun g => t (symTri A g)
    simp [directed,t,rev]

theorem Faceted.angle_sum {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles) (i : Label) :
    (∑ j,∑ k, if j<k ∧ triangle A.mask i j k then
      angle (product Y j k) (product Y i j) (product Y i k) else 0)=2*Real.pi := by
  obtain ⟨F⟩ := tangent_frame (Y i) (hy.2 i)
  have e := sum_diag_cross univ (directed A F)
  have diag (j : Label) : directed A F j j=0 := by simp [directed,triangle]
  simp only [diag,sum_const_zero,zero_add] at e
  rw [directed_sum A hy hh cap facial i F] at e
  rw [e]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro k _
  rw [pair_charge A hy hh cap facial]
  by_cases o : j<k <;> simp [o]

end
end T21.CaseGeometry
