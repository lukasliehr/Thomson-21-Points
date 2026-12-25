import T21.HullLeft
import T21.HullPlug
import T21.NearC0
import T21.NearC1
import T21.NearC2
import T21.NearL00
import T21.NearL20
import T21.NearL21

/-! # The three hulls near the optimum

`rows`: they are the hulls that `T21.hulls_rest` leaves open. `near`: every minimizer with one of them is, after a relabelling, in one of the boxes `T21.Dom.all`. -/
set_option maxRecDepth 100000
noncomputable section
namespace T21.Near
open T21.Gen T21.Cov
/-- the hulls near the optimum -/
def FL : List ℕ := [C0.r, C1.r, C2.r]
theorem row_of {F r : ℕ} {l : List ℕ} (hr : r ∈ FL) (h : T21.Face.K.force F (fun F => rowChk F r l) = true) : RowOr FL F := .inl ⟨r, hr, l, by rwa [T21.Face.force_eq] at h⟩
theorem row0 : RowOr FL Left.F0 := row_of (r := C0.r) (l := [15, 17, 19, 20, 14, 21, 2, 5, 8, 18, 6, 12, 13, 11, 9, 7, 4, 1, 16, 10, 3]) (by simp [FL]) (by decide +kernel)
theorem row1 : RowOr FL Left.F1 := row_of (r := C1.r) (l := [4, 11, 12, 13, 1, 5, 8, 7, 9, 18, 2, 14, 6, 19, 17, 3, 20, 15, 10, 21, 16]) (by simp [FL]) (by decide +kernel)
theorem row2 : RowOr FL Left.F2 := row_of (r := C2.r) (l := [4, 18, 10, 3, 15, 9, 2, 8, 7, 14, 6, 5, 13, 12, 11, 19, 20, 21, 16, 17, 1]) (by simp [FL]) (by decide +kernel)
theorem rows : Left.Rest FL := ⟨row0, row1, row2⟩
/-- **A minimizer with a hull near the optimum is in one of the boxes.** -/
theorem near (h07 : Known) : ∀ r ∈ FL, SNear (InBoxes Dom.all) r := by
  intro r hr
  simp only [FL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact C0.cover h07 (L00.cell h07)
  · exact C1.cover h07
  · exact C2.cover h07 (L20.cell h07) (L21.cell h07)
/-- **The hull of every minimizer is near the optimum.** -/
theorem hulls (h07 : Known) : AllRows FL := hulls_rest h07 rows
end T21.Near
#print axioms T21.Near.near
#print axioms T21.Near.hulls
