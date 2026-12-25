import T21.RefCheckW
import T21.RefCheckV
import T21.RefCheckM
import T21.RefCheckD
import T21.RefCheckP
import T21.Mask

/-! Certificate C01 of the blueprint: the kernel checks for the reference configuration. -/

namespace T21.Ref
set_option maxRecDepth 100000

theorem hess_ok : ∀ k : Fin 10, hessRow k = true := by
  intro k; fin_cases k
  exacts [hess0, hess1, hess2, hess3, hess4, hess5, hess6, hess7, hess8, hess9]
theorem isEdge_row : ∀ i j : Fin 21, isEdge i j = CaseGeometry.adjacent refRow i j := by decide +kernel
theorem refRow_symm : ∀ i j : Fin 21, CaseGeometry.adjacent refRow i j = CaseGeometry.adjacent refRow j i := by decide +kernel
theorem refRow_diag : ∀ i : Fin 21, CaseGeometry.adjacent refRow i i = false := by decide +kernel
theorem isEdge_card : (Finset.univ.filter fun p : Fin 21 × Fin 21 => p.1 < p.2 ∧ isEdge p.1 p.2 = true).card = 57 := by
  decide +kernel

end T21.Ref
