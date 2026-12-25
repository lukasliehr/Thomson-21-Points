import T21.Cell126K
import T21.CellRegBase
import T21.CellRegS
namespace T21.Ref.Cell.K.Block126
open CAP Finset
private theorem folding {F : Nat → Bool} {g : Nat → Nat → Nat} (l : List Nat) :
    ∀ z, l.foldr (fun i next x => next (g i x)) F z = true → ∃ b, F b = true := by
  induction l with
  | nil => exact fun z h => ⟨z,h⟩
  | cons i t ih => exact fun z h => ih _ h

theorem block_result {m w : Nat} {F : Nat → Bool} (h : Fast.block24 m w F = true) : ∃ b, F b = true := by
  unfold Fast.block24 Fast.widen at h
  simp only [frcN_eq] at h
  exact folding (List.range 63) 0 h

theorem witness {m w : Nat} (h : first24 m w = true) :
    ∃ b, audit m w b = true ∧ Pd.pd (par 126) b = true := by
  obtain ⟨b,hb⟩ := block_result (bt h).2
  exact ⟨b,bt hb⟩

end T21.Ref.Cell.K.Block126
