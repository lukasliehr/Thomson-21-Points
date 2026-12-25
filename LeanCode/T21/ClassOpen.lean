import T21.ClassGlue

/-! # A searched class with some hulls still open

`L`: the hulls of a block that no test excludes; what is needed for them is a hypothesis. Used by the files `ClassO<ab>.lean`. -/
set_option Elab.async false
noncomputable section
namespace T21.Gen

theorem blkOpen {FL : List ℕ} {HB c G : ℕ} {L : List ℕ} (no : NoSet HB c G) (cov : allIn c G L = true) (h : ∀ k ∈ L, RowOr FL (hullAt HB k)) :
    ∀ i < c, RowOr FL (hullAt HB i) := fun i hi => (allIn_get cov hi).elim (fun g => .inr (no i hi g)) (h i)
end T21.Gen
#print axioms T21.Gen.blkOpen
