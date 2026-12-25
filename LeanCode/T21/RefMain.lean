import T21.RefStat
import T21.RefGroup

/-! The reference configuration: A06 of the blueprint. -/

namespace T21

/-- A06: existence, uniqueness, digits, admissibility and symmetries of the reference configuration. -/
theorem S06_proof : S06 := by
  obtain ⟨p, h⟩ := Ref.exists_critical
  obtain ⟨d, e⟩ := Ref.digits h
  exact ⟨p, h, fun _ k => Ref.critical_unique h k, d, e.1, e.2, h.admissible, h.symmetries⟩

end T21
