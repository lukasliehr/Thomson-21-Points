import T21.RefRoot
import T21.Interface

/-! Chords of the reference configuration at the critical point. -/

namespace T21.Ref
open Finset CAP CAP.Interval CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
variable {p : PN}

/-- The enclosures of the inner products. -/
theorem fenc_inner (h : Critical p) (i j : Fin 21) :
    FEnc pr bi (bdot ops envNear 0 0 i j).v ⟪conf p i, conf p j⟫ := by
  rw [inner_conf]
  exact (has_dot (k := 0) (l := 0) (near_env h) i j).v

private def test (i j : ℕ) (u : Ball) : Bool :=
  ltQ pr bi u 357871 500000 && cond (isEdge i j) (gtQ pr bi u 22026479 50000000) (ltQ pr bi u 70791311 200000000)

private theorem pair_check_eq : pairCheck = pairsAll 21 (fun i j => test i j (bdot ops envNear 0 0 i j).v) := rfl

private theorem test_ok {i j : ℕ} (hij : i < j) (hj : j < 21) : test i j (bdot ops envNear 0 0 i j).v = true :=
  pairsAll_sound (pair_check_eq.symm.trans pair_ok) hij hj

private theorem test_sound {i j : ℕ} {u : Ball} {x : ℝ} (hu : FEnc pr bi u x) (c : test i j u = true) :
    x < 357871 / 500000 ∧ (isEdge i j = true → 22026479 / 50000000 < x) ∧ (isEdge i j = false → x < 70791311 / 200000000) := by
  rw [test, Bool.and_eq_true] at c
  refine ⟨?_, fun e => ?_, fun e => ?_⟩
  · exact_mod_cast ltQ_sound (by norm_num) c.1 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast gtQ_sound (by norm_num) c2 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast ltQ_sound (by norm_num) c2 hu

theorem pairs (h : Critical p) {i j : Fin 21} (hij : i < j) :
    ⟪conf p i, conf p j⟫ < 357871 / 500000 ∧
    (isEdge i j = true → 22026479 / 50000000 < ⟪conf p i, conf p j⟫) ∧
    (isEdge i j = false → ⟪conf p i, conf p j⟫ < 70791311 / 200000000) :=
  test_sound (fenc_inner h i j) (test_ok hij j.isLt)

theorem _root_.T21.Critical.unit (_ : Critical p) (i : Fin 21) : ‖conf p i‖ = 1 := conf_unit p i

theorem chord_sq (p : PN) (i j : Fin 21) : chord (conf p) i j ^ 2 = 2 - 2 * ⟪conf p i, conf p j⟫ := by
  rw [chord, norm_sub_sq_real, conf_unit, conf_unit]; ring

theorem chord_comm (Y : Config) (i j : Fin 21) : chord Y i j = chord Y j i := norm_sub_rev _ _

/-- All chords exceed 0.754. -/
theorem _root_.T21.Critical.chord_gt (h : Critical p) {i j : Fin 21} (hij : i ≠ j) : 0.754 < chord (conf p) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]; exact this hij.symm (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have b := (pairs h hl).1
  have s := chord_sq p i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf p) i j ^ 2
  rw [s]; norm_num; linarith

/-- The chords of the 57 edges are below 1.0578. -/
theorem _root_.T21.Critical.edge_lt (h : Critical p) {i j : Fin 21} (hij : i ≠ j)
    (e : adjacent refRow i j = true) : chord (conf p) i j < 1.0578 := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [refRow_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have b := (pairs h hl).2.1 (by rw [isEdge_row]; exact e)
  have s := chord_sq p i j
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [s]; norm_num; linarith

/-- All other chords are above 1.1367. -/
theorem _root_.T21.Critical.nonedge_gt (h : Critical p) {i j : Fin 21} (hij : i ≠ j)
    (e : adjacent refRow i j = false) : 1.1367 < chord (conf p) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [refRow_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have b := (pairs h hl).2.2 (by rw [isEdge_row]; exact e)
  have s := chord_sq p i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf p) i j ^ 2
  rw [s]; norm_num; linarith

theorem _root_.T21.Critical.admissible (h : Critical p) : admissible (conf p) := by
  refine ⟨fun i j e => by_contra fun hij => ?_, h.unit⟩
  have c := h.chord_gt hij
  rw [chord, e, sub_self, norm_zero] at c
  norm_num at c

theorem _root_.T21.Critical.energy_lt (h : Critical p) : F p < 167.64162239927045 := by
  refine (digits h).2.2.trans ?_
  norm_num [e0]

theorem _root_.T21.Critical.energy_lt_U (h : Critical p) : F p < U := by
  refine h.energy_lt.trans ?_
  norm_num [U]

/-- There is an admissible configuration with energy below the threshold `U`. -/
theorem exists_below : ∃ X : Config, admissible X ∧ energy X < U := by
  obtain ⟨p, h⟩ := exists_critical
  exact ⟨conf p, h.admissible, h.energy_lt_U⟩

/-- A minimizer has energy below `U`: the first part of `S07`. -/
theorem _root_.T21.minimizes.energy_lt_U {Y : Config} (hY : minimizes Y) : energy Y < U := by
  obtain ⟨X, h1, h2⟩ := exists_below
  exact (hY.2 X h1).trans_lt h2

end
end T21.Ref
