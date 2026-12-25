import T21.TwoPairScal
import T21.TwoC03a
import T21.TwoC03b
import T21.TwoC03c
import T21.TwoC03p

/-! A07: the energy of a minimizer and the separation of its points. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

/-- The series that all marked certificates share. -/
def pser : ℕ → ℝ := coefs serS serP

theorem ser_le {Y : Config} (hY : admissible Y) (i j : Label) (hij : i ≠ j) :
    hs 15 pser ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have hy := hY.2
  rw [pser, hs_serD _ _ 15 rfl, inner_eq_chord hy]
  have r2 := chord_le hy i j
  have r0 := chord_pos hY hij
  refine (resid_sound (X := serX) (H := serH) (by decide +kernel) (by decide) (by decide) (by norm_num) ser_pos r0 ?_ ?_).le
  · push_cast; positivity
  · simp only [last]; push_cast; linarith

theorem ser_le_near {Y : Config} (hY : admissible Y) (i j : Label) (hij : i ≠ j) (hr : ‖Y i - Y j‖ ≤ 0.51) :
    hs 15 pser ⟪Y i, Y j⟫ + serG / serS ≤ ‖Y i - Y j‖⁻¹ := by
  have hy := hY.2
  have r0 := chord_pos hY hij
  have a := (resid_sound (X := serX) (H := serH) (by decide +kernel) (by decide) (by decide) (by norm_num) ser_gain r0
    (by push_cast; positivity) (by simp only [last]; push_cast; linarith)).le
  rw [pser, hs_serD _ _ 15 rfl, inner_eq_chord hy]
  refine le_of_eq_of_le ?_ a
  rw [← add_div]
  congr 1
  have e1 : serP = 1 :: serP.tail ∨ True := Or.inr trivial
  simp only [serD, serP, List.length_cons, List.length_nil, List.tail_cons, sum_range_succ', List.getD_cons_succ,
    List.getD_cons_zero, serG]
  have z : ∀ x, Zonal.D 0 0 x = 1 := fun x => P_zero x
  simp only [z]
  push_cast
  ring

/-- The energy with one short chord. -/
theorem short_energy {Y : Config} (hY : admissible Y) {i j : Label} (hij : i ≠ j) (hr : ‖Y i - Y j‖ ≤ 0.51) :
    U < energy Y := by
  classical
  have S0 : (0 : ℝ) < serS := by norm_num [serS]
  have g0 : (0 : ℝ) ≤ serG / serS := by norm_num [serS, serG]
  have E := free_energy hY.2 univ 15 pser (fun _ => 0) (fun _ => 0)
    (fun l hl => pays_zero (by
      have hl' := mem_Icc.mp hl
      refine div_nonneg (Int.cast_nonneg ?_) S0.le
      have : ∀ l < 16, 0 ≤ serP.getD l 0 := by decide
      exact this l (by omega)))
    (fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then serG / serS else 0) (fun a b hab => by
      split_ifs with h
      · refine ser_le_near hY a b hab ?_
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr
        · rw [norm_sub_rev]; exact hr
      · rw [add_zero]; exact ser_le hY a b hab)
  have G : 2 * (serG / serS : ℝ) ≤ ∑ a : Label, ∑ b ∈ univ.erase a,
      (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (serG / serS : ℝ) else 0) := by
    have p : ∀ a, 0 ≤ ∑ b ∈ univ.erase a, (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (serG / serS : ℝ) else 0) :=
      fun a => sum_nonneg fun b _ => by split_ifs <;> [exact g0; exact le_rfl]
    have q : ∀ a b, a ≠ b → (a = i ∧ b = j) ∨ (a = j ∧ b = i) → (serG / serS : ℝ) ≤
        ∑ b ∈ univ.erase a, (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (serG / serS : ℝ) else 0) := by
      intro a b hab h
      refine le_of_eq_of_le ?_ (single_le_sum (fun b _ => by split_ifs <;> [exact g0; exact le_rfl])
        (mem_erase.mpr ⟨hab.symm, mem_univ b⟩))
      rw [if_pos h]
    have s := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset Label)) fun a _ _ => p a
    rw [sum_pair hij] at s
    have := q i j hij (Or.inl ⟨rfl, rfl⟩)
    have := q j i hij.symm (Or.inr ⟨rfl, rfl⟩)
    linarith
  rw [← energy_double, card_univ, Fintype.card_fin] at E
  simp only [inner_zero_left, sum_const_zero, mul_zero, add_zero, sub_zero] at E
  have s1 : ∑ l ∈ range (15+1), pser l = (sumI serP : ℝ) / serS := by
    rw [sumI_eq, sum_div]; rfl
  have p0 : pser 0 = (serP.headD 0 : ℤ) / serS := rfl
  rw [s1, p0] at E
  have B : ((2 * 167641623 * serS : ℤ) : ℝ) < ((21 * (21 * serP.headD 0 - sumI serP) + 2 * serG) * 1000000 : ℤ) :=
    Int.cast_lt.mpr ser_big
  push_cast at B E
  have B' : 2 * U < 21 ^ 2 * ((serP.headD 0 : ℤ) / serS : ℝ) - 21 * ((sumI serP : ℤ) / serS) + 2 * (serG / serS) := by
    have : 21 ^ 2 * ((serP.headD 0 : ℤ) / serS : ℝ) - 21 * ((sumI serP : ℤ) / serS) + 2 * (serG / serS) =
      (21 * (21 * (serP.headD 0 : ℤ) - (sumI serP : ℤ)) + 2 * serG) / serS := by field_simp
    rw [this]
    refine (mul_le_mul_of_nonneg_left U_le6 zero_le_two).trans_lt ?_
    rw [lt_div_iff₀ S0]; linarith
  linarith

theorem sep0_p : sep0.p0 :: sep0.rows.map PairRow.p = serP ∧ sep0.S = serS := by decide +kernel
theorem sep1_p : sep1.p0 :: sep1.rows.map PairRow.p = serP ∧ sep1.S = serS := by decide +kernel
theorem sep2_p : sep2.p0 :: sep2.rows.map PairRow.p = serP ∧ sep2.S = serS := by decide +kernel

theorem pv_eq {D : PairData} (h : D.p0 :: D.rows.map PairRow.p = serP ∧ D.S = serS) : pv D = pser := by
  rw [pv, pser, h.1, h.2]

/-- Separation, for the energy bound alone. -/
theorem separation {Y : Config} (hY : minimizes Y) (hU : energy Y ≤ U) (i j : Label) (hij : i ≠ j) :
    0.63 < chord Y i j := by
  classical
  by_contra no
  push Not at no
  obtain ⟨⟨a, b⟩, hab, min⟩ := exists_min_image (univ.offDiag : Finset (Label × Label)) (fun p => chord Y p.1 p.2)
    ⟨(i, j), by simpa using hij⟩
  have ab : a ≠ b := by simpa using hab
  have d1 : ‖Y a - Y b‖ ≤ 0.63 := (min (i, j) (by simpa using hij)).trans no
  have low : ∀ x y : Label, x ≠ y → ‖Y a - Y b‖ ≤ ‖Y x - Y y‖ := fun x y h => min (x, y) (by simpa using h)
  have hy := hY.1.2
  have d2 : 0.51 < ‖Y a - Y b‖ := by
    by_contra h
    push Not at h
    exact absurd (short_energy hY.1 ab h) (not_lt.mpr hU)
  have t0 : -1 < ⟪Y a, Y b⟫ := by rw [inner_eq_chord hy]; nlinarith
  have hp := ser_le hY.1
  rcases le_total ‖Y a - Y b‖ 0.55 with d3 | d3
  · refine absurd (pair_excluded sep0_scal (G := sep0G) (by
      intro m hm; interval_cases m
      · exact sep0_free0
      · exact sep0_free1
      · exact sep0_free2
      · exact sep0_free3
      · exact sep0_free4) (by decide) hY (by rw [pv_eq sep0_p]; exact hp) ab t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [sep0]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [sep0]; push_cast; nlinarith
    · intro z za zb
      have h1 := low a z za.symm
      have h2 := low b z zb.symm
      left; constructor <;> simp only [sep0G] <;> push_cast <;> linarith
  rcases le_total ‖Y a - Y b‖ 0.60 with d4 | d4
  · refine absurd (pair_excluded sep1_scal (G := sep1G) (by
      intro m hm; interval_cases m
      · exact sep1_free0
      · exact sep1_free1
      · exact sep1_free2
      · exact sep1_free3
      · exact sep1_free4) (by decide) hY (by rw [pv_eq sep1_p]; exact hp) ab t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [sep1]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [sep1]; push_cast; nlinarith
    · intro z za zb
      have h1 := low a z za.symm
      have h2 := low b z zb.symm
      left; constructor <;> simp only [sep1G] <;> push_cast <;> linarith
  · refine absurd (pair_excluded sep2_scal (G := sep2G) (by
      intro m hm; interval_cases m
      · exact sep2_free0
      · exact sep2_free1
      · exact sep2_free2
      · exact sep2_free3
      · exact sep2_free4) (by decide) hY (by rw [pv_eq sep2_p]; exact hp) ab t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [sep2]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [sep2]; push_cast; nlinarith
    · intro z za zb
      have h1 := low a z za.symm
      have h2 := low b z zb.symm
      left; constructor <;> simp only [sep2G] <;> push_cast <;> linarith

/-- A07 from a configuration with energy below `U`. -/
theorem s07 (h : ∃ X, admissible X ∧ energy X < U) : S07 := by
  intro Y hY
  obtain ⟨X, hX, hE⟩ := h
  have e : energy Y < U := (hY.2 X hX).trans_lt hE
  exact ⟨e, separation hY e.le⟩

end T21.Two
