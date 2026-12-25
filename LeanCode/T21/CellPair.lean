import T21.RefForce

/-! **One pair in the comparison at weight one third** with an arbitrary centre: the exact fourth order remainder and the pair form. -/

namespace T21.Ref.Cell
open Finset
open scoped RealInnerProductSpace

/-- The remainder of `3 / r + ⟪y, e⟫ / r ^ 3`, normalized: `w` the change of the chord over `|e|`, `ρ` the new chord over the old one. -/
noncomputable def lam (w ρ : ℝ) : ℝ :=
  3 / 8 * (1 - w ^ 2) ^ 2 - w ^ 2 * (1 - w ^ 2) * (3 / (2 * ρ) + 1 / (2 * ρ ^ 3)) + w ^ 2 * (2 * w ^ 2 - 1) / ρ ^ 2

theorem lam_exact {s r k p : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) :
    3 / r + (p + k ^ 2) / r ^ 3 = 3 / s - 2 * p / s ^ 3 - k ^ 2 / (2 * s ^ 3) + 3 / 2 * p ^ 2 / s ^ 5 -
      k ^ 4 / s ^ 5 * lam ((r - s) / k) (r / s) := by
  have hp : p = (r ^ 2 - s ^ 2 - k ^ 2) / 2 := by linarith
  subst hp
  unfold lam
  field_simp
  ring

theorem cos_exact {s r k p : ℝ} (hs : 0 < s) (hk : 0 < k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) :
    p / (s * k) = (r - s) / k - k / s * (1 - ((r - s) / k) ^ 2) / 2 := by
  have hp : p = (r ^ 2 - s ^ 2 - k ^ 2) / 2 := by linarith
  subst hp
  field_simp
  ring

/-- The mixed term of the points and the pair, normalized. -/
noncomputable def kap (w ρ : ℝ) : ℝ := (1 + 2 / ρ) * w ^ 2 - 1

theorem inv_exact {s r k p : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) :
    1 / r = 1 / s - p / s ^ 3 + k ^ 2 * kap ((r - s) / k) (r / s) / (2 * s ^ 3) := by
  have hp : p = (r ^ 2 - s ^ 2 - k ^ 2) / 2 := by linarith
  subst hp
  unfold kap
  field_simp
  ring

/-- The form of a pair: `x = c_i - c_j`, `p = ⟪x, e⟫`, `q = |e|²`, `m = n_i + n_j` (radial parts), `D = |d_i|² + |d_j|²`, `ε = ε_i + ε_j`. -/
noncomputable def pf (s p q m D ε : ℝ) : ℝ :=
  12 / s - 3 * ε / s - 8 * p / s ^ 3 + 2 * ε * p / s ^ 3 + 4 * m / s + 6 * p ^ 2 / s ^ 5 - 2 * q / s ^ 3 - 2 * m * p / s ^ 3 + D / s

/-- **One pair**, exactly: `D = ε - 2 m`. -/
theorem pair_exact {s r k p m D ε : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k) (h : r ^ 2 = s ^ 2 + 2 * p + k ^ 2) 
    (hD : D = ε - 2 * m) :
    pf s p (k ^ 2) m D ε - (4 * (k ^ 4 / s ^ 5 * lam ((r - s) / k) (r / s)) + (D + ε) * (k ^ 2 * kap ((r - s) / k) (r / s) / (2 * s ^ 3))) =
      4 * (3 / r + (p + k ^ 2) / r ^ 3 - (D + ε) / 4 / r) := by
  have a := lam_exact hs hr hk h
  have b := inv_exact hs hr hk h
  have c : pf s p (k ^ 2) m D ε = 4 * (3 / s - 2 * p / s ^ 3 - k ^ 2 / (2 * s ^ 3) + 3 / 2 * p ^ 2 / s ^ 5) -
      (D + ε) * (1 / s - p / s ^ 3) := by
    subst hD
    unfold pf
    field_simp
    ring
  have d : 4 * (3 / r + (p + k ^ 2) / r ^ 3 - (D + ε) / 4 / r) = 4 * (3 / r + (p + k ^ 2) / r ^ 3) - (D + ε) * (1 / r) := by ring
  rw [c, d, a, b]
  ring

/-- The case of equal displacements. -/
theorem pair_zero {s m D ε : ℝ} (hs : 0 < s) (hD : D = ε - 2 * m) :
    pf s 0 0 m D ε = 4 * (3 / s - (D + ε) / 4 / s) := by
  subst hD
  unfold pf
  field_simp
  ring

/-- Three times the energy of a stationary configuration, against any centre. -/
theorem energy_center {c Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y) :
    12 * energy Y = pairSum fun i j => 4 * (3 / ‖Y i - Y j‖ + ⟪Y i - Y j, (Y - c) i - (Y - c) j⟫ / ‖Y i - Y j‖ ^ 3 -
      (2 * ⟪Y i, (Y - c) i⟫ + 2 * ⟪Y j, (Y - c) j⟫) / 4 / ‖Y i - Y j‖) := by
  let d := Y - c
  let f := fun i j => (‖Y i - Y j‖⁻¹) ^ 3 * (⟪Y j, d i⟫ - ⟪Y i, Y j⟫ * ⟪Y i, d i⟫)
  have row (i) : ∑ j, f i j = 0 := by
    have h := congrArg (fun v : V => ⟪v, d i⟫) (sy i)
    simpa only [sum_inner, real_inner_smul_left, inner_sub_left, inner_zero_left, f] using h
  have tot : ∑ i, ∑ j, f i j = 0 := sum_eq_zero fun i _ => row i
  rw [sum_diag_cross univ f] at tot
  have diag (i) : f i i = 0 := by simp [f, hY]
  simp only [diag, sum_const_zero, zero_add] at tot
  have tot : pairSum (fun i j => f i j + f j i) = 0 := tot
  have e : pairSum (fun i j => 4 * (3 / ‖Y i - Y j‖ + ⟪Y i - Y j, (Y - c) i - (Y - c) j⟫ / ‖Y i - Y j‖ ^ 3 -
      (2 * ⟪Y i, (Y - c) i⟫ + 2 * ⟪Y j, (Y - c) j⟫) / 4 / ‖Y i - Y j‖)) =
      pairSum fun i j => 12 * ‖Y i - Y j‖⁻¹ + (-4) * (f i j + f j i) := by
    refine pairSum_congr fun i j _ => ?_
    have s2 : ‖Y i - Y j‖ ^ 2 = 2 - 2 * ⟪Y i, Y j⟫ := by rw [norm_sub_sq_real, hY, hY]; ring
    have c1 : ⟪Y j, Y i⟫ = ⟪Y i, Y j⟫ := real_inner_comm _ _
    by_cases z : ‖Y i - Y j‖ = 0
    · simp [f, z, norm_sub_rev (Y j) (Y i)]
    have t : (2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫) / 4 / ‖Y i - Y j‖ = (2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫) / 4 * ‖Y i - Y j‖ ^ 2 / ‖Y i - Y j‖ ^ 3 := by
      field_simp
    change 4 * (3 / ‖Y i - Y j‖ + ⟪Y i - Y j, d i - d j⟫ / ‖Y i - Y j‖ ^ 3 - (2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫) / 4 / ‖Y i - Y j‖) = _
    rw [t, s2]
    simp only [f, norm_sub_rev (Y j) (Y i), c1, inner_sub_left, inner_sub_right]
    ring
  rw [e, pairSum_add, pairSum_mul, pairSum_mul, tot, energy_pairSum]
  ring

end T21.Ref.Cell
