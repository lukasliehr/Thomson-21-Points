import T21.RefJet
import T21.Model

/-! The points of the reference family through the codes of the kernel; inner products and energy. -/

namespace T21.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The coordinates before the scaling, and the reciprocal of the norm. -/
def zR (p : PN) (i m : ℕ) : ℝ := (rz p i m).v
def rR (p : PN) (i : ℕ) : ℝ := (rrad p i).v
def dotR (p : PN) (i j : ℕ) : ℝ := (rdot p i j).v

theorem inner_xyz (x y : V) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]

theorem ext3 {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

theorem norm_sq3 (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]; ring

/-- The value of a code. -/
def cval (p : PN) (c : ℕ) : ℝ := cond (Nat.beq (c % 2) 1) (-1) 1 * cond (Nat.ble 2 (c / 2)) (par p (c / 2 - 2)) ((c / 2 : ℕ) : ℝ)

theorem rx_v (p : PN) (c : ℕ) : (rx p c).v = cval p c := by
  unfold rx cval
  cases Nat.beq (c % 2) 1 <;> cases Nat.ble 2 (c / 2) <;> simp [rsub, rnat, rcst, rvar, realO]

private theorem v0 (p : PN) : cval p 0 = 0 := (one_mul _).trans Nat.cast_zero
private theorem v2 (p : PN) : cval p 2 = 1 := (one_mul _).trans Nat.cast_one
private theorem v3 (p : PN) : cval p 3 = -1 := (congrArg (-1 * ·) Nat.cast_one).trans (mul_one _)
private theorem ve (p : PN) (k : Fin 10) : cval p (2 * k + 4) = p k := by
  have h1 : (2 * k.val + 4) % 2 = 0 := by omega
  have h2 : (2 * k.val + 4) / 2 = k.val + 2 := by omega
  rw [cval, h1, h2, show Nat.beq 0 1 = false from rfl, show Nat.ble 2 (k.val + 2) = true from Nat.ble_eq.mpr (by omega)]
  simp [par]
private theorem vo (p : PN) (k : Fin 10) : cval p (2 * k + 5) = -p k := by
  have h1 : (2 * k.val + 5) % 2 = 1 := by omega
  have h2 : (2 * k.val + 5) / 2 = k.val + 2 := by omega
  rw [cval, h1, h2, show Nat.beq 1 1 = true from rfl, show Nat.ble 2 (k.val + 2) = true from Nat.ble_eq.mpr (by omega)]
  simp [par]

theorem coords_val (p : PN) (i : Fin 21) (m : Fin 3) : coords p i m = zR p i m := by
  rw [zR, rz, rx_v]
  fin_cases i <;> fin_cases m
  · exact (v0 p).symm
  · exact (ve p 0).symm
  · exact (v3 p).symm
  · exact (ve p 1).symm
  · exact (v0 p).symm
  · exact (v3 p).symm
  · exact (v0 p).symm
  · exact (vo p 0).symm
  · exact (v3 p).symm
  · exact (v3 p).symm
  · exact (vo p 2).symm
  · exact (ve p 3).symm
  · exact (v3 p).symm
  · exact (ve p 2).symm
  · exact (ve p 3).symm
  · exact (vo p 1).symm
  · exact (v0 p).symm
  · exact (v3 p).symm
  · exact (v0 p).symm
  · exact (ve p 4).symm
  · exact (v2 p).symm
  · exact (vo p 5).symm
  · exact (v0 p).symm
  · exact (v2 p).symm
  · exact (v2 p).symm
  · exact (ve p 6).symm
  · exact (ve p 7).symm
  · exact (v2 p).symm
  · exact (vo p 2).symm
  · exact (ve p 3).symm
  · exact (v3 p).symm
  · exact (ve p 6).symm
  · exact (ve p 7).symm
  · exact (v3 p).symm
  · exact (vo p 6).symm
  · exact (ve p 7).symm
  · exact (v3 p).symm
  · exact (v0 p).symm
  · exact (ve p 8).symm
  · exact (v0 p).symm
  · exact (v3 p).symm
  · exact (ve p 9).symm
  · exact (v2 p).symm
  · exact (v0 p).symm
  · exact (ve p 8).symm
  · exact (v0 p).symm
  · exact (v2 p).symm
  · exact (ve p 9).symm
  · exact (v0 p).symm
  · exact (vo p 4).symm
  · exact (v2 p).symm
  · exact (v0 p).symm
  · exact (v0 p).symm
  · exact (v2 p).symm
  · exact (v2 p).symm
  · exact (ve p 2).symm
  · exact (ve p 3).symm
  · exact (v2 p).symm
  · exact (vo p 6).symm
  · exact (ve p 7).symm
  · exact (ve p 5).symm
  · exact (v0 p).symm
  · exact (v2 p).symm

theorem rR_eq (p : PN) (i : ℕ) : rR p i = (Real.sqrt (zR p i 0 ^ 2 + zR p i 1 ^ 2 + zR p i 2 ^ 2))⁻¹ := by
  simp only [pow_two]; rfl

theorem z_pos (p : PN) (i : Fin 21) : 0 < zR p i 0 ^ 2 + zR p i 1 ^ 2 + zR p i 2 ^ 2 := by
  have h0 := coords_val p i 0
  have h1 := coords_val p i 1
  have h2 := coords_val p i 2
  change _ = zR p i 0 at h0
  change _ = zR p i 1 at h1
  change _ = zR p i 2 at h2
  rw [← h0, ← h1, ← h2]
  fin_cases i <;> simp [coords] <;> positivity

theorem rz_sq (p : PN) (i : Fin 21) : (zR p i 0 ^ 2 + zR p i 1 ^ 2 + zR p i 2 ^ 2) * rR p i ^ 2 = 1 := by
  rw [rR_eq, inv_pow, Real.sq_sqrt (z_pos p i).le, mul_inv_cancel₀ (z_pos p i).ne']

theorem rR_pos (p : PN) (i : Fin 21) : 0 < rR p i := by
  rw [rR_eq]; exact inv_pos.mpr (Real.sqrt_pos.mpr (z_pos p i))

/-- The configuration in the form that the kernel uses. -/
theorem conf_val (p : PN) (i : Fin 21) (m : Fin 3) : conf p i m = zR p i m * rR p i := by
  rw [rR_eq, ← div_eq_mul_inv]
  change coords p i m / Real.sqrt (coords p i 0 ^ 2 + coords p i 1 ^ 2 + coords p i 2 ^ 2) = _
  rw [coords_val, coords_val, coords_val, coords_val]
  rfl

theorem inner_conf (p : PN) (i j : Fin 21) : ⟪conf p i, conf p j⟫ = dotR p i j := by
  rw [inner_xyz]
  simp only [conf_val]
  change _ = rR p i * rR p j * (zR p i 0 * zR p j 0 + zR p i 1 * zR p j 1 + zR p i 2 * zR p j 2)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

theorem conf_unit (p : PN) (i : Fin 21) : ‖conf p i‖ = 1 := by
  have h : ‖conf p i‖ ^ 2 = 1 := by
    rw [norm_sq3, ← rz_sq p i]
    simp only [conf_val, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem conf_chord (p : PN) (i j : Fin 21) : ‖conf p i - conf p j‖ = Real.sqrt (2 - 2 * dotR p i j) := by
  have e : ‖conf p i - conf p j‖ ^ 2 = 2 - 2 * dotR p i j := by
    rw [← inner_conf, norm_sub_sq_real, conf_unit, conf_unit]; ring
  rw [← e, Real.sqrt_sq (norm_nonneg _)]

theorem sum_pairs (t : ℕ → ℕ → ℝ) (n : ℕ) : (∑ i : Fin n, ∑ j : Fin n, if i < j then t i j else 0) = psum n t := by
  rw [sum_comm, psum, ← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, t i j)]
  refine sum_congr rfl fun j _ => ?_
  have e : (∑ i : Fin n, if i < j then t i j else 0) = ∑ i : Fin n, (fun i : ℕ => if i < j.val then t i j else 0) i := rfl
  rw [e, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j.val then t i j else 0), ← sum_filter]
  refine sum_congr (ext fun i => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.trans j.isLt, h⟩⟩

theorem F_eqE (p : PN) : F p = (E p).v := by
  change energy (conf p) = psum 21 fun i j => (rterm p i j).v
  rw [← sum_pairs, energy]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conf_chord]
  simp only [dotR, rterm, rinv, rsqrt, rsub, rmul, rnat, rcst, realO, Nat.cast_ofNat]

end
end T21.Ref
