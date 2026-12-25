import T21.OneLeg
import T21.FaceEdge

/-! # One cell of the packed test for pairs that are not edges -/
noncomputable section
namespace T21.One
open Finset Real T21.Face T21.Face.K T21.One.K

/-! ### One cell -/
/-- The nodes. -/
def pn (i : ℕ) : ℝ := ((380 * i : ℕ) : ℝ) / 2 ^ 20 - 1
theorem pn_lt (i : ℕ) : pn i < pn (i + 1) := by unfold pn; push_cast; linarith
theorem pn_sub (i : ℕ) : pn (i + 1) - pn i = 380 / 2 ^ 20 := by unfold pn; push_cast; ring
theorem pn_ge (i : ℕ) : -1 ≤ pn i := by unfold pn; have : (0:ℝ) ≤ ((380 * i : ℕ) : ℝ) := Nat.cast_nonneg _; linarith [div_nonneg this (by norm_num : (0:ℝ) ≤ 2 ^ 20)]
theorem pn_le {i : ℕ} (h : i ≤ 4090) : pn i ≤ 0.596 := by
  have : ((380 * i : ℕ) : ℝ) ≤ ((380 * 4090 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left _ h
  unfold pn; push_cast at *; linarith

/-- The second derivative on a cell. -/
theorem D2_cell {l i : ℕ} (hl : l < 8) (hi : i < 4090) {t : ℝ} (ht : t ∈ Set.Icc (pn i) (pn (i + 1))) :
    |Zonal.D l 2 t| ≤ |Zonal.D l 2 (pn i)| + 380 / 2 ^ 20 * k3 l := by
  have b : ∀ x ∈ Set.Icc (pn i) (pn (i + 1)), ‖Zonal.D l 3 x‖ ≤ k3 l := fun x hx =>
    D3_le hl ((pn_ge i).trans hx.1) (hx.2.trans ((pn_le (by omega)).trans (by norm_num)))
  have m := (convex_Icc (pn i) (pn (i + 1))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (Two.D_deriv_all l 2 x).hasDerivWithinAt) b (Set.left_mem_Icc.mpr (pn_lt i).le) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at m
  have s : t - pn i ≤ 380 / 2 ^ 20 := by rw [← pn_sub i]; linarith [ht.2]
  have k : (0 : ℝ) ≤ k3 l := Nat.cast_nonneg _
  have := abs_sub_abs_le_abs_sub (Zonal.D l 2 t) (Zonal.D l 2 (pn i))
  nlinarith [mul_le_mul_of_nonneg_left s k]

/-- Both signs of the interpolation bound. -/
theorem P_cell {l i : ℕ} (hl : l < 8) (hi : i < 4090) {t : ℝ} (ht : t ∈ Set.Icc (pn i) (pn (i + 1))) {E : ℝ}
    (hE : (|Zonal.D l 2 (pn i)| + 380 / 2 ^ 20 * k3 l) * ((380 / 2 ^ 20) ^ 2 / 8) ≤ E) :
    1 + Zonal.P l t ≤ lerp (pos (pn i) (pn (i + 1)) t) (1 + Zonal.P l (pn i) + E) (1 + Zonal.P l (pn (i + 1)) + E) ∧
    1 - Zonal.P l t ≤ lerp (pos (pn i) (pn (i + 1)) t) (1 - Zonal.P l (pn i) + E) (1 - Zonal.P l (pn (i + 1)) + E) := by
  have ab := pn_lt i
  have m0 : 0 ≤ |Zonal.D l 2 (pn i)| + 380 / 2 ^ 20 * (k3 l : ℝ) := by positivity
  have B : (|Zonal.D l 2 (pn i)| + 380 / 2 ^ 20 * k3 l) * bump (pn i) (pn (i + 1)) t ≤ E := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ m0) hE
    rw [← pn_sub i]; exact bump_le ..
  have c1 := leg_curved l ab (fun s hs => (abs_le.mp (D2_cell hl hi hs)).1) t ht
  have c2 : Curved (Zonal.P l) (pn i) (pn (i + 1)) (|Zonal.D l 2 (pn i)| + 380 / 2 ^ 20 * k3 l) :=
    curved_of_deriv ab (fun s _ => Two.D_deriv_all l 0 s) (fun s _ => Two.D_deriv_all l 1 s) fun s hs => (abs_le.mp (D2_cell hl hi hs)).2
  have c2 := c2 t ht
  simp only [lerp] at *
  constructor <;> linarith

theorem band2 {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h
theorem sd_eq {l : ℕ} (hl : l < 8) : ((k3 l * sd l : ℕ) : ℝ) * 2 ^ 35 = k3 l * sc l := by
  interval_cases l <;> norm_num [k3, sd, sc]
theorem sc_pos {l : ℕ} (hl : l < 8) : (0 : ℝ) < sc l := by interval_cases l <;> norm_num [sc]

/-- Arithmetic of one entry of the table. -/
theorem key_real {S p n v e : ℕ} {x L : ℝ} (hS : (0 : ℝ) < S) (hx : (S : ℝ) * x = p - n) (he : (S : ℝ) * 2 ^ 28 * L = e)
    (h : 268435456 * (S + p) + (e + 268435456 * S) ≤ v * S + 268435456 * (S + n)) : 1 + x + L ≤ (v : ℝ) / 2 ^ 28 := by
  have h := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hS
  linarith
theorem abs_nat (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with c | c
  · rw [Nat.sub_eq_zero_of_le c, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr c))]; push_cast [Nat.cast_sub c]; ring
  · rw [Nat.sub_eq_zero_of_le c, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr c))]; push_cast [Nat.cast_sub c]; ring
theorem loss_real {S a b k d : ℕ} {D : ℝ} (hS : (0 : ℝ) < S) (hD : (S : ℝ) * D = 2 ^ 40 * (a - b)) (hk : ((k * d : ℕ) : ℝ) * 2 ^ 35 = k * S) :
    (S : ℝ) * 2 ^ 28 * ((|D| + 380 / 2 ^ 20 * k) * ((380 / 2 ^ 20) ^ 2 / 8)) =
      ((144400 * (((a - b) + (b - a)) * 33554432 + 380 * k * d) : ℕ) : ℝ) := by
  have q := congrArg abs hD
  rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 40), ← abs_nat] at q
  generalize (a - b) + (b - a) = m at *
  push_cast at hk ⊢
  linear_combination (2 ^ 28 * ((380 / 2 ^ 20) ^ 2 / 8) : ℝ) * q - (380 / 2 ^ 20 * (2 ^ 28 * ((380 / 2 ^ 20) ^ 2 / 8)) : ℝ) * hk
theorem cellV_nat {vp vn l i : ℕ} (h : cellV vp vn l i = true) : ∃ e y z : ℕ, y = 380 * i ∧ z = 380 * (i + 1) ∧
    e = 144400 * (((hor y (dp l) - hor y (dn l)) + (hor y (dn l) - hor y (dp l))) * 33554432 + 380 * k3 l * sd l) ∧
    268435456 * (sc l + hor y (cp l)) + (e + 268435456 * sc l) ≤ lane vp i * sc l + 268435456 * (sc l + hor y (cn l)) ∧
    268435456 * (sc l + hor z (cp l)) + (e + 268435456 * sc l) ≤ lane vp (i + 1) * sc l + 268435456 * (sc l + hor z (cn l)) ∧
    268435456 * (sc l + hor y (cn l)) + (e + 268435456 * sc l) ≤ lane vn i * sc l + 268435456 * (sc l + hor y (cp l)) ∧
    268435456 * (sc l + hor z (cn l)) + (e + 268435456 * sc l) ≤ lane vn (i + 1) * sc l + 268435456 * (sc l + hor z (cp l)) := by
  simp -implicitDefEqProofs only [cellV, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h⟩

theorem cellV_sound {vp vn l i : ℕ} (hl : l < 8) (hi : i < 4090) (h : cellV vp vn l i = true) {t : ℝ} (ht : t ∈ Set.Icc (pn i) (pn (i + 1))) :
    1 + Zonal.P l t ≤ lerp (pos (pn i) (pn (i + 1)) t) ((lane vp i : ℕ) / 2 ^ 28) ((lane vp (i + 1) : ℕ) / 2 ^ 28) ∧
    1 - Zonal.P l t ≤ lerp (pos (pn i) (pn (i + 1)) t) ((lane vn i : ℕ) / 2 ^ 28) ((lane vn (i + 1) : ℕ) / 2 ^ 28) := by
  obtain ⟨e, y, z, hy, hz, he, h1, h2, h3, h4⟩ := cellV_nat h
  have S := sc_pos hl
  have p0 : (sc l : ℝ) * Zonal.P l (pn i) = (hor y (cp l) : ℕ) - (hor y (cn l) : ℕ) := by unfold pn; rw [← hy]; exact P_poly hl y
  have p1 : (sc l : ℝ) * Zonal.P l (pn (i + 1)) = (hor z (cp l) : ℕ) - (hor z (cn l) : ℕ) := by unfold pn; rw [← hz]; exact P_poly hl z
  have d0 : (sc l : ℝ) * Zonal.D l 2 (pn i) = 2 ^ 40 * ((hor y (dp l) : ℕ) - (hor y (dn l) : ℕ)) := by unfold pn; rw [← hy]; exact D_poly hl y
  have L := loss_real S d0 (sd_eq hl)
  rw [← he] at L
  have E := P_cell hl hi ht (le_refl _)
  have hp := pos_mem (pn_lt i) ht
  have neg : ∀ {p n : ℕ} {x : ℝ}, (sc l : ℝ) * x = (p : ℝ) - n → (sc l : ℝ) * (-x) = (n : ℝ) - p := fun h => by linarith
  exact ⟨E.1.trans (lerp_mono hp (key_real S p0 L h1) (key_real S p1 L h2)),
    E.2.trans (lerp_mono hp (key_real S (neg p0) L h3) (key_real S (neg p1) L h4))⟩

/-- `1/ρ` lies above a line for every `q ≥ 0`. -/
theorem inv_line {ρ q : ℝ} (hρ : 0 < ρ) (hq : 0 ≤ q) : (3 * q - q ^ 3 * ρ ^ 2) / 2 ≤ ρ⁻¹ := by
  rw [← one_div, le_div_iff₀ hρ]
  have w : 0 ≤ q * ρ := by positivity
  nlinarith [mul_nonneg (sq_nonneg (q * ρ - 1)) (by linarith : (0:ℝ) ≤ q * ρ + 2)]
theorem rhs_real {v r j : ℕ} (hj : j ≤ 4090) (h : v * 134217728 + r * (r * r) * (4194304 - 760 * j) ≤ 3 * r * 1152921504606846976) :
    (v : ℝ) / 2 ^ 54 ≤ (3 * (r / 2 ^ 20 : ℝ) - (r / 2 ^ 20 : ℝ) ^ 3 * 2) / 2 + (r / 2 ^ 20 : ℝ) ^ 3 * pn j := by
  have hb := (Nat.cast_le (α := ℝ)).mpr h
  have c : ((4194304 - 760 * j : ℕ) : ℝ) = 4194304 - 760 * j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Nat.cast_add, Nat.cast_mul (r * (r * r)), c] at hb
  push_cast at hb
  unfold pn; push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem cellB_nat {b q i : ℕ} (h : cellB b q i = true) : ∃ r, 
    lane b i * 134217728 + r * (r * r) * (4194304 - 760 * i) ≤ 3 * r * 1152921504606846976 ∧
    lane b (i + 1) * 134217728 + r * (r * r) * (4194304 - 760 * (i + 1)) ≤ 3 * r * 1152921504606846976 := by
  simp -implicitDefEqProofs only [cellB, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at h
  exact ⟨_, h⟩
theorem cellB_sound {b q i : ℕ} (hi : i < 4090) (h : cellB b q i = true) {ρ : ℝ} (hρ : 0 < ρ) (ht : 1 - ρ ^ 2 / 2 ∈ Set.Icc (pn i) (pn (i + 1))) :
    lerp (pos (pn i) (pn (i + 1)) (1 - ρ ^ 2 / 2)) ((lane b i : ℕ) / 2 ^ 54) ((lane b (i + 1) : ℕ) / 2 ^ 54) ≤ ρ⁻¹ := by
  obtain ⟨r, h1, h2⟩ := cellB_nat h
  refine le_trans ?_ (inv_line (q := r / 2 ^ 20) hρ (by positivity))
  refine (lerp_mono (pos_mem (pn_lt i) ht) (rhs_real (by omega) h1) (rhs_real (by omega) h2)).trans (le_of_eq ?_)
  rw [lerp_lin (pn_lt i)]; ring
end T21.One
#print axioms T21.One.cellV_sound
#print axioms T21.One.cellB_sound
