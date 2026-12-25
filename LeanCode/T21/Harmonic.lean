import T21.ZonalFeatures
import T21.Stationary
import Mathlib.Tactic.FinCases

/-! # Harmonic lower bounds (A02)

`Zonal.P n` is the Legendre polynomial of degree `n` with value `1` at `1`. All bounds of the proof
come from one fact: for unit vectors the matrix `P n ⟪x i, x j⟫` is positive semidefinite.
A bound with marked directions is this fact for the family that consists of the points and the marks. -/
noncomputable section
namespace T21
open Finset
open scoped RealInnerProductSpace

/-- Sum over all pairs `i < j`. -/
def pairs (f : Label → Label → ℝ) : ℝ := ∑ i, ∑ j, if i < j then f i j else 0

theorem energy_eq_pairs (Y : Config) : energy Y = pairs fun i j => ‖Y i - Y j‖⁻¹ := rfl

theorem pairs_add (f g : Label → Label → ℝ) :
    pairs (fun i j => f i j + g i j) = pairs f + pairs g := by
  simp only [pairs, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp

theorem pairs_mul (c : ℝ) (f : Label → Label → ℝ) : pairs (fun i j => c * f i j) = c * pairs f := by
  simp only [pairs, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp

theorem pairs_mono {f g : Label → Label → ℝ} (h : ∀ i j, i < j → f i j ≤ g i j) :
    pairs f ≤ pairs g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split_ifs with e
    · exact h i j e
    · exact le_rfl

theorem pairs_sum {κ : Type*} (s : Finset κ) (f : κ → Label → Label → ℝ) :
    pairs (fun i j => ∑ k ∈ s, f k i j) = ∑ k ∈ s, pairs (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairs]
  | insert a s ha ih => simp only [sum_insert ha, pairs_add, ih]

theorem sum_eq_diag_pairs (f : Label → Label → ℝ) (h : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * pairs f := by
  have e := sum_diag_cross univ f
  rw [e, pairs, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [h j i]; ring
  · simp

theorem pairs_const (c : ℝ) : pairs (fun _ _ => c) = 210 * c := by
  have e := sum_eq_diag_pairs (fun _ _ => c) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  push_cast at e
  linarith

/-- The matrix form, A02(c): positive semidefinite weights. -/
theorem zonal_psd {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} (ha : A.PosSemidef) {X : ι → V}
    (hx : ∀ i, ‖X i‖ = 1) (n : ℕ) : 0 ≤ ∑ i, ∑ j, A i j * Zonal.P n ⟪X i, X j⟫ :=
  Zonal.projection ha hx n

/-- The scalar form: arbitrary real weights at arbitrary unit vectors. -/
theorem zonal_weights {ι : Type} [Fintype ι] (w : ι → ℝ) {X : ι → V} (hx : ∀ i, ‖X i‖ = 1) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, w i * w j * Zonal.P n ⟪X i, X j⟫ := by
  have h := zonal_psd (Matrix.posSemidef_vecMulVec_self_star w) hx n
  simpa [Matrix.vecMulVec] using h

/-- Points with weight one and finitely many marks `z a` with weights `c a`. -/
theorem zonal_marks {κ : Type} [Fintype κ] {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) {z : κ → V}
    (hz : ∀ a, ‖z a‖ = 1) (c : κ → ℝ) (n : ℕ) :
    0 ≤ 21 + 2 * pairs (fun i j => Zonal.P n ⟪Y i, Y j⟫) +
      2 * ∑ i, ∑ a, c a * Zonal.P n ⟪z a, Y i⟫ + ∑ a, ∑ b, c a * c b * Zonal.P n ⟪z a, z b⟫ := by
  have h := zonal_weights (ι := Label ⊕ κ) (Sum.elim (fun _ => 1) c) (X := Sum.elim Y z)
    (by rintro (i | a) <;> simp [hy, hz]) n
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one,
    sum_add_distrib] at h
  have d := sum_eq_diag_pairs (fun i j => Zonal.P n ⟪Y i, Y j⟫)
    (fun i j => by rw [real_inner_comm])
  have e : ∑ i, Zonal.P n ⟪Y i, Y i⟫ = 21 := by
    simp [real_inner_self_eq_norm_sq, hy, Zonal.P_one]
  have s : ∑ a, ∑ i, c a * Zonal.P n ⟪z a, Y i⟫ = ∑ i, ∑ a, c a * Zonal.P n ⟪z a, Y i⟫ := sum_comm
  have t : ∑ i, ∑ a, c a * Zonal.P n ⟪Y i, z a⟫ = ∑ i, ∑ a, c a * Zonal.P n ⟪z a, Y i⟫ :=
    sum_congr rfl fun i _ => sum_congr rfl fun a _ => by rw [real_inner_comm]
  rw [d, e, s, t] at h
  linarith

/-- No marks. -/
theorem zonal_pairs {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (n : ℕ) :
    -(21 / 2) ≤ pairs (fun i j => Zonal.P n ⟪Y i, Y j⟫) := by
  have h := zonal_marks (κ := Empty) hy (z := fun a => a.elim) (fun a => a.elim) (fun a => a.elim) n
  simp only [univ_eq_empty, sum_empty, sum_const_zero, mul_zero, add_zero] at h
  linarith

theorem inner_eq_chord {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) :
    ⟪Y i, Y j⟫ = 1 - ‖Y i - Y j‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, hy i, hy j]; ring

/-- The harmonic polynomial with coefficients `h 0, …, h d`. -/
def series (d : ℕ) (h : ℕ → ℝ) (t : ℝ) : ℝ := ∑ l ∈ range (d + 1), h l * Zonal.P l t

theorem P_zero (t : ℝ) : Zonal.P 0 t = 1 := by
  have := Zonal.D_eq_top 0 t
  simpa [Zonal.P, Zonal.top] using this

/-- The scalar bound `B₂₇`. -/
theorem series_pairs {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (d : ℕ) (h : ℕ → ℝ)
    (hh : ∀ l, 1 ≤ l → l ≤ d → 0 ≤ h l) :
    210 * h 0 - 21 / 2 * ∑ l ∈ Icc 1 d, h l ≤ pairs fun i j => series d h ⟪Y i, Y j⟫ := by
  have r : range (d + 1) = insert 0 (Icc 1 d) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  have n : (0 : ℕ) ∉ Icc 1 d := by simp
  simp only [series]
  rw [pairs_sum, r, sum_insert n, mul_sum]
  have z : pairs (fun i j => h 0 * Zonal.P 0 ⟪Y i, Y j⟫) = 210 * h 0 := by
    simp only [P_zero, mul_one, pairs_const]
  rw [z, sub_eq_add_neg, ← sum_neg_distrib]
  refine add_le_add le_rfl (sum_le_sum fun l hl => ?_)
  have b := mul_le_mul_of_nonneg_left (zonal_pairs hy l) (hh l (mem_Icc.mp hl).1 (mem_Icc.mp hl).2)
  rw [pairs_mul]; linarith

end T21
