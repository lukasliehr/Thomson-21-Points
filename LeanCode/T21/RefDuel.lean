import T21.RefForce

/-! The comparison of a stationary configuration with a table of unit vectors, from two facts about the coefficients of the pair
polynomials: a scalar inequality for every pair (`SlotOK`) and positivity of the sum of the polynomials with a penalty for three soft
directions, for aligned displacements (`PosOK`). The table need not be stationary: the work of its forces is part of the result. -/

namespace T21.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The polynomial of a pair in `p = ⟪xᵢ - xⱼ, dᵢ - dⱼ⟫`, `q = |dᵢ - dⱼ|²`, `L = |dᵢ + dⱼ|² / 2`, with the coefficients of
`q, p², pq, p³, q², p²q, p⁴, L, Lp, Lq, Lp²`. -/
def pol (b : Fin 11 → ℝ) (p q L : ℝ) : ℝ :=
  q * (b 0 + b 2 * p + b 4 * q + b 5 * p ^ 2) + p ^ 2 * (b 1 + b 3 * p + b 6 * p ^ 2) +
    L * (b 7 + b 8 * p + b 9 * q + b 10 * p ^ 2)

/-- The term of a pair in the force identity, for the distances `s` in the reference and `r` in the configuration. -/
def truth (γ s r p q L : ℝ) : ℝ :=
  (1 + 2 * γ) * (r⁻¹ - s⁻¹) + (1 + γ) * (s⁻¹ ^ 3 * (s ^ 2 / 4 * (L + q / 2) + p)) -
    γ * (r⁻¹ ^ 3 * (r ^ 2 / 4 * (L + q / 2) - (p + q)))

/-- The scalar inequality of a pair. -/
def SlotOK (γ R2 : ℝ) (b : Fin 11 → ℝ) (s lo hi : ℝ) : Prop :=
  ∀ r q L : ℝ, lo ≤ r → r ≤ hi → (r - s) ^ 2 ≤ q → 0 ≤ L → L + q / 2 ≤ R2 →
    pol b ((r ^ 2 - s ^ 2 - q) / 2) q L ≤ truth γ s r ((r ^ 2 - s ^ 2 - q) / 2) q L

/-- The sum of the pair polynomials at a displacement. -/
def polSum (X : Config) (w : Fin 21 → Fin 21 → Fin 11 → ℝ) (d : Config) : ℝ :=
  pairSum fun i j => pol (w i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)

/-- The square sum of the products of a displacement with three soft vectors. -/
def soft (S : Fin 3 → Config) (d : Config) : ℝ := ∑ a, (∑ i, ⟪S a i, d i⟫) ^ 2

/-- The sum of the pair polynomials is at least `lam |d|²` up to the penalty. -/
def PosOK (X : Config) (S : Fin 3 → Config) (pen lam : ℝ) (w : Fin 21 → Fin 21 → Fin 11 → ℝ) (R2 : ℝ) (hi : Fin 21 → Fin 21 → ℝ) : Prop :=
  ∀ d : Config, (∀ i, ‖X i + d i‖ = 1) → Gauge X d → mass d ≤ R2 →
    (∀ i j, i < j → ‖X i - X j + (d i - d j)‖ ≤ hi i j) → lam * mass d ≤ polSum X w d + pen * soft S d

/-- **The comparison** of a stationary configuration `Y` with a table `X`. -/
theorem table_compare {X Y : Config} (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (g : Gauge X (Y - X)) {γ R2 lam pen : ℝ} (hR : mass (Y - X) ≤ R2) {S : Fin 3 → Config}
    (w : Fin 21 → Fin 21 → Fin 11 → ℝ) {lo hi : Fin 21 → Fin 21 → ℝ}
    (slots : ∀ i j, i < j → lo i j ≤ chord Y i j ∧ chord Y i j ≤ hi i j ∧ SlotOK γ R2 (w i j) (chord X i j) (lo i j) (hi i j))
    (pos : PosOK X S pen lam w R2 hi) :
    lam * mass (Y - X) ≤ (1 + 2 * γ) * (energy Y - energy X) + pen * soft S (Y - X) - (1 + γ) * ∑ i, ⟪force X i, (Y - X) i⟫ := by
  have P := pos (Y - X) (fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact hY i) g hR fun i j hij => by
    have h := (slots i j hij).2.1
    rwa [chord, show Y i - Y j = X i - X j + ((Y - X) i - (Y - X) j) by simp only [Pi.sub_apply]; abel] at h
  have id := force_table hX hY sy γ
  set d := Y - X with hd
  have low : polSum X w d ≤ (1 + 2 * γ) * (energy Y - energy X) - (1 + γ) * ∑ i, ⟪force X i, d i⟫ := by
    rw [id, add_sub_cancel_right]
    refine pairSum_le fun i j hij => ?_
    obtain ⟨h1, h2, sl⟩ := slots i j hij
    have vy : Y i - Y j = (X i - X j) + (d i - d j) := by rw [hd]; simp only [Pi.sub_apply]; abel
    have two : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ mass d := by
      rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have par : ‖d i - d j‖ ^ 2 ≤ 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ (d i) (d j)
      nlinarith [mul_self_nonneg ‖d i + d j‖]
    have e : ‖Y i - Y j‖ ^ 2 = ‖X i - X j‖ ^ 2 + 2 * ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, norm_add_sq_real]
    have tri : (‖Y i - Y j‖ - ‖X i - X j‖) ^ 2 ≤ ‖d i - d j‖ ^ 2 := by
      have t := abs_norm_sub_norm_le (Y i - Y j) (X i - X j)
      rw [vy, add_sub_cancel_left, ← vy] at t
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) t 2
    have B := sl ‖Y i - Y j‖ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) h1 h2 tri
      (by linarith) (by linarith)
    have ep : (‖Y i - Y j‖ ^ 2 - chord X i j ^ 2 - ‖d i - d j‖ ^ 2) / 2 = ⟪X i - X j, d i - d j⟫ := by
      rw [e, chord]; ring
    rw [ep] at B
    refine B.trans (le_of_eq ?_)
    have ip : ⟪Y i - Y j, d i - d j⟫ = ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, inner_add_left, real_inner_self_eq_norm_sq]
    rw [ip, truth, chord, sub_add_cancel]
  linarith

/-! ### Relabelling and orthogonal maps -/

theorem pairSum_two {f : Fin 21 → Fin 21 → ℝ} (hf : ∀ i j, f i j = f j i) :
    2 * pairSum f = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  have a : pairSum f = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [pairSum, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf]
  rw [two_mul]
  nth_rewrite 2 [a]
  rw [pairSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

theorem pairSum_perm {f : Fin 21 → Fin 21 → ℝ} (hf : ∀ i j, f i j = f j i) (σ : Equiv.Perm (Fin 21)) :
    pairSum (fun i j => f (σ i) (σ j)) = pairSum f := by
  have a := pairSum_two hf
  have b := pairSum_two (f := fun i j => f (σ i) (σ j)) fun i j => hf _ _
  have c : (∑ i, ∑ j, if i ≠ j then f (σ i) (σ j) else 0) = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, if i ≠ j then f i j else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then f (σ i) j else 0)]
    exact sum_congr rfl fun j _ => by simp only [ne_eq, σ.injective.eq_iff]
  linarith

theorem energy_perm (Y : Config) (σ : Equiv.Perm (Fin 21)) : energy (Y ∘ σ) = energy Y :=
  pairSum_perm (f := fun i j => (‖Y i - Y j‖)⁻¹) (fun i j => by rw [norm_sub_rev]) σ

theorem gram_perm (X Y : Config) (σ : Equiv.Perm (Fin 21)) : gram (X ∘ σ) (Y ∘ σ) = gram X Y :=
  pairSum_perm (f := fun i j => (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2)
    (fun i j => by rw [real_inner_comm, real_inner_comm (X j)]) σ

theorem stationary_perm {Y : Config} (h : stationary Y) (σ : Equiv.Perm (Fin 21)) : stationary (Y ∘ σ) := fun i =>
  (Equiv.sum_comp σ fun j => (‖Y (σ i) - Y j‖⁻¹) ^ 3 • (Y j - ⟪Y (σ i), Y j⟫ • Y (σ i))).trans (h (σ i))

theorem stationary_map {Y : Config} (h : stationary Y) (Q : V ≃ₗᵢ[ℝ] V) : stationary (Q ∘ Y) := fun i => by
  have e := congrArg Q (h i)
  rw [map_sum, map_zero] at e
  rw [← e]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_smul, map_sub, Q.inner_map_map, ← Q.norm_map (Y i - Y j)]

theorem chord_map (Y : Config) (Q : V ≃ₗᵢ[ℝ] V) (i j : Fin 21) : chord (Q ∘ Y) i j = chord Y i j := by
  simp only [chord, Function.comp_apply, ← map_sub, Q.norm_map]

theorem energy_map (Y : Config) (Q : V ≃ₗᵢ[ℝ] V) : energy (Q ∘ Y) = energy Y :=
  pairSum_congr fun i j _ => congrArg _ (chord_map Y Q i j)

end
end T21.Ref
