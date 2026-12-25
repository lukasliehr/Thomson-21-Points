import T21.Minimizer
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace T21

open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

/-! ## First variation of the Coulomb energy

The diagonal of each ordered sum contributes the constant zero.
The velocity of each row is tangent to the unit sphere.
-/

/-- The tangential contribution of the second point at the first. -/
def forceTerm (x y : V) : V :=
  (‖x - y‖⁻¹)^3 • (y - ⟪x, y⟫ • x)

def rowForce (Y : Config) (i : Fin 21) : V :=
  ∑ j, forceTerm (Y i) (Y j)

def stationary (Y : Config) : Prop :=
  ∀ i, ∑ j, (‖Y i - Y j‖⁻¹)^3 • (Y j - ⟪Y i, Y j⟫ • Y i) = (0 : V)

theorem rowForce_tangent {Y : Config} (hy : admissible Y) (i : Fin 21) :
    ⟪Y i, rowForce Y i⟫ = 0 := by
  simp [rowForce, forceTerm, inner_sum, inner_sub_right, real_inner_smul_right, hy.2]

private theorem deriv_inv_norm {f : ℝ → V} {v : V} {s : ℝ}
    (h : HasDerivAt f v s) (hn : f s ≠ 0) :
    HasDerivAt (fun t => ‖f t‖⁻¹) (-(‖f s‖⁻¹)^3 * ⟪f s, v⟫) s :=
  let h0 := norm_ne_zero_iff.mpr hn
  let h1 : HasDerivAt (fun t => ‖f t‖) (2 * ⟪f s, v⟫ / (2 * ‖f s‖)) s := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using (h.norm_sq.sqrt (pow_ne_zero 2 h0))
  (h1.fun_inv h0).congr_deriv (by ring)

private theorem forceTerm_velocity {x y v w : V} (hx : ⟪x, v⟫ = 0) (hy : ⟪y, w⟫ = 0) :
    -(‖x - y‖⁻¹)^3 * ⟪x - y, v - w⟫ =
      ⟪forceTerm x y, v⟫ + ⟪forceTerm y x, w⟫ := by
  simp only [forceTerm, real_inner_smul_left, inner_sub_left, inner_sub_right,
    hx, hy, norm_sub_rev y x]
  ring

private theorem deriv_pair {Z : ℝ → Config} {s : ℝ} {D : Config}
    (hy : admissible (Z s)) (hd : ∀ i, HasDerivAt (fun t => Z t i) (D i) s)
    (ht : ∀ i, ⟪Z s i, D i⟫ = 0) (i j : Fin 21) :
    HasDerivAt (fun t => ‖Z t i - Z t j‖⁻¹)
      (⟪forceTerm (Z s i) (Z s j), D i⟫ + ⟪forceTerm (Z s j) (Z s i), D j⟫) s :=
  if h : i = j then
    by simpa [h, forceTerm] using hasDerivAt_const s (0 : ℝ)
  else
    (deriv_inv_norm ((hd i).sub (hd j)) (sub_ne_zero.mpr (hy.1.ne h))).congr_deriv
      (forceTerm_velocity (ht i) (ht j))

private theorem sum_add_flip (f : Fin 21 → Fin 21 → ℝ) :
    ∑ i, ∑ j, (f i j + f j i) = 2 * ∑ i, ∑ j, f i j :=
  calc
    _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by simp only [sum_add_distrib]
    _ = _ := (congrArg ((∑ i, ∑ j, f i j) + ·) (sum_comm (f := f)).symm).trans (two_mul _).symm

/-- Differentiate a curve of configurations with tangent velocities at `s`. -/
theorem hasDerivAt_energy {Z : ℝ → Config} {s : ℝ} {D : Config}
    (hy : admissible (Z s)) (hd : ∀ i, HasDerivAt (fun t => Z t i) (D i) s)
    (ht : ∀ i, ⟪Z s i, D i⟫ = 0) :
    HasDerivAt (fun t => energy (Z t)) (∑ i, ⟪rowForce (Z s) i, D i⟫) s :=
  let f := fun i j => ⟪forceTerm (Z s i) (Z s j), D i⟫
  let h₂ : HasDerivAt (fun t => ∑ i, ∑ j, ‖Z t i - Z t j‖⁻¹)
      (∑ i, ∑ j, (f i j + f j i)) s :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => deriv_pair hy hd ht i j
  let h := (h₂.congr_deriv (sum_add_flip f)).const_mul (2 : ℝ)⁻¹
  by simpa only [← twice_energy, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_mul,
    rowForce, sum_inner, f] using h

/-! ## Stationarity of a minimizer

Vary every row at once. The choice of velocity equal to the projected
force makes the first variation a sum of nonnegative squared norms.
-/

private def vary (Y D : Config) (t : ℝ) (i : Fin 21) : V :=
  ‖Y i + t • D i‖⁻¹ • (Y i + t • D i)

private theorem vary_zero {Y : Config} (hy : admissible Y) (D : Config) :
    vary Y D 0 = Y :=
  funext fun i => by simp [vary, hy.2]

private theorem deriv_line (x v : V) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

private theorem line_ne {Y : Config} (hy : admissible Y) (D : Config) (i : Fin 21) :
    Y i + (0 : ℝ) • D i ≠ 0 := by
  simp [← norm_ne_zero_iff, hy.2]

private theorem deriv_vary {Y D : Config} (hy : admissible Y)
    (ht : ∀ i, ⟪Y i, D i⟫ = 0) (i : Fin 21) :
    HasDerivAt (fun t => vary Y D t i) (D i) 0 :=
  let h := deriv_line (Y i) (D i)
  by simpa [vary, ht, hy.2] using (deriv_inv_norm h (line_ne hy D i)).fun_smul h

private theorem vary_norm {Y : Config} (hy : admissible Y) (D : Config) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ‖vary Y D t i‖ = 1 :=
  eventually_all.mpr fun i =>
    ((deriv_line (Y i) (D i)).continuousAt.eventually_ne (line_ne hy D i)).mono
      (fun _ h => norm_smul_inv_norm (𝕜 := ℝ) h)

private theorem admissible_vary {Y D : Config} (hy : admissible Y)
    (ht : ∀ i, ⟪Y i, D i⟫ = 0) : ∀ᶠ t in 𝓝 (0 : ℝ), admissible (vary Y D t) :=
  let hc := fun i => (deriv_vary hy ht i).continuousAt
  let hi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → vary Y D t i - vary Y D t j ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h =>
      ((hc i).sub (hc j)).eventually_ne (by
        simpa only [Pi.sub_apply, vary_zero hy] using sub_ne_zero.mpr (hy.1.ne h))
  (hi.and (vary_norm hy D)).mono fun _ h =>
    ⟨fun i j e => Classical.byContradiction fun hij => h.1 i j hij (sub_eq_zero.mpr e), h.2⟩

/-- Every global minimizer satisfies all 21 vector force equations. -/
theorem stationary_of_minimizes {Y : Config} (h : minimizes Y) : stationary Y :=
  let D := rowForce Y
  let ht : ∀ i, ⟪Y i, D i⟫ = 0 := rowForce_tangent h.1
  let h₀ := vary_zero h.1 D
  let hm : IsLocalMin (fun t => energy (vary Y D t)) 0 :=
    (admissible_vary h.1 ht).mono fun _ hv => (congrArg energy h₀).trans_le (h.2 _ hv)
  let hd := hasDerivAt_energy (Z := vary Y D) (s := 0) (D := D)
    (h₀.symm ▸ h.1) (deriv_vary h.1 ht) (by simpa only [h₀] using ht)
  let hz : ∑ i, ⟪D i, D i⟫ = 0 := by
    simpa only [h₀, D] using hm.hasDerivAt_eq_zero hd
  fun i => inner_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).mp hz i (mem_univ i))

/-! ## Directed forces and their pair and triple terms -/

/-- Project the force at root `i` against an arbitrary test vector. -/
theorem stationary_projection {Y : Config} (h : stationary Y) (i : Fin 21) (v : V) :
    ∑ k, (‖Y i - Y k‖⁻¹)^3 * (⟪v, Y k⟫ - ⟪Y i, Y k⟫ * ⟪v, Y i⟫) = 0 := by
  simpa only [inner_sum, real_inner_smul_right, inner_sub_right, inner_zero_right]
    using congrArg (fun z : V => ⟪v, z⟫) (h i)

/-- The real tangent product at the root appears in every mixed force term. -/
def tangentProduct (Y : Config) (i j k : Fin 21) : ℝ :=
  ⟪Y j, Y k⟫ - ⟪Y i, Y j⟫ * ⟪Y i, Y k⟫

theorem tangentProduct_comm (Y : Config) (i j k : Fin 21) :
    tangentProduct Y i k j = tangentProduct Y i j k := by
  simp only [tangentProduct, real_inner_comm (Y j) (Y k), mul_comm (⟪Y i, Y k⟫) (⟪Y i, Y j⟫)]

/-- A stationary tuple has zero directed force for every ordered pair
of a root and a marked point. The self-term at the root vanishes. -/
theorem directed_force {Y : Config} (h : stationary Y) (i j : Fin 21) :
    ∑ k ∈ univ.erase i, (‖Y i - Y k‖⁻¹)^3 * tangentProduct Y i j k = 0 :=
  let f := fun k => (‖Y i - Y k‖⁻¹)^3 * tangentProduct Y i j k
  calc
    _ = ∑ k, f k := by simp [f]
    _ = 0 := by
      simpa only [f, tangentProduct, real_inner_comm (Y i) (Y j),
        mul_comm (⟪Y i, _⟫) (⟪Y i, Y j⟫)] using stationary_projection h i (Y j)

private theorem force_diag_aux (d t : ℝ) (hd : d ≠ 0) (hs : d^2 = 1 - 2 * t + 1) :
    (d⁻¹)^3 * (1 - t * t) = (1 + t) * d⁻¹ / 2 := by
  field_simp
  rw [hs]
  ring

/-- The coincident pair in the force contraction reduces to a two-point term. -/
theorem force_diag {Y : Config} (hy : admissible Y) {i j : Fin 21} (h : i ≠ j) :
    (‖Y i - Y j‖⁻¹)^3 * tangentProduct Y i j j =
      (1 + ⟪Y i, Y j⟫) * ‖Y i - Y j‖⁻¹ / 2 :=
  let hs : ‖Y i - Y j‖^2 = 1 - 2 * ⟪Y i, Y j⟫ + 1 := by
    simp [norm_sub_sq_real, hy.2]
  by simpa [tangentProduct, hy.2] using
    force_diag_aux _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy.1.ne h))) hs

private theorem split_term (f : Fin 21 → Fin 21 → ℝ) (j k : Fin 21) :
    f j k = (if j = k then f j j else 0) +
      ((if j < k then f j k else 0) + (if k < j then f j k else 0)) :=
  (lt_trichotomy j k).elim (fun h => by simp [h, h.ne, h.not_gt])
    (fun h => h.elim (fun e => by simp [e]) (fun h => by simp [h, h.ne', h.not_gt]))

/-- Regroup a directed sum into diagonal and unordered terms. -/
theorem sum_diag_cross (s : Finset (Fin 21)) (f : Fin 21 → Fin 21 → ℝ) :
    ∑ j ∈ s, ∑ k ∈ s, f j k =
      (∑ j ∈ s, f j j) + ∑ j ∈ s, ∑ k ∈ s, if j < k then f j k + f k j else 0 :=
  let d : (∑ j ∈ s, ∑ k ∈ s, if j = k then f j j else 0) = ∑ j ∈ s, f j j :=
    sum_congr rfl fun j hj => by simp [hj]
  let swap := sum_comm (s := s) (t := s) (f := fun j k => if k < j then f j k else 0)
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s, ((if j = k then f j j else 0) +
          ((if j < k then f j k else 0) + (if k < j then f j k else 0))) :=
      sum_congr rfl fun j _ => sum_congr rfl fun k _ => split_term f j k
    _ = _ := by simp only [ite_add_zero, sum_add_distrib, d, swap]

/-- The multiplier may depend arbitrarily on the directed label.
Summing the zero force projections leaves one contribution per marked pair
and one mixed term per triple at this root. -/
theorem stationary_weighted {Y : Config} (hy : admissible Y) (h : stationary Y)
    (i : Fin 21) (w : Fin 21 → ℝ) :
    (∑ j ∈ univ.erase i, w j * ((1 + ⟪Y i, Y j⟫) * ‖Y i - Y j‖⁻¹ / 2)) +
      (∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, if j < k then
        tangentProduct Y i j k *
          (w j * (‖Y i - Y k‖⁻¹)^3 + w k * (‖Y i - Y j‖⁻¹)^3) else 0) = 0 :=
  let f := fun j k => w j * ((‖Y i - Y k‖⁻¹)^3 * tangentProduct Y i j k)
  let d : ∀ j ∈ univ.erase i, f j j = w j * ((1 + ⟪Y i, Y j⟫) * ‖Y i - Y j‖⁻¹ / 2) :=
    fun j hj => congrArg (w j * ·) (force_diag hy (ne_of_mem_erase hj).symm)
  let m : ∀ j k, f j k + f k j = tangentProduct Y i j k *
        (w j * (‖Y i - Y k‖⁻¹)^3 + w k * (‖Y i - Y j‖⁻¹)^3) :=
    fun j k => by
      simp only [f, tangentProduct_comm Y i j k, mul_add, mul_comm, mul_left_comm]
  let z : ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, f j k = 0 :=
    sum_eq_zero fun j _ => by simp only [f, ← mul_sum, directed_force h, mul_zero]
  let ez := (sum_diag_cross _ _).symm.trans z
  by simpa only [sum_congr (s₁ := univ.erase i) rfl d, m] using ez


end
end T21
