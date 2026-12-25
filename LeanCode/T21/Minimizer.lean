import T21.Model
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid

/-!
# Compactness and congruence of 21-point configurations

We adapt the compact restriction from Lean4CAP's N11.Analytic.Exist
and the ordered pair argument from N14.Analytic.Invariance to the
norm and linear isometries in the showcase.
-/

namespace T21


def minimizes (Y : Config) : Prop := admissible Y ∧ ∀ Z, admissible Z → energy Y ≤ energy Z

noncomputable section
open Finset

private def part (Y : Config) (i j : Fin 21) : ℝ :=
  if i < j then ‖Y i - Y j‖⁻¹ else 0

private theorem part_nonneg (Y : Config) (i j : Fin 21) : 0 ≤ part Y i j :=
  if h : i < j then
    (inv_nonneg.mpr (norm_nonneg (Y i - Y j))).trans_eq (if_pos h).symm
  else (if_neg h).symm.le

private theorem term_le_energy (Y : Config) {i j : Fin 21} (h : i < j) :
    ‖Y i - Y j‖⁻¹ ≤ energy Y :=
  calc
    _ = part Y i j := (if_pos h).symm
    _ ≤ ∑ k, part Y i k :=
      single_le_sum (f := part Y i) (fun k _ => part_nonneg Y i k) (mem_univ j)
    _ ≤ energy Y :=
      single_le_sum (f := fun a => ∑ b, part Y a b)
        (fun a _ => sum_nonneg fun b _ => part_nonneg Y a b) (mem_univ i)

/-- A single pair contributes at most the full energy. -/
theorem pair_le_energy (Y : Config) {i j : Fin 21} (hij : i ≠ j) :
    ‖Y i - Y j‖⁻¹ ≤ energy Y :=
  (lt_or_gt_of_ne hij).elim (term_le_energy Y) fun h =>
    (congrArg Inv.inv (norm_sub_rev (Y i) (Y j))).trans_le (term_le_energy Y h)

theorem energy_pos {Y : Config} (hy : admissible Y) : 0 < energy Y :=
  let h01 : (0 : Fin 21) ≠ 1 := by decide
  (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne h01)))).trans_le
    (pair_le_energy Y h01)

/-- An upper bound on energy keeps distinct labels a positive distance apart. -/
theorem separation_of_energy_le {Y : Config} {B : ℝ} (hy : admissible Y)
    (hb : energy Y ≤ B) {i j : Fin 21} (hij : i ≠ j) : B⁻¹ ≤ ‖Y i - Y j‖ :=
  inv_le_of_inv_le₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))
    ((pair_le_energy Y hij).trans hb)

private def separated (d : ℝ) : Set Config :=
  (Set.pi Set.univ fun _ : Fin 21 => Metric.sphere (0 : V) 1) ∩
    ⋂ i : Fin 21, ⋂ j : Fin 21, ⋂ (_ : i ≠ j), {Y : Config | d ≤ ‖Y i - Y j‖}

private theorem compact_separated (d : ℝ) : IsCompact (separated d) :=
  IsCompact.inter_right (isCompact_univ_pi fun _ => isCompact_sphere (0 : V) 1)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).sub (continuous_apply j)).norm)

private theorem mem_separated {Y : Config} {d : ℝ} :
    Y ∈ separated d ↔ (∀ i, ‖Y i‖ = 1) ∧ ∀ i j, i ≠ j → d ≤ ‖Y i - Y j‖ := by
  simp [separated, Set.mem_pi]

private theorem separated_of_le {Y : Config} {B : ℝ} (hy : admissible Y)
    (hb : energy Y ≤ B) : Y ∈ separated B⁻¹ :=
  mem_separated.mpr ⟨hy.2, fun _ _ => separation_of_energy_le hy hb⟩

private theorem admissible_of_separated {Y : Config} {d : ℝ} (hd : 0 < d)
    (hy : Y ∈ separated d) : admissible Y :=
  let ⟨hs, hdist⟩ := mem_separated.mp hy
  ⟨fun i j e => Classical.byContradiction fun hij =>
    (sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (hdist i j hij)))) e, hs⟩

/-- Distinctness ensures that none of the terms selected by `i < j`
have a zero denominator, where real inversion would be discontinuous. -/
theorem continuousOn_energy {K : Set Config} (hk : ∀ Y ∈ K, admissible Y) :
    ContinuousOn energy K :=
  continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ =>
      if hij : i < j then
        let hc : Continuous (fun Y : Config => ‖Y i - Y j‖) :=
          ((continuous_apply i).sub (continuous_apply j)).norm
        (hc.continuousOn.inv₀ (fun Y h =>
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hk Y h).1.ne hij.ne)))).congr
          (fun _ _ => if_pos hij)
      else
        (continuousOn_const (c := (0 : ℝ))).congr (fun _ _ => if_neg hij)

/-- An admissible trial configuration suffices for existence of a global minimum. -/
theorem exists_minimizer (Y : Config) (hy : admissible Y) : ∃ Z, minimizes Z :=
  let k := separated (energy Y)⁻¹
  let hY : Y ∈ k := separated_of_le hy le_rfl
  let ha : ∀ Z ∈ k, admissible Z := fun _ => admissible_of_separated (inv_pos.mpr (energy_pos hy))
  let ⟨Z, hz, hmin⟩ := (compact_separated _).exists_isMinOn ⟨Y, hY⟩ (continuousOn_energy ha)
  let hm := isMinOn_iff.mp hmin
  ⟨Z, ha Z hz, fun W hw => (le_total (energy W) (energy Y)).elim
    (fun h => hm W (separated_of_le hw h))
    (fun h => (hm Y hY).trans h)⟩

/-- A congruence preserves the domain of the minimum problem. -/
theorem admissible_congruent {Y Z : Config} (h : Congruent Y Z) (hz : admissible Z) :
    admissible Y :=
  let ⟨g, σ, e⟩ := h
  ⟨fun i j eq => σ.injective (hz.1 (g.injective ((e i).symm.trans (eq.trans (e j))))),
    fun i => (congrArg norm (e i)).trans ((g.norm_map _).trans (hz.2 _))⟩

private theorem parts (Y : Config) (i j : Fin 21) :
    part Y i j + part Y j i = ‖Y i - Y j‖⁻¹ :=
  (lt_trichotomy i j).elim
    (fun h => by simp [part, h, h.not_gt])
    (fun h => h.elim (fun e => by simp [part, e])
      (fun h => by simp [part, h, h.not_gt, norm_sub_rev (Y j) (Y i)]))

/-- Summing over all ordered pairs counts each pair twice and adds zero
on the diagonal, since real inversion at zero is zero in Lean. -/
theorem twice_energy (Y : Config) :
    2 * energy Y = ∑ i, ∑ j, ‖Y i - Y j‖⁻¹ :=
  calc
    _ = energy Y + energy Y := two_mul _
    _ = (∑ i, ∑ j, part Y i j) + ∑ i, ∑ j, part Y j i :=
      congrArg (energy Y + ·) (Finset.sum_comm (f := part Y))
    _ = ∑ i, ∑ j, (part Y i j + part Y j i) := by simp only [sum_add_distrib]
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => parts Y i j

/-- A simultaneous relabelling and linear isometry preserves the pair energy. -/
theorem energy_congruent {Y Z : Config} (h : Congruent Y Z) : energy Y = energy Z :=
  let ⟨g, σ, e⟩ := h
  mul_left_cancel₀ (two_ne_zero (α := ℝ)) <| calc
    2 * energy Y = ∑ i, ∑ j, ‖Y i - Y j‖⁻¹ := twice_energy Y
    _ = ∑ i, ∑ j, ‖Z (σ i) - Z (σ j)‖⁻¹ :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [e i, e j, ← map_sub, g.norm_map]
    _ = ∑ i, ∑ j, ‖Z (σ i) - Z j‖⁻¹ :=
      sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => ‖Z (σ i) - Z j‖⁻¹)
    _ = ∑ i, ∑ j, ‖Z i - Z j‖⁻¹ := Equiv.sum_comp σ (fun i => ∑ j, ‖Z i - Z j‖⁻¹)
    _ = 2 * energy Z := (twice_energy Z).symm


end
end T21
