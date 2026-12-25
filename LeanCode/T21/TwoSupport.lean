import T21.TwoShift
import T21.Interface

/-! A supporting plane of least height contains three of the points. -/
noncomputable section
namespace T21.Two
open Finset
open scoped RealInnerProductSpace Topology

theorem exists_ortho {n : V} (hn : ‖n‖ = 1) (w : V) : ∃ v, Ortho n v ∧ ⟪v, w⟫ = 0 := by
  classical
  let K : Submodule ℝ V := Submodule.span ℝ (({n, w} : Finset V) : Set V)
  have k2 : Module.finrank ℝ K ≤ 2 := (finrank_span_finset_le_card _).trans card_le_two
  have k3 := K.finrank_add_finrank_orthogonal
  have d : Module.finrank ℝ V = 3 := by simp [V]
  have ne : Kᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot, d] at k3; omega
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have o : ∀ x ∈ ({n, w} : Finset V), ⟪x, v⟫ = 0 := fun x hx =>
    (Submodule.mem_orthogonal _ _).mp hv x (Submodule.subset_span hx)
  have p := norm_pos_iff.mpr v0
  refine ⟨‖v‖⁻¹ • v, ⟨hn, ?_, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']
  · rw [real_inner_smul_right, o n (by simp), mul_zero]
  · rw [real_inner_smul_left, real_inner_comm, o w (by simp), mul_zero]

theorem inner_cur (n v y : V) (t : ℝ) : ⟪cur n v t, y⟫ = Real.cos t * ⟪n, y⟫ + Real.sin t * ⟪v, y⟫ := by
  rw [cur, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem least_support {Y : Config} {h h' : ℝ} (h0 : 0 ≤ h') (lo : Cap Y h') (no : ¬ Cap Y h) :
    ∃ (n : V) (H : ℝ), ‖n‖ = 1 ∧ h' < H ∧ H ≤ h ∧ (∀ l, ⟪n, Y l⟫ ≤ H) ∧
      ∃ a : Fin 3 → Label, Function.Injective a ∧ ∀ j, ⟪n, Y (a j)⟫ = H := by
  classical
  let f : V → ℝ := fun n => univ.sup' ⟨0, mem_univ _⟩ fun i => ⟪n, Y i⟫
  have fc : Continuous f := Continuous.finset_sup'_apply _ fun i _ => continuous_id.inner continuous_const
  have le : ∀ n i, ⟪n, Y i⟫ ≤ f n := fun n i => le_sup' (fun i => ⟪n, Y i⟫) (mem_univ i)
  have lt : ∀ n x, (∀ i, ⟪n, Y i⟫ < x) → f n < x := fun n x hx => (sup'_lt_iff _).mpr fun i _ => hx i
  simp only [Cap, not_forall, not_exists, not_lt] at no
  obtain ⟨n0, hn0, up⟩ := no
  obtain ⟨n, hn, mn⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn ⟨n0, by simpa using hn0⟩ fc.continuousOn
  have n1 : ‖n‖ = 1 := by simpa using hn
  have Hh : f n ≤ h := (mn (show n0 ∈ Metric.sphere (0 : V) 1 by simpa using hn0)).trans (sup'_le _ _ fun i _ => up i)
  obtain ⟨i0, hi0⟩ := lo n n1
  have H0 : 0 < f n := h0.trans_lt (hi0.trans_le (le n i0))
  refine ⟨n, f n, n1, hi0.trans_le (le n i0), Hh, le n, ?_⟩
  let S : Finset Label := univ.filter fun i => ⟪n, Y i⟫ = f n
  by_cases c : 3 ≤ S.card
  · obtain ⟨T, hT, cT⟩ := exists_subset_card_eq c
    refine ⟨fun j => (T.equivFinOfCardEq cT).symm j, fun i j hij => ?_, fun j => ?_⟩
    · exact (T.equivFinOfCardEq cT).symm.injective (Subtype.ext hij)
    · exact (mem_filter.mp (hT ((T.equivFinOfCardEq cT).symm j).2)).2
  exfalso
  obtain ⟨b, d, hS⟩ : ∃ b d, S ⊆ {b, d} := by
    have c2 : S.card ≤ 2 := by omega
    interval_cases k : S.card
    · exact ⟨0, 0, by rw [card_eq_zero.mp k]; simp⟩
    · obtain ⟨b, hb⟩ := card_eq_one.mp k; exact ⟨b, b, by simp [hb]⟩
    · obtain ⟨b, d, -, hb⟩ := card_eq_two.mp k; exact ⟨b, d, hb.subset⟩
  obtain ⟨v, ov, sv, sd⟩ : ∃ v, Ortho n v ∧ ⟪v, Y b⟫ ≤ 0 ∧ ⟪v, Y d⟫ ≤ 0 := by
    obtain ⟨v, ov, z⟩ := exists_ortho n1 (Y b - Y d)
    rw [inner_sub_right, sub_eq_zero] at z
    rcases le_total ⟪v, Y b⟫ 0 with g | g
    · exact ⟨v, ov, g, z ▸ g⟩
    · exact ⟨-v, ⟨n1, by rw [norm_neg, ov.he], by rw [inner_neg_right, ov.hxe, neg_zero]⟩, by simpa using g, by simpa [← z] using g⟩
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ⟪n, Y i⟫ < f n → ⟪cur n v t, Y i⟫ < f n := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases q : ⟪n, Y i⟫ < f n
    · have ct : Continuous fun t => ⟪cur n v t, Y i⟫ := (cur_contDiff 0 n v).continuous.inner continuous_const
      have e0 : ⟪cur n v 0, Y i⟫ = ⟪n, Y i⟫ := by simp [cur]
      exact (ct.continuousAt.eventually_lt continuousAt_const (by rw [e0]; exact q)).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h q
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp ev
  let t := min (ε / 2) 1
  have t0 : 0 < t := lt_min (half_pos ε0) one_pos
  have t1 : t ≤ 1 := min_le_right _ _
  have tε : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos t0]; exact (min_le_left _ _).trans_lt (half_lt_self ε0)
  have pi := Real.pi_gt_three
  have cs : Real.cos t < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) t0; rwa [Real.cos_zero] at this
  have sn : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have small : f (cur n v t) < f n := by
    refine lt _ _ fun i => ?_
    rcases (le n i).lt_or_eq with q | q
    · exact hε tε i q
    · have : i ∈ ({b, d} : Finset Label) := hS (mem_filter.mpr ⟨mem_univ _, q⟩)
      have w : ⟪v, Y i⟫ ≤ 0 := by
        rcases mem_insert.mp this with r | r
        · rw [r]; exact sv
        · rw [mem_singleton.mp r]; exact sd
      rw [inner_cur, q]
      nlinarith [mul_nonneg sn.le (neg_nonneg.mpr w), mul_pos H0 (sub_pos.mpr cs)]
  exact absurd (mn (show cur n v t ∈ Metric.sphere (0 : V) 1 by simpa using ov.cur t)) (not_le.mpr small)

end T21.Two
