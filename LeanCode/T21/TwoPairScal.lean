import T21.TwoPairMain

/-! The scalar inequality of a pair certificate, and the exclusion of the pair. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

theorem costRow_value (r : PairRow) (g : GramRow) (z x y : ℝ) : costRow (at' z) r g x y =
    r.rho * ∑ k ∈ range 4, ∑ j ∈ range 4, (r.a k * y + r.b k * x) * (r.a j * y + r.b j * x) * ev (g.get k j) z := by
  simp only [costRow, at', sum_range_succ, range_zero, sum_empty, zero_add, PairRow.a, PairRow.b, GramRow.get]
  push_cast
  ring

theorem costO_value (z x y : ℝ) (g0 : GramRow) (rs : List PairRow) (gs : List GramRow) (h : rs.length = gs.length) :
    costO (at' z) x y rs gs = ∑ i ∈ range rs.length, costRow (at' z) (rs.getD i row0) (gs.getD i g0) x y := by
  induction rs generalizing gs with
  | nil => simp [costO, at']
  | cons r rs ih =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      rw [List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih gs (by simpa using h), add_comm]
      rfl

theorem kapO_value (z x y : ℝ) (k : List ℤ) :
    kapO (at' z) x y k = ∑ m ∈ range 5, bw x y m * k.getD m 0 := by
  simp only [kapO, at', sum_range_succ, range_zero, sum_empty, zero_add, bw]
  push_cast
  ring

theorem sumP_eq (l : List PairRow) : sumP l = sumI (l.map PairRow.p) := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [sumP, List.map_cons, sumI, ih]

theorem pv_sum (D : PairData) (hD : D.rows.length = 15) :
    ∑ l ∈ range (15 + 1), pv D l = (D.p0 + sumP D.rows) / D.S := by
  have a := sumI_eq (D.p0 :: D.rows.map PairRow.p)
  rw [List.length_cons, List.length_map, hD] at a
  rw [sumP_eq, ← Int.cast_add, show D.p0 + sumI (D.rows.map PairRow.p) = sumI (D.p0 :: D.rows.map PairRow.p) from rfl,
    a, sum_div]
  rfl

theorem cost_value (D : PairData) (hD : D.rows.length = 15) (hS : 0 < D.S) (hR : 0 < D.R) (hL : D.a < D.b) {t θ : ℝ}
    (hc : Real.cos θ = t) : costO (at' t) (xa D t) (xb D t) D.rows gramTab =
      D.R * (D.S * (D.b - D.a)) ^ 2 * 2097152 * ∑ l ∈ Icc 1 15, rhv D l *
        ∑ k ∈ range 4, ∑ j ∈ range 4, shv D t l k * shv D t l j * gram l (leg.getD l []) θ k j := by
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have R0 : (0 : ℝ) < D.R := Int.cast_pos.mpr hR
  have L0 : (0 : ℝ) < D.b - D.a := by have : (D.a : ℝ) < D.b := Int.cast_lt.mpr hL; linarith
  rw [costO_value _ _ _ ⟨[], [], [], [], [], [], [], [], [], []⟩ _ _ (by rw [hD, gramTab_length]), hD, sum_Icc_shift, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [costRow_value, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [gramTab_sound i hi _ k j (mem_range.mp hk) (mem_range.mp hj) hc]
  simp only [shv, rhv, rowAt, Nat.add_sub_cancel]
  field_simp

/-- The scalar part. -/
theorem pairScal_sound {X H : ℤ} {n : ℕ} {D : PairData} {cuts : List ℤ} (h : pairScal X H n D cuts = true) :
    0 < D.S ∧ 0 < D.R ∧ 0 < D.Dt ∧ D.a < D.b ∧ 0 < D.mu ∧ 0 < D.E ∧ D.rows.length = 15 ∧
    (∀ l ∈ Icc 1 15, 0 ≤ pv D l ∧ (1 ≤ pv D l * rhv D l ∨ ∀ t, ∀ k, shv D t l k = 0)) ∧
    ∀ t θ : ℝ, 0 ≤ xa D t → 0 ≤ xb D t → Real.cos θ = t → -1 ≤ 2 * fcv D t ∧
      U < (1 + fcv D t * (1 + t)) * ((D.mu / D.E : ℝ)⁻¹ + (t - 1 + (D.mu / D.E) ^ 2 / 2) / (D.mu / D.E) ^ 3) +
        19 / 2 * (19 * pv D 0 - ∑ l ∈ range (15 + 1), pv D l) -
        1 / 2 * (∑ l ∈ Icc 1 15, rhv D l *
          ∑ k ∈ range 4, ∑ j ∈ range 4, shv D t l k * shv D t l j * gram l (leg.getD l []) θ k j) -
        19 * kpv D t := by
  simp only [pairScal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hX, hS, hR, hT, hL, hm, hE, hcA, hcB, hD, hr, hq, hl⟩ := h
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have R0 : (0 : ℝ) < D.R := Int.cast_pos.mpr hR
  have T0 : (0 : ℝ) < D.Dt := Int.cast_pos.mpr hT
  have m0 : (0 : ℝ) < D.mu := Int.cast_pos.mpr hm
  have E0 : (0 : ℝ) < D.E := Int.cast_pos.mpr hE
  have L0 : (0 : ℝ) < D.b - D.a := by have : (D.a : ℝ) < D.b := Int.cast_lt.mpr hL; linarith
  refine ⟨hS, hR, hT, hL, hm, hE, hD, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by have := (mem_Icc.mp hl).1; omega⟩
    have hi : i < D.rows.length := by have := (mem_Icc.mp hl).2; omega
    have pe : pv D (i + 1) = ((rowAt D (i + 1)).p : ℝ) / D.S := by
      simp only [pv, coefs, rowAt, List.getD_cons_succ, Nat.add_sub_cancel]
      rw [getD_map0 (f := PairRow.p) rfl]
    have m : rowAt D (i + 1) ∈ D.rows := by
      rw [rowAt, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have q := List.all_eq_true.mp hr _ m
    simp only [rowOkP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at q
    refine ⟨by rw [pe]; exact div_nonneg (Int.cast_nonneg q.1) S0.le, ?_⟩
    rcases q.2 with q | q
    · left
      rw [pe, rhv, div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast q
    · right
      intro t k
      obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := q
      have a : (rowAt D (i + 1)).a k = 0 := by unfold PairRow.a; split <;> assumption
      have b : (rowAt D (i + 1)).b k = 0 := by unfold PairRow.b; split <;> assumption
      simp [shv, a, b]
  · intro t θ ta tb hc
    have B : xb D t + xa D t = D.b - D.a := by rw [xa, xb]; ring
    have cA : (-D.S : ℝ) ≤ 2 * D.cA := by exact_mod_cast hcA
    have cB : (-D.S : ℝ) ≤ 2 * D.cB := by exact_mod_cast hcB
    constructor
    · rw [fcv, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right cA tb, mul_le_mul_of_nonneg_right cB ta]
    · have v := (scalO_rel X D gramTab).posOn hX hT hq (x := t) (by simp only [xa] at ta; linarith)
        (by rw [hl]; simp only [xb] at tb; linarith)
      have e : scalO (at' t) D gramTab = 2 * D.mu ^ 3 * D.R * D.S ^ 2 * (D.b - D.a) ^ 4 * 2097152 * 1000000 *
        ((1 + fcv D t * (1 + t)) * ((D.mu / D.E : ℝ)⁻¹ + (t - 1 + (D.mu / D.E) ^ 2 / 2) / (D.mu / D.E) ^ 3) +
        19 / 2 * (19 * pv D 0 - ∑ l ∈ range (15 + 1), pv D l) -
        1 / 2 * (∑ l ∈ Icc 1 15, rhv D l *
          ∑ k ∈ range 4, ∑ j ∈ range 4, shv D t l k * shv D t l j * gram l (leg.getD l []) θ k j) -
        19 * kpv D t - 167641623 / 1000000) := by
        have p0 : pv D 0 = D.p0 / D.S := rfl
        have xa' : (at' t).of [-D.a, D.Dt] = xa D t := by simp only [at', ev_cons, ev_nil, xa]; push_cast; ring
        have xb' : (at' t).of [D.b, -D.Dt] = xb D t := by simp only [at', ev_cons, ev_nil, xb]; push_cast; ring
        have K : (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (D.kap.getD m 0 : ℝ)) = kpv D t * (D.S * (D.b - D.a) ^ 4) := by
          rw [kpv, div_mul_cancel₀ _ (by positivity)]
        have C : D.cA * xb D t + D.cB * xa D t = fcv D t * (D.S * (D.b - D.a)) := by
          rw [fcv, div_mul_cancel₀ _ (by positivity)]
        simp only [scalO, xa', xb', kapO_value, cost_value D hD hS hR hL hc, K, pv_sum D hD, p0]
        generalize (∑ l ∈ Icc 1 15, rhv D l *
          ∑ k ∈ range 4, ∑ j ∈ range 4, shv D t l k * shv D t l j * gram l (leg.getD l []) θ k j) = Q
        generalize kpv D t = kk
        simp only [at', ev_cons, ev_nil]
        push_cast
        rw [C]
        field_simp
        ring
      rw [e] at v
      have := pos_of_mul_pos_right v (by positivity)
      linarith [U_le6]

theorem tangent_inv {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    m⁻¹ + ((1 - d ^ 2 / 2) - 1 + m ^ 2 / 2) / m ^ 3 ≤ d⁻¹ := by
  have : d⁻¹ - (m⁻¹ + ((1 - d ^ 2 / 2) - 1 + m ^ 2 / 2) / m ^ 3) = (d - m) ^ 2 * (d + 2 * m) / (2 * m ^ 3 * d) := by
    field_simp; ring
  have h : 0 ≤ (d - m) ^ 2 * (d + 2 * m) / (2 * m ^ 3 * d) := by positivity
  linarith

/-- A pair of points of a minimizer cannot have a product in the interval of a valid certificate if the
other points keep the distances of the grid. -/
theorem pair_excluded {X H : ℤ} {n : ℕ} {D : PairData} {G : Grid} {cuts : List ℤ}
    (hsc : pairScal X H n D cuts = true) (hf : ∀ m < 5, pairFree G D m = true) (he : 2 * G.d < G.e)
    {Y : Config} (hY : minimizes Y)
    (hp : ∀ i j, i ≠ j → hs 15 (pv D) ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹) {i j : Label} (hij : i ≠ j)
    (h0 : -1 < ⟪Y i, Y j⟫) (ha : (D.a : ℝ) ≤ D.Dt * ⟪Y i, Y j⟫) (hb : D.Dt * ⟪Y i, Y j⟫ ≤ D.b)
    (hz : ∀ z, z ≠ i → z ≠ j → ((G.a1 : ℝ) ≤ G.d * ‖Y i - Y z‖ ∧ (G.a2 : ℝ) ≤ G.d * ‖Y j - Y z‖) ∨
      ((G.a1 : ℝ) ≤ G.d * ‖Y j - Y z‖ ∧ (G.a2 : ℝ) ≤ G.d * ‖Y i - Y z‖)) : U < energy Y := by
  obtain ⟨hS, hR, hT, hL, hm, hE, hD, hρ, hq⟩ := pairScal_sound hsc
  have hy := hY.1.2
  have d0 : 0 < ‖Y i - Y j‖ := chord_pos hY.1 hij
  have te : ⟪Y i, Y j⟫ = 1 - ‖Y i - Y j‖ ^ 2 / 2 := inner_eq_chord hy i j
  have t1 : ⟪Y i, Y j⟫ < 1 := by rw [te]; nlinarith [sq_pos_of_pos d0]
  have hc : Real.cos (Real.arccos ⟪Y i, Y j⟫) = ⟪Y i, Y j⟫ := Real.cos_arccos h0.le t1.le
  have hs0 : 0 < Real.sin (Real.arccos ⟪Y i, Y j⟫) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr t1) (Real.arccos_lt_pi.mpr h0)
  have ta : 0 ≤ xa D ⟪Y i, Y j⟫ := by rw [xa]; linarith
  have tb : 0 ≤ xb D ⟪Y i, Y j⟫ := by rw [xb]; linarith
  obtain ⟨c0, q⟩ := hq _ _ ta tb hc
  have T := two_marks hY hij 15 (by norm_num) (pv D) hp (shv D ⟪Y i, Y j⟫) (rhv D)
    (fun l hl => ⟨(hρ l hl).1, (hρ l hl).2.imp id fun a => a _⟩) (fcv D ⟪Y i, Y j⟫) h0 hc hs0
  have m0 : (0 : ℝ) < D.mu / D.E := div_pos (Int.cast_pos.mpr hm) (Int.cast_pos.mpr hE)
  have tan := tangent_inv d0 m0
  rw [← te] at tan
  have co : 0 ≤ 1 + fcv D ⟪Y i, Y j⟫ * (1 + ⟪Y i, Y j⟫) := by nlinarith
  have tan := mul_le_mul_of_nonneg_left tan co
  have F : ∀ z ∈ ({i, j} : Finset Label)ᶜ, -kpv D ⟪Y i, Y j⟫ ≤ freeTerm 15 (shv D ⟪Y i, Y j⟫) (fcv D ⟪Y i, Y j⟫)
      ⟪Y i, Y j⟫ ⟪Y i, Y z⟫ ⟪Y j, Y z⟫ ‖Y i - Y z‖ ‖Y j - Y z‖ := by
    intro z hz'
    have zi : z ≠ i := by rintro rfl; simp at hz'
    have zj : z ≠ j := by rintro rfl; simp at hz'
    have r0 := chord_pos hY.1 zi.symm
    have s0 := chord_pos hY.1 zj.symm
    have up : ∀ w, (G.d : ℝ) * ‖Y w - Y z‖ < G.e := by
      intro w
      have a := chord_le hy w z
      have b : (2 * G.d : ℝ) < G.e := by exact_mod_cast he
      have : (G.d : ℝ) * ‖Y w - Y z‖ ≤ G.d * 2 := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
      linarith
    rw [inner_eq_chord hy i z, inner_eq_chord hy j z]
    rcases hz z zi zj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := free_point hf hD hS hT hL ta tb r0 s0 h1 (up i) h2 (up j)
      linarith
    · have := free_point hf hD hS hT hL ta tb s0 r0 h1 (up j) h2 (up i)
      rw [freeTerm_symm] at this
      linarith
  have F := sum_le_sum F
  rw [sum_const, others_card hij, nsmul_eq_mul] at F
  push_cast at F
  linarith

end T21.Two
