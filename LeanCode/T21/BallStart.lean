import T21.BallStartF
import T21.BallPhys
import T21.CellStep2
import T21.TwoS07

/-! **The aligned start of a table**, from the comparison `TabOk.near` and one kernel test (`T21/BallStartK.lean`): a minimizer near the table is, after a
rotation, in the start region of the cells: the inequality `TabIn` of the rounded table, its ball `InB`, the root box and the gauge. -/

namespace T21.Start
open Finset CAP T21.Ref T21.Ref.Cert
open scoped RealInnerProductSpace

theorem bt {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h
theorem nb {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem beq_ne {i j : Fin 21} (ne : i ≠ j) : Nat.beq i j = false := by
  rcases h : Nat.beq i j with _ | _
  · rfl
  · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) ne
theorem beq_self (i : ℕ) : Nat.beq i i = true := by simp

/-! ### The force -/

theorem vec_pair {x y p q : V} {M a1 b1 a3 b3 : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (c0 : 0 < ‖x - y‖) (px : ‖x - (1 / 2 ^ 34 : ℝ) • p‖ ≤ 1 / 2 ^ 34)
    (py : ‖y - (1 / 2 ^ 34 : ℝ) • q‖ ≤ 1 / 2 ^ 34) (hM : 2 ^ 34 * ‖x - y‖ ≤ M + 2) (h1 : 0 ≤ a1) (h3 : 0 ≤ a3)
    (i1 : a1 / 2 ^ 40 ≤ ‖x - y‖⁻¹) (i2 : ‖x - y‖⁻¹ ≤ b1 / 2 ^ 40) (i3 : a3 / 2 ^ 40 ≤ ‖x - y‖⁻¹ ^ 3) (i4 : ‖x - y‖⁻¹ ^ 3 ≤ b3 / 2 ^ 40) :
    ‖‖x - y‖⁻¹ ^ 3 • (y - ⟪x, y⟫ • x) - (1 / 2 ^ 75 : ℝ) • ((2 * a3) • (q - p) + a1 • p)‖ ≤
      (2 * (b3 - a3) * (M + 2) + 4 * a3 + ((b1 - a1) * 17179869184 + a1)) / 2 ^ 75 := by
  have ip : ⟪x, y⟫ = 1 - ‖x - y‖ ^ 2 / 2 := by
    have := norm_sub_sq_real x y
    rw [hx, hy] at this; linarith
  have yx : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
  have hu : ‖x - y‖⁻¹ ^ 3 * ‖x - y‖ ^ 2 = ‖x - y‖⁻¹ := by field_simp
  rw [ip]
  generalize ‖x - y‖ = c at *
  generalize c⁻¹ = u at *
  have e1 : u ^ 3 • (y - (1 - c ^ 2 / 2) • x) = u ^ 3 • (y - x) + (u / 2) • x := by
    have : u ^ 3 • (y - (1 - c ^ 2 / 2) • x) = u ^ 3 • (y - x) + (u ^ 3 * c ^ 2 / 2) • x := by module
    rw [this, hu]
  have e2 : u ^ 3 • (y - (1 - c ^ 2 / 2) • x) - (1 / 2 ^ 75 : ℝ) • ((2 * a3) • (q - p) + a1 • p) =
      (u ^ 3 - a3 / 2 ^ 40) • (y - x) + (a3 / 2 ^ 40) • ((y - (1 / 2 ^ 34 : ℝ) • q) - (x - (1 / 2 ^ 34 : ℝ) • p)) + ((u - a1 / 2 ^ 40) / 2) • x +
        (a1 / 2 ^ 41) • (x - (1 / 2 ^ 34 : ℝ) • p) := by rw [e1]; module
  rw [e2]
  have n1 : ‖(u ^ 3 - a3 / 2 ^ 40) • (y - x)‖ ≤ (b3 - a3) / 2 ^ 40 * ((M + 2) / 2 ^ 34) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), yx]
    exact mul_le_mul (by rw [sub_div]; linarith) (by rw [le_div_iff₀ (by positivity)]; linarith) c0.le (by rw [sub_div]; linarith)
  have n2 : ‖(a3 / 2 ^ 40) • ((y - (1 / 2 ^ 34 : ℝ) • q) - (x - (1 / 2 ^ 34 : ℝ) • p))‖ ≤ a3 / 2 ^ 40 * (1 / 2 ^ 34 + 1 / 2 ^ 34) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add py px)) (by positivity)
  have n3 : ‖((u - a1 / 2 ^ 40) / 2) • x‖ ≤ (b1 - a1) / 2 ^ 40 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hx, mul_one, sub_div]; linarith
  have n4 : ‖(a1 / 2 ^ 41) • (x - (1 / 2 ^ 34 : ℝ) • p)‖ ≤ a1 / 2 ^ 41 * (1 / 2 ^ 34) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left px (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)) n4).trans (le_of_eq ?_))
  ring

section
variable {D : Dat} {m : ℕ}

/-- The share of the pair in the force, and its error. -/
noncomputable def fA (D : Dat) (m : ℕ) (i j : Fin 21) : V :=
  (1 / 2 ^ 75 : ℝ) • ((2 * (w3 (lM m i j) : ℝ)) • (rawV D j - rawV D i) + (w1 (lM m i j) : ℝ) • rawV D i)
noncomputable def eA (m i j : ℕ) : ℕ := 2 * (v3 (lM m i j) - w3 (lM m i j)) * (lM m i j + 2) + 4 * w3 (lM m i j) + ((v1 (lM m i j) - w1 (lM m i j)) * 17179869184 + w1 (lM m i j))

theorem pair_pos (hu : ∀ i : Fin 21, unitOk D i = true) {i j : Fin 21} (ne : i ≠ j) (hp : pairOk D.x m i j = true) : 0 < ‖tabC D i - tabC D j‖ := by
  obtain ⟨h1, h2, h3⟩ := pair_len hu ne hp
  have M4 : (4 : ℝ) ≤ lM m i j := by exact_mod_cast h1
  nlinarith

theorem pair_force (hu : ∀ i : Fin 21, unitOk D i = true) {i j : Fin 21} (ne : i ≠ j) (hp : pairOk D.x m i j = true) :
    ‖(‖tabC D i - tabC D j‖⁻¹) ^ 3 • (tabC D j - ⟪tabC D i, tabC D j⟫ • tabC D i) - fA D m i j‖ ≤ (eA m i j : ℝ) / 2 ^ 75 := by
  obtain ⟨h1, h2, h3⟩ := pair_len hu ne hp
  obtain ⟨i1, i2, i3, i4⟩ := pair_inv hu ne hp
  have wv3 : w3 (lM m i j) ≤ v3 (lM m i j) := by
    have := i3.trans i4
    rw [div_le_div_iff_of_pos_right (by positivity)] at this; exact_mod_cast this
  have wv1 : w1 (lM m i j) ≤ v1 (lM m i j) := by
    have := i1.trans i2
    rw [div_le_div_iff_of_pos_right (by positivity)] at this; exact_mod_cast this
  have eE : (eA m i j : ℝ) = 2 * ((v3 (lM m i j) : ℝ) - w3 (lM m i j)) * (lM m i j + 2) + 4 * w3 (lM m i j) +
      (((v1 (lM m i j) : ℝ) - w1 (lM m i j)) * 17179869184 + w1 (lM m i j)) := by
    unfold eA; push_cast [Nat.cast_sub wv3, Nat.cast_sub wv1]; ring
  rw [eE]
  exact vec_pair (tab_unit (hu i)) (tab_unit (hu j)) (pair_pos hu ne hp) (raw_near hu i) (raw_near hu j) h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _) i1 i2 i3 i4

theorem hr_eq (i : Fin 21) (k : Fin 3) : (hr D.x m i k : ℝ) / 2 ^ 75 = (∑ j, if i = j then 0 else fA D m i j) k := by
  have e : (∑ j, if i = j then (0 : V) else fA D m i j) k = ∑ j, (if i = j then (0 : V) else fA D m i j) k := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [e, hr, smZ_eq, sum_range, Int.cast_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have rv : ∀ i : Fin 21, rawV D i k = (xr D.x (3 * i + k) : ℝ) := fun i => by fin_cases k <;> rfl
  by_cases ne : i = j
  · subst ne; rw [beq_self]; simp
  · rw [beq_ne ne, if_neg ne, cond_false, frc]
    have : fA D m i j k = 1 / 2 ^ 75 * (2 * (w3 (lM m i j) : ℝ) * (rawV D j k - rawV D i k) + w1 (lM m i j) * rawV D i k) := rfl
    rw [this, rv, rv]
    change (((((2 * w3 (lM m i j) : ℕ) : ℤ) * (xr D.x (3 * j + k) - xr D.x (3 * i + k)) + (w1 (lM m i j) : ℤ) * xr D.x (3 * i + k) : ℤ)) : ℝ) / 2 ^ 75 = _
    push_cast; ring

/-- The approximation of the force. -/
noncomputable def fC (D : Dat) (m : ℕ) : Config := fun i => ∑ j, if i = j then 0 else fA D m i j

theorem force_row (hu : ∀ i : Fin 21, unitOk D i = true) (hp : ∀ i j : Fin 21, pairOk D.x m i j = true) {e : ℕ} (i : Fin 21) (he : er m i ≤ e) :
    ‖force (tabC D) i - fC D m i‖ ≤ (e : ℝ) / 2 ^ 75 := by
  have eE : (er m i : ℝ) = ∑ j : Fin 21, if i = j then (0 : ℝ) else (eA m i j : ℝ) := by
    rw [er, sm_eq, sum_range, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases ne : i = j
    · subst ne; rw [beq_self]; simp
    · rw [beq_ne ne, if_neg ne, cond_false, frc, frc, frc]; rfl
  have : (er m i : ℝ) ≤ e := by exact_mod_cast he
  refine le_trans ?_ (div_le_div_of_nonneg_right this (by positivity))
  unfold force fC
  rw [← sum_sub_distrib, eE, sum_div]
  refine norm_sum_le_of_le _ fun j _ => ?_
  by_cases ne : i = j
  · subst ne; simp
  · rw [if_neg ne, if_neg ne]; exact pair_force hu ne (hp i j)

theorem force_sum (hu : ∀ i : Fin 21, unitOk D i = true) (hp : ∀ i j : Fin 21, pairOk D.x m i j = true) {e : ℕ} (he : ∀ i : Fin 21, er m i ≤ e) :
    ∑ r ∈ range 63, (Cell.yc (force (tabC D)) r - (hr D.x m (r / 3) (r % 3) : ℝ) / 2 ^ 75) ^ 2 ≤ (5 * ((e : ℝ) / 2 ^ 75)) ^ 2 := by
  have e1 : ∑ r ∈ range 63, (Cell.yc (force (tabC D)) r - (hr D.x m (r / 3) (r % 3) : ℝ) / 2 ^ 75) ^ 2 = mass (force (tabC D) - fC D m) := by
    rw [← sum_sq_yc]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    rw [yc_sub, hr_eq ⟨r / 3, by omega⟩ ⟨r % 3, by omega⟩]
    congr 2
    have := yc_at (fC D m) ⟨r / 3, by omega⟩ ⟨r % 3, by omega⟩
    rw [show 3 * (((⟨r / 3, by omega⟩ : Fin 21) : ℕ)) + ((⟨r % 3, by omega⟩ : Fin 3) : ℕ) = r by simp; omega] at this
    exact this.symm
  rw [e1]
  calc mass (force (tabC D) - fC D m) ≤ ∑ _i : Fin 21, ((e : ℝ) / 2 ^ 75) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (force_row hu hp i (he i)) 2
    _ ≤ (5 * ((e : ℝ) / 2 ^ 75)) ^ 2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; nlinarith [sq_nonneg ((e : ℝ) / 2 ^ 75)]

/-! ### The energy -/

theorem en_le (hu : ∀ i : Fin 21, unitOk D i = true) (hp : ∀ i j : Fin 21, pairOk D.x m i j = true) : (en m : ℝ) / 2 ^ 41 ≤ energy (tabC D) := by
  have a : (en m : ℝ) / 2 ^ 40 ≤ ∑ i : Fin 21, ∑ j : Fin 21, ‖tabC D i - tabC D j‖⁻¹ := by
    rw [en, sm_eq, sum_range, Nat.cast_sum, sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [sm_eq, sum_range, Nat.cast_sum, sum_div]
    refine sum_le_sum fun j _ => ?_
    by_cases ne : i = j
    · subst ne; rw [beq_self]; simp
    · rw [beq_ne ne, cond_false]; exact (pair_inv hu ne (hp i j)).1
  rw [sum_diag_cross univ fun i j => ‖tabC D i - tabC D j‖⁻¹] at a
  have b : ∑ i : Fin 21, ∑ j : Fin 21, (if i < j then ‖tabC D i - tabC D j‖⁻¹ + ‖tabC D j - tabC D i‖⁻¹ else 0) = 2 * energy (tabC D) := by
    rw [energy, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split
    · rw [norm_sub_rev (tabC D j)]; ring
    · simp
  rw [b] at a
  have c : ∑ i : Fin 21, ‖tabC D i - tabC D i‖⁻¹ = 0 := by simp
  rw [c] at a
  have : (en m : ℝ) / 2 ^ 41 = en m / 2 ^ 40 / 2 := by ring
  rw [this]; linarith

end

/-! ### The gauge rows -/

theorem gen_at (x a : ℕ) (_ : a < 3) (i : Fin 21) (k : Fin 3) : gen x a (3 * i + k) =
    if (k : ℕ) = (a + 2) % 3 then xr x (3 * i + (a + 1) % 3) else if (k : ℕ) = (a + 1) % 3 then - xr x (3 * i + (a + 2) % 3) else 0 := by
  have e1 : Nat.mod (3 * (i : ℕ) + k) 3 = k := by change (3 * (i : ℕ) + k) % 3 = k; omega
  have e2 : Nat.div (3 * (i : ℕ) + k) 3 = i := by change (3 * (i : ℕ) + k) / 3 = i; omega
  unfold gen
  rw [e1, e2]
  have c : ∀ (p q : ℕ) (u v : ℤ), cond (Nat.beq p q) u v = if p = q then u else v := fun p q u v => by
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h]
      rcases z : Nat.beq p q with _ | _
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true z) h
  rw [c, c]; rfl

theorem cross_le (u v : V) (k l : Fin 3) (h : k ≠ l) : |u k * v l - u l * v k| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_xyz, norm_xyz]
  have : ∀ a b c d e f : ℝ, (a * e - b * d) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := fun a b c d e f => by
    nlinarith [sq_nonneg (a * d + b * e), sq_nonneg (a * f), sq_nonneg (b * f), sq_nonneg (c * d), sq_nonneg (c * e), sq_nonneg (c * f)]
  fin_cases k <;> fin_cases l <;> first | exact absurd rfl h | skip
  · exact this (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  · exact (this (u 0) (u 2) (u 1) (v 0) (v 2) (v 1)).trans (le_of_eq (by ring))
  · exact (this (u 1) (u 0) (u 2) (v 1) (v 0) (v 2)).trans (le_of_eq (by ring))
  · exact (this (u 1) (u 2) (u 0) (v 1) (v 2) (v 0)).trans (le_of_eq (by ring))
  · exact (this (u 2) (u 0) (u 1) (v 2) (v 0) (v 1)).trans (le_of_eq (by ring))
  · exact (this (u 2) (u 1) (u 0) (v 2) (v 1) (v 0)).trans (le_of_eq (by ring))

theorem gen_sum {D : Dat} (hu : ∀ i : Fin 21, unitOk D i = true) {y : Config} (hy : ∀ i, ‖y i‖ = 1) (G : Gauge (tabC D) (y - tabC D)) (a : ℕ) (ha : a < 3) :
    |∑ r ∈ range 63, (gen D.x a r : ℝ) * Cell.yc y r| ≤ 21 := by
  have rv : ∀ (i : Fin 21) (k : Fin 3), (xr D.x (3 * i + k) : ℝ) = 2 ^ 34 * raw D i k := fun i k => by
    have := raw_yc D (3 * i + k) (by omega)
    rw [yc_at] at this; rw [this]; field_simp
  obtain ⟨p, q, pq, e⟩ : ∃ p q : Fin 3, p ≠ q ∧ ∀ i : Fin 21, ∑ k : Fin 3, (gen D.x a (3 * i + k) : ℝ) * y i k = 2 ^ 34 * (raw D i p * y i q - raw D i q * y i p) := by
    interval_cases a
    · refine ⟨1, 2, by decide, fun i => ?_⟩
      simp only [gen_at _ 0 (by norm_num), Fin.sum_univ_three]
      have r1 := rv i 1; have r2 := rv i 2
      simp at r1 r2 ⊢; rw [r1, r2]; ring
    · refine ⟨2, 0, by decide, fun i => ?_⟩
      simp only [gen_at _ 1 (by norm_num), Fin.sum_univ_three]
      have r1 := rv i 0; have r2 := rv i 2
      simp at r1 r2 ⊢; rw [r1, r2]; ring
    · refine ⟨0, 1, by decide, fun i => ?_⟩
      simp only [gen_at _ 2 (by norm_num), Fin.sum_univ_three]
      have r1 := rv i 0; have r2 := rv i 1
      simp at r1 r2 ⊢; rw [r1, r2]; ring
  rw [sum63]
  simp only [yc_at, e]
  rw [← mul_sum]
  have g : ∑ i, (tabC D i p * y i q - tabC D i q * y i p) = 0 := by
    have := G q p
    simp only [Pi.sub_apply, PiLp.sub_apply, sub_mul, sum_sub_distrib] at this
    rw [sum_sub_distrib]
    have c1 : ∑ i, tabC D i p * y i q = ∑ i, y i q * tabC D i p := sum_congr rfl fun i _ => mul_comm _ _
    have c2 : ∑ i, tabC D i q * y i p = ∑ i, y i p * tabC D i q := sum_congr rfl fun i _ => mul_comm _ _
    have c3 : ∑ i, tabC D i q * tabC D i p = ∑ i, tabC D i p * tabC D i q := sum_congr rfl fun i _ => mul_comm _ _
    rw [c1, c2]; linarith
  have s : ∑ i, (raw D i p * y i q - raw D i q * y i p) = -∑ i, ((tabC D - raw D) i p * y i q - (tabC D - raw D) i q * y i p) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib, ← g]
    exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply, PiLp.sub_apply]; ring
  rw [s, mul_neg, abs_neg, abs_mul, abs_of_pos (by positivity)]
  have b : |∑ i, ((tabC D - raw D) i p * y i q - (tabC D - raw D) i q * y i p)| ≤ ∑ _i : Fin 21, (1 : ℝ) / 2 ^ 34 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (cross_le _ _ p q pq).trans ?_)
    rw [hy, mul_one]; exact raw_near hu i
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- An interval of a gauge row. -/
theorem gau_sound {D : Dat} (hu : ∀ i : Fin 21, unitOk D i = true) {S : SD} (hx : D.x = S.x) {y : Config} (hy : ∀ i, ‖y i‖ = 1) (G : Gauge (tabC D) (y - tabC D))
    {g a : ℕ} (ha : a < 3) (h : gauOk S g a = true) : Cell.InS g (slot 48 S.lo (3 + a)) (slot 48 S.hi (3 + a)) y := by
  have h1 := bt h
  have h2 := bt h1.2
  have n : ssq (fun r => Int.sub (Int.mul 16384 (lz g r)) (gen S.x a r)) 63 ≤ S.r * S.r := nb h1.1
  have l1 : slot 48 S.lo (3 + a) + 64 * (5 * S.r + 21) ≤ 140737488355328 := nb h2.1
  have l2 : 140737488355328 + 64 * (5 * S.r + 21) ≤ slot 48 S.hi (3 + a) := nb h2.2
  have n : ((ssq (fun r => Int.sub (Int.mul 16384 (lz g r)) (gen S.x a r)) 63 : ℕ) : ℝ) ≤ (S.r : ℝ) ^ 2 := by rw [sq]; exact_mod_cast n
  rw [ssq_eq] at n
  have y21 : ∑ r ∈ range 63, Cell.yc y r ^ 2 ≤ 5 ^ 2 := by
    rw [sum_sq_yc, mass]; simp only [hy]; simp; norm_num
  have c := cs (Nat.cast_nonneg S.r) (by norm_num : (0 : ℝ) ≤ 5) n y21
  have g0 := gen_sum hu hy G a ha
  rw [hx] at g0
  have e : ∑ r ∈ range 63, ((Int.sub (Int.mul 16384 (lz g r)) (gen S.x a r) : ℤ) : ℝ) * Cell.yc y r =
      16384 * ∑ r ∈ range 63, (Cell.kz g r : ℝ) * Cell.yc y r - ∑ r ∈ range 63, (gen S.x a r : ℝ) * Cell.yc y r := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    change ((16384 * Cell.kz g r - gen S.x a r : ℤ) : ℝ) * _ = _
    push_cast; ring
  rw [e] at c
  have c := abs_le.mp c
  have g0 := abs_le.mp g0
  have l1 : (slot 48 S.lo (3 + a) : ℝ) + 64 * (5 * S.r + 21) ≤ 140737488355328 := by exact_mod_cast l1
  have l2 : (140737488355328 : ℝ) + 64 * (5 * S.r + 21) ≤ slot 48 S.hi (3 + a) := by exact_mod_cast l2
  unfold Cell.InS
  constructor <;> norm_num <;> linarith [c.1, c.2, g0.1, g0.2]

/-! ### The soft rows -/

theorem soft_sound {D : Dat} (hu : ∀ i : Fin 21, unitOk D i = true) {S : SD} (hx : D.x = S.x) {y : Config}
    (hm : mass (y - tabC D) ≤ ((S.rn : ℝ) / 100000) ^ 2) {R : Rw} {a : ℕ} (h : softOk S R a = true) :
    Cell.InS R.s (slot 48 S.lo a) (slot 48 S.hi a) y ∧ ∑ r ∈ range 63, ((Cell.kz R.s r : ℝ) / 2 ^ 20) ^ 2 ≤ ((R.n : ℝ) / 2 ^ 20) ^ 2 ∧
    |∑ r ∈ range 63, (Cell.kz R.s r : ℝ) / 2 ^ 20 * (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20)| ≤ ((R.b : ℝ) + 5 * R.n) / 2 ^ 54 := by
  have h1 := bt h
  have h2 := bt h1.1
  have h3 := bt h1.2
  have n1 : ssq (lz R.s) 63 ≤ R.n * R.n := nb h2.1
  have n2 : Int.natAbs (smZ (fun r => Int.mul (lz R.s r) (dl S.x S.c r)) 63) ≤ R.b := nb h2.2
  have n1 : ((ssq (lz R.s) 63 : ℕ) : ℝ) ≤ (R.n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast n1
  rw [ssq_eq] at n1
  have n1 : ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) ^ 2 ≤ (R.n : ℝ) ^ 2 := n1
  have n2 : |((smZ (fun r => Int.mul (lz R.s r) (dl S.x S.c r)) 63 : ℤ) : ℝ)| ≤ R.b := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast n2
  rw [smZ_eq] at n2
  have e2 : ((∑ r ∈ range 63, Int.mul (lz R.s r) (dl S.x S.c r) : ℤ) : ℝ) = ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * ((xr S.x r : ℝ) - 16384 * Cell.kz S.c r) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun r _ => ?_
    change ((Cell.kz R.s r * (xr S.x r - 16384 * Cell.kz S.c r) : ℤ) : ℝ) = _
    push_cast; ring
  rw [e2] at n2
  have l1 := of_decide_eq_true h3.1
  have l2 := of_decide_eq_true h3.2
  have e3 : ((smZ (fun r => Int.mul (lz R.s r) (xr S.x r)) 63 : ℤ) : ℝ) = ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * (xr S.x r : ℝ) := by
    rw [smZ_eq, Int.cast_sum]
    refine sum_congr rfl fun r _ => ?_
    change ((Cell.kz R.s r * xr S.x r : ℤ) : ℝ) = _
    push_cast; ring
  generalize smZ (fun r => Int.mul (lz R.s r) (xr S.x r)) 63 = t at *
  have l1 : ((slot 48 S.lo a : ℕ) - 140737488355328) * 1638400000 + ((R.n * (500000 + S.rn * 17179869184) : ℕ) : ℤ) ≤ t * 100000 := l1
  have l2 : t * 100000 + ((R.n * (500000 + S.rn * 17179869184) : ℕ) : ℤ) ≤ ((slot 48 S.hi a : ℕ) - 140737488355328) * 1638400000 := l2
  have l1 : ((slot 48 S.lo a : ℝ) - 140737488355328) * 1638400000 + (R.n : ℝ) * (500000 + S.rn * 17179869184) ≤ t * 100000 := by exact_mod_cast l1
  have l2 : (t : ℝ) * 100000 + (R.n : ℝ) * (500000 + S.rn * 17179869184) ≤ ((slot 48 S.hi a : ℝ) - 140737488355328) * 1638400000 := by exact_mod_cast l2
  have rs := raw_sum hu
  rw [hx] at rs
  have c1 := abs_le.mp (cs (Nat.cast_nonneg R.n) (by positivity) n1 rs)
  rw [← sum_sq_yc] at hm
  have c2 := abs_le.mp (cs (Nat.cast_nonneg R.n) (by positivity) n1 hm)
  refine ⟨?_, ?_, ?_⟩
  · have e : ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * Cell.yc y r = (t : ℝ) / 2 ^ 34 +
        ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) + ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * Cell.yc (y - tabC D) r := by
      rw [e3, sum_div, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by rw [yc_sub]; ring
    unfold Cell.InS
    rw [e]
    generalize ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) = A at *
    generalize ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * Cell.yc (y - tabC D) r = B at *
    constructor <;> norm_num at c1 c2 ⊢ <;> linarith [c1.1, c1.2, c2.1, c2.2]
  · simp only [div_pow]; rw [← sum_div]; exact div_le_div_of_nonneg_right n1 (by positivity)
  · have e : ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) / 2 ^ 20 * (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) =
        1 / 2 ^ 54 * ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * ((xr S.x r : ℝ) - 16384 * Cell.kz S.c r) +
        1 / 2 ^ 20 * ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    rw [e]
    have n2 := abs_le.mp n2
    generalize ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) = A at *
    generalize ∑ r ∈ range 63, (Cell.kz R.s r : ℝ) * ((xr S.x r : ℝ) - 16384 * Cell.kz S.c r) = B at *
    rw [abs_le]
    constructor <;> norm_num at c1 ⊢ <;> linarith [c1.1, c1.2, n2.1, n2.2]

/-! ### The constants -/

theorem sca_sound {S : SD} (h : scaOk S = true) :
    (S.lam : ℝ) / 2 ^ 20 * (2 * ((S.rn : ℝ) / 100000) * (((S.dn : ℝ) + 5) / 2 ^ 34) + (((S.dn : ℝ) + 5) / 2 ^ 34) ^ 2) +
      5 / 2 * (1676416224 / 10 ^ 7 - (S.E : ℝ) / 2 ^ 41) +
      (S.pen : ℝ) / 2 ^ 20 * (2 * ((S.rn : ℝ) / 100000) * ((S.r0.n : ℝ) / 2 ^ 20 * (((S.r0.b : ℝ) + 5 * S.r0.n) / 2 ^ 54) +
        (S.r1.n : ℝ) / 2 ^ 20 * (((S.r1.b : ℝ) + 5 * S.r1.n) / 2 ^ 54) + (S.r2.n : ℝ) / 2 ^ 20 * (((S.r2.b : ℝ) + 5 * S.r2.n) / 2 ^ 54))) +
      ((S.phi : ℝ) / (100 * 2 ^ 75) + 7 / 4 * (5 * ((S.e : ℝ) / 2 ^ 75))) * ((S.rn : ℝ) / 100000) + ((S.gam : ℝ) + 5 * S.G) / 2 ^ 54 ≤
      ((S.K : ℝ) - S.k) / 2 ^ 40 ∧
    (S.rn : ℝ) / 100000 + ((S.dn : ℝ) + 5) / 2 ^ 34 ≤ √((S.q : ℝ) / 2 ^ 40) := by
  have h1 := bt h
  constructor
  · have g := of_decide_eq_true h1.1
    have g : ((S.lam * (S.dn + 5) * (S.rn * 439804651110400 + (S.dn + 5) * 1280000000) +
        400 * S.pen * S.rn * (S.r0.n * (S.r0.b + 5 * S.r0.n) + (S.r1.n * (S.r1.b + 5 * S.r1.n) + S.r2.n * (S.r2.b + 5 * S.r2.n))) +
        (S.phi * S.rn * 1048576 + S.e * S.rn * 917504000 + 166024221295776708708037745000400814080) : ℕ) : ℤ) +
        (S.gam + ((5 * S.G : ℕ) : ℤ)) * 21990232555520000000 ≤
      ((S.K : ℤ) - S.k) * 360287970189639680000000 + ((S.E * 450359962737049600000000 : ℕ) : ℤ) := g
    have g : ((S.lam : ℝ) * (S.dn + 5) * (S.rn * 439804651110400 + (S.dn + 5) * 1280000000) +
        400 * S.pen * S.rn * (S.r0.n * (S.r0.b + 5 * S.r0.n) + (S.r1.n * (S.r1.b + 5 * S.r1.n) + S.r2.n * (S.r2.b + 5 * S.r2.n))) +
        (S.phi * S.rn * 1048576 + S.e * S.rn * 917504000 + 166024221295776708708037745000400814080)) +
        (S.gam + 5 * S.G) * 21990232555520000000 ≤
      ((S.K : ℝ) - S.k) * 360287970189639680000000 + S.E * 450359962737049600000000 := by exact_mod_cast g
    rw [← sub_nonneg] at g ⊢
    refine le_of_le_of_eq (div_nonneg g (by positivity : (0 : ℝ) ≤ 2 ^ 95 * 10 ^ 7)) ?_
    field_simp
    ring
  · have g := nb h1.2
    rw [frc] at g
    have g : (S.rn * 17179869184 + (S.dn + 5) * 100000) * (S.rn * 17179869184 + (S.dn + 5) * 100000) ≤ S.q * 2684354560000000000 := g
    have g : ((S.rn : ℝ) * 17179869184 + (S.dn + 5) * 100000) * (S.rn * 17179869184 + (S.dn + 5) * 100000) ≤ S.q * 2684354560000000000 := by exact_mod_cast g
    refine Real.le_sqrt_of_sq_le ?_
    rw [← sub_nonneg] at g ⊢
    refine le_of_le_of_eq (div_nonneg g (by positivity : (0 : ℝ) ≤ 2 ^ 68 * 10 ^ 10)) ?_
    field_simp
    ring

/-! ### The start -/

noncomputable def tbl (S : SD) : Cell.Tbl := { c := S.c, q := S.q, lam := S.lam, pen := S.pen, K := S.K, k := S.k, f := S.f }
noncomputable def rows (S : SD) : List ℕ := [S.r0.s, S.r1.s, S.r2.s, S.g0, S.g1, S.g2]

/-- **The start region**: all that the leaves of a table know of the configuration. -/
structure In (S : SD) (Y : Config) : Prop where
  min : minimizes Y
  st : Cell.Stat Y
  tab : Cell.TabIn (tbl S) (rows S) Y
  ball : Cell.InB S.c S.q Y
  slab : ∀ k s, (rows S)[k]? = some s → Cell.InS s (slot 48 S.lo k) (slot 48 S.hi k) Y

theorem stat_of {Y : Config} (hY : minimizes Y) : Cell.Stat Y where
  n := hY.1.2
  s := stationary_of_minimizes hY
  e := by have := hY.energy_lt_U; unfold U at this; norm_num at this ⊢; linarith
  c := fun i j h => by have := Two.separation hY hY.energy_lt_U.le i j h.ne; norm_num at this ⊢; exact this.le

theorem row_sound {D : Dat} {s a : ℕ} (ha : a < 3) (h : rowOk D.v s a = true) (d : Config) :
    ∑ i, ⟪softV D ⟨a, ha⟩ i, d i⟫ = ∑ r ∈ range 63, (Cell.kz s r : ℝ) / 2 ^ 20 * Cell.yc d r := by
  rw [← sum_inner_yc]
  refine sum_congr rfl fun r hr => ?_
  congr 1
  have hr := mem_range.mp hr
  obtain ⟨i, k, rfl⟩ : ∃ (i : Fin 21) (k : Fin 3), r = 3 * i + k := ⟨⟨r / 3, by omega⟩, ⟨r % 3, by omega⟩, by simp; omega⟩
  have t := of_decide_eq_true (al_sound h hr)
  have t : dec 37 37 D.v (63 * a + (3 * i + k)) = 16384 * Cell.kz s (3 * i + k) := t
  rw [yc_at]
  have e : softV D ⟨a, ha⟩ i k = ((dec 37 37 D.v (63 * a + (3 * i + k)) : ℤ) : ℝ) / 2 ^ 34 := by
    fin_cases k <;> rfl
  rw [e, t]; push_cast; ring

/-- **The aligned start of a table.** -/
theorem start {D : Dat} {P : PSD.Params} {cols n m R2} (K : TabOk D P cols 75 n m R2 (fun _ => 6300) (fun _ => 20000)) {S : SD} (hx : D.x = S.x)
    (hl : D.la = S.lam + 1100) (hp : D.W.kap = S.pen) (h : startK S D.v = true) (hR : ((S.rn : ℝ) / 100000) ^ 2 ≤ R2) {Y : Config} (hY : minimizes Y)
    (hm : mass (Y - tabC D) ≤ ((S.rn : ℝ) / 100000) ^ 2) : ∃ Q : V ≃ₗᵢ[ℝ] V, In S (Q ∘ Y) := by
  have a1 := bt h
  have a2 := bt a1.1
  have a3 := bt a2.1
  have a4 := bt a2.2
  have a5 := bt a4.2
  have a6 := bt a1.2
  have a7 := bt a6.1
  have a8 := bt a6.2
  have a9 := bt a8.2
  have a10 := bt a9.1
  have hu := K.unit
  have pr : ∀ i j : Fin 21, pairOk D.x S.m i j = true := fun i j => by rw [hx]; exact al_sound (al_sound a3.1 i.isLt) j.isLt
  have he : ∀ i : Fin 21, er S.m i ≤ S.e := fun i => nb (al_sound a3.2 i.isLt)
  have hE : (S.E : ℝ) / 2 ^ 41 ≤ energy (tabC D) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast nb a4.1) (by positivity)).trans (en_le hu pr)
  obtain ⟨Q, G, l, nr⟩ := K.near hY.1.2 (stationary_of_minimizes hY) (hm.trans hR) fun i j hij => ⟨by
      have := Two.separation hY hY.energy_lt_U.le i j hij.ne; norm_num at this ⊢; exact this.le, by
      have := norm_sub_le (Y i) (Y j)
      rw [hY.1.2, hY.1.2] at this; unfold chord; norm_num at this ⊢; exact this⟩
  have hQ := Glue.minimizes_iso hY Q
  have eU := hY.energy_lt_U
  refine ⟨Q, ?_⟩
  generalize Q ∘ Y = y at *
  have hm := l.trans hm
  have y1 := hQ.1.2
  obtain ⟨b0, n0, t0⟩ := soft_sound hu hx hm (bt a7.1).1
  obtain ⟨b1, n1, t1⟩ := soft_sound hu hx hm (bt (bt a7.1).2).1
  obtain ⟨b2, n2, t2⟩ := soft_sound hu hx hm (bt (bt a7.1).2).2
  have g0 := gau_sound hu hx y1 G (by norm_num) (bt a8.1).1
  have g1 := gau_sound hu hx y1 G (by norm_num) (bt (bt a8.1).2).1
  have g2 := gau_sound hu hx y1 G (by norm_num) (bt (bt a8.1).2).2
  obtain ⟨c1, c2⟩ := sca_sound a9.2
  -- the rounding of the centre
  have rs := raw_sum hu
  rw [hx] at rs
  have d1 : ((ssq (dl S.x S.c) 63 : ℕ) : ℝ) ≤ (S.dn : ℝ) ^ 2 := by rw [sq]; exact_mod_cast nb a5.2
  rw [ssq_eq] at d1
  have d1 : ∑ r ∈ range 63, ((xr S.x r : ℝ) / 2 ^ 34 - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 ≤ ((S.dn : ℝ) / 2 ^ 34) ^ 2 := by
    have e : ∑ r ∈ range 63, ((xr S.x r : ℝ) / 2 ^ 34 - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 = (∑ r ∈ range 63, (dl S.x S.c r : ℝ) ^ 2) / 2 ^ 68 := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      have : (dl S.x S.c r : ℝ) = xr S.x r - 16384 * Cell.kz S.c r := by
        change ((xr S.x r - 16384 * Cell.kz S.c r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    rw [e, div_pow]
    exact (div_le_div_of_nonneg_right d1 (by positivity)).trans (le_of_eq (by ring))
  have hδ : ∑ r ∈ range 63, (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 ≤ (((S.dn : ℝ) + 5) / 2 ^ 34) ^ 2 := by
    have := tri (by positivity) (by positivity) rs d1
    have e : ∑ r ∈ range 63, (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34 + ((xr S.x r : ℝ) / 2 ^ 34 - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 =
        ∑ r ∈ range 63, (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 := sum_congr rfl fun r _ => by ring
    rw [e] at this
    exact this.trans (le_of_eq (by ring))
  -- the force
  have f1 : ((ssq (fun r => Int.sub (Int.mul 175 (hr S.x S.m (Nat.div r 3) (Nat.mod r 3))) (Int.mul 3602879701896396800 (lz S.f r))) 63 : ℕ) : ℝ) ≤ (S.phi : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast nb a5.1
  rw [ssq_eq] at f1
  have f1 : ∑ r ∈ range 63, (7 / 4 * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) - (Cell.kz S.f r : ℝ) / 2 ^ 20) ^ 2 ≤ ((S.phi : ℝ) / (100 * 2 ^ 75)) ^ 2 := by
    have e : ∑ r ∈ range 63, (7 / 4 * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) - (Cell.kz S.f r : ℝ) / 2 ^ 20) ^ 2 =
        (∑ r ∈ range 63, ((Int.sub (Int.mul 175 (hr S.x S.m (Nat.div r 3) (Nat.mod r 3))) (Int.mul 3602879701896396800 (lz S.f r)) : ℤ) : ℝ) ^ 2) / (100 * 2 ^ 75) ^ 2 := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      change _ = ((175 * hr S.x S.m (r / 3) (r % 3) - 3602879701896396800 * Cell.kz S.f r : ℤ) : ℝ) ^ 2 / _
      rw [← div_pow]; congr 1; push_cast; ring
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right f1 (by positivity)
  have f2 := force_sum hu pr he
  rw [hx] at f2
  have f2 : ∑ r ∈ range 63, (7 / 4 * Cell.yc (force (tabC D)) r - 7 / 4 * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75)) ^ 2 ≤ (7 / 4 * (5 * ((S.e : ℝ) / 2 ^ 75))) ^ 2 := by
    have e : ∑ r ∈ range 63, (7 / 4 * Cell.yc (force (tabC D)) r - 7 / 4 * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75)) ^ 2 =
        (7 / 4) ^ 2 * ∑ r ∈ range 63, (Cell.yc (force (tabC D)) r - (hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_left f2 (by positivity)
  have f3 : ∑ r ∈ range 63, (7 / 4 * Cell.yc (force (tabC D)) r - (Cell.kz S.f r : ℝ) / 2 ^ 20) ^ 2 ≤
      ((S.phi : ℝ) / (100 * 2 ^ 75) + 7 / 4 * (5 * ((S.e : ℝ) / 2 ^ 75))) ^ 2 := by
    have := tri (by positivity) (by positivity) f1 f2
    refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) this
    ring
  have f4 : ∑ r ∈ range 63, (Cell.kz S.f r : ℝ) / 2 ^ 20 * (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ≤ ((S.gam : ℝ) + 5 * S.G) / 2 ^ 54 := by
    have u := of_decide_eq_true a10.1
    have u : ((smZ (fun r => Int.mul (lz S.f r) (dl S.x S.c r)) 63 : ℤ) : ℝ) ≤ S.gam := by exact_mod_cast u
    rw [smZ_eq, Int.cast_sum] at u
    have w : ((ssq (lz S.f) 63 : ℕ) : ℝ) ≤ (S.G : ℝ) ^ 2 := by rw [sq]; exact_mod_cast nb a10.2
    rw [ssq_eq] at w
    have w : ∑ r ∈ range 63, (Cell.kz S.f r : ℝ) ^ 2 ≤ (S.G : ℝ) ^ 2 := w
    have c := (abs_le.mp (cs (Nat.cast_nonneg S.G) (by positivity) w rs)).2
    have e : ∑ r ∈ range 63, (Cell.kz S.f r : ℝ) / 2 ^ 20 * (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) =
        1 / 2 ^ 54 * ∑ r ∈ range 63, ((Int.mul (lz S.f r) (dl S.x S.c r) : ℤ) : ℝ) +
        1 / 2 ^ 20 * ∑ r ∈ range 63, (Cell.kz S.f r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      have : ((Int.mul (lz S.f r) (dl S.x S.c r) : ℤ) : ℝ) = Cell.kz S.f r * (xr S.x r - 16384 * Cell.kz S.c r) := by
        change ((Cell.kz S.f r * (xr S.x r - 16384 * Cell.kz S.c r) : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    rw [e]
    generalize ∑ r ∈ range 63, ((Int.mul (lz S.f r) (dl S.x S.c r) : ℤ) : ℝ) = A at *
    generalize ∑ r ∈ range 63, (Cell.kz S.f r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) = B at *
    norm_num at c ⊢; linarith
  -- the comparison in coordinates
  have s0 := row_sound (D := D) (by norm_num) (bt a7.2).1 (y - tabC D)
  have s1 := row_sound (D := D) (by norm_num) (bt (bt a7.2).2).1 (y - tabC D)
  have s2 := row_sound (D := D) (by norm_num) (bt (bt a7.2).2).2 (y - tabC D)
  have el : TabOk.lam D = (S.lam : ℝ) / 2 ^ 20 := by unfold TabOk.lam; rw [hl]; push_cast; ring
  have ep : TabOk.pen D = (S.pen : ℝ) / 2 ^ 20 := by unfold TabOk.pen; rw [hp]; push_cast; ring
  rw [el, ep, soft, Fin.sum_univ_three] at nr
  have s0 : ∑ i, ⟪softV D 0 i, (y - tabC D) i⟫ = _ := s0
  have s1 : ∑ i, ⟪softV D 1 i, (y - tabC D) i⟫ = _ := s1
  have s2 : ∑ i, ⟪softV D 2 i, (y - tabC D) i⟫ = _ := s2
  rw [s0, s1, s2, ← sum_inner_yc, ← sum_sq_yc] at nr
  rw [← sum_sq_yc] at hm
  have key := flat_tab (d := Cell.yc (y - tabC D)) (δ := fun r => Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20)
    (F := fun r => 7 / 4 * Cell.yc (force (tabC D)) r) (E := 5 / 2 * (1676416224 / 10 ^ 7 - (S.E : ℝ) / 2 ^ 41))
    (by positivity : (0 : ℝ) ≤ (S.lam : ℝ) / 2 ^ 20) (by positivity : (0 : ℝ) ≤ (S.pen : ℝ) / 2 ^ 20) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hm hδ n0 n1 n2 t0 t1 t2 f3 f4 (by
      have e : ∑ r ∈ range 63, 7 / 4 * Cell.yc (force (tabC D)) r * Cell.yc (y - tabC D) r =
          7 / 4 * ∑ r ∈ range 63, Cell.yc (force (tabC D)) r * Cell.yc (y - tabC D) r := by
        rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      rw [e]
      refine nr.trans ?_
      have u : energy Y - energy (tabC D) ≤ 1676416224 / 10 ^ 7 - (S.E : ℝ) / 2 ^ 41 := by unfold U at eU; norm_num at eU ⊢; linarith
      rw [show 1 + 2 * (((75 : ℕ) : ℝ) / 100) = 5 / 2 by norm_num, show 1 + ((75 : ℕ) : ℝ) / 100 = 7 / 4 by norm_num]
      linarith) c1
  have ev : ∀ r, Cell.yc (y - tabC D) r + (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) = Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20 := fun r => by rw [yc_sub]; ring
  simp only [ev] at key
  refine ⟨hQ, stat_of hQ, ?_, ?_, ?_⟩
  · unfold Cell.TabIn
    refine key.trans (le_of_eq ?_)
    congr 1
    have p : ∀ s : ℕ, ∑ r ∈ range 63, (Cell.kz s r : ℝ) / 2 ^ 20 * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20) =
        1 / 2 ^ 20 * ∑ r ∈ range 63, (Cell.kz s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20) := fun s => by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    rw [p, p, p]
    change _ = (S.pen : ℝ) / 2 ^ 60 * ((∑ r ∈ range 63, (Cell.kz S.r0.s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 +
      ((∑ r ∈ range 63, (Cell.kz S.r1.s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 +
      ((∑ r ∈ range 63, (Cell.kz S.r2.s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 + 0)))
    ring
  · unfold Cell.InB
    have := tri (by positivity) (by positivity) hm hδ
    simp only [ev] at this
    refine this.trans ?_
    calc _ ≤ √((S.q : ℝ) / 2 ^ 40) ^ 2 := pow_le_pow_left₀ (by positivity) c2 2
      _ = _ := Real.sq_sqrt (by positivity)
  · intro k s hk
    have hk' : k < 6 := by
      by_contra c
      rw [List.getElem?_eq_none (by simpa [rows] using c)] at hk; exact absurd hk (by simp)
    rcases k with _ | _ | _ | _ | _ | _ | k
    · cases hk; exact b0
    · cases hk; exact b1
    · cases hk; exact b2
    · cases hk; exact g0
    · cases hk; exact g1
    · cases hk; exact g2
    · omega
end T21.Start
