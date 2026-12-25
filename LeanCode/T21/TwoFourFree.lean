import T21.TwoFourPair

/-! Soundness of the checks of `TwoFour.lean` for the free points, the costs of the marks and the constants. -/
noncomputable section
namespace T21.Two
open Finset Zonal

variable {D : Four}

theorem serD_scale (k : ℕ) (c : ℤ) (f : List ℤ) (t : ℝ) :
    serD k (scaleL c f) t = c * ∑ l ∈ Icc 1 15, (f.getD l 0 : ℝ) * Zonal.D l k t := by
  rw [serD, scaleL, tab_length, sum_range_succ', sum_Icc_shift, tab_getD (by norm_num), if_pos rfl, mul_sum]
  simp only [Int.cast_zero, zero_mul, add_zero]
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega), if_neg (by omega)]; push_cast; ring

theorem scale_length (c : ℤ) (f : List ℤ) : (scaleL c f).length ≤ 22 := by rw [scaleL, tab_length]; norm_num

def zR (D : Four) (k j : ℕ) (t : ℝ) : ℝ := ∑ l ∈ Icc 1 15, bR D l j * Zonal.D l k t

/-- The quadratic function of a free point is positive. -/
theorem quad_free {A B d T k w s : ℝ} (T0 : 0 ≤ T) (k0 : 0 ≤ k) (h1 : 0 < d + k) (h2 : B^2 < 4 * (A - k * T) * (d + k))
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (hw : w^2 ≤ s * T) : 0 < A + B * w + d * w^2 + (1 - s) * T * d / 2 := by
  have a : 0 < 4 * (d + k) * (A + B * w + d * w^2 - k * (T - w^2)) := by nlinarith [sq_nonneg (2 * (d + k) * w + B)]
  have b := pos_of_mul_pos_right a (by linarith)
  have c : 0 ≤ (1 - s) * T * (k + d / 2) := mul_nonneg (mul_nonneg (by linarith) T0) (by linarith)
  have e := mul_le_mul_of_nonneg_left hw k0
  nlinarith

theorem four_sum (n t u : ℝ) : ∑ l ∈ Icc 1 15, mF (bR D l) l n t u =
    zR D 0 0 t + u * zR D 1 1 t + (2*u^2 - n*(1-t^2)) * zR D 2 2 t := by
  simp only [zR, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by simp only [mF]; ring

theorem piece_sound (hX : D.X2 = 2 * D.H2) (R0 : (0 : ℝ) < D.R) (S0 : (0 : ℝ) < D.S) :
    ∀ (l : List FPiece) (x : ℤ), freeGo D (freeA (pk D.X2) D (linO (pk D.X2) (scaleL 1 D.b0) rad0) (linO (pk D.X2) (scaleL 40000000000000000 D.b2) rad2))
    (freeB (pk D.X2) D (linO (pk D.X2) (scaleL 200000000 D.b1) rad1))
    (linO (pk D.X2) (scaleL 40000000000000000 D.b2) rad2) x l = true → ∀ r t : ℝ, 0 < r → (x : ℝ) ≤ 8000 * r → (l = [] → (x : ℝ) < 8000 * r) → r ≤ 2 → t = 1 - r^2/2 →
    ∃ k : ℝ, 0 ≤ k ∧ 0 < 80000000000000000 * zR D 2 2 t + k ∧
      ((D.c : ℝ) / D.D₀ * 200000000 / r^3 + 200000000 * zR D 1 1 t)^2 <
        4 * ((1 / r + zR D 0 0 t - (1-t^2) * 40000000000000000 * zR D 2 2 t - (D.mu : ℝ) / D.D₀) - k * (1-t^2)) *
          (80000000000000000 * zR D 2 2 t + k) := by
  have D0 : (0 : ℝ) < D.D₀ := by simp only [Four.D₀]; push_cast; positivity
  intro l
  induction l with
  | nil =>
    intro x h r t _ _ h0 h2 _
    simp only [freeGo, beq_iff_eq] at h
    have h0 := h0 rfl
    rw [h] at h0; push_cast at h0; linarith
  | cons c l ih =>
    intro x h r t r0 h0 _ h2 ht
    simp only [freeGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨k0, _⟩, g1, g2, g3⟩ := h
    rcases le_or_gt (8000 * r) c.y with g | g
    · have z0 := Rel.lin D.X2 (scaleL 1 D.b0) rad0
      have z1 := Rel.lin D.X2 (scaleL 200000000 D.b1) rad1
      have z2 := Rel.lin D.X2 (scaleL 40000000000000000 D.b2) rad2
      have s := sem_pk D.X2
      have T4 := s.of [0, 0, 4, 0, -1]
      have a := s.add (s.of [17592186044416 * D.D₀]) (s.mul (s.of [0, 1]) (s.add (s.smul (4 * (D.R * D.S)) z0)
        (s.add (s.smul (-(D.R * D.S)) (s.mul T4 z2)) (s.of [-(17592186044416 * D.mu)]))))
      have b := s.add (s.of [4398046511104 * (200000000 * D.c)]) (s.mul (s.of [0, 0, 0, D.R * D.S]) z1)
      have d := s.add (s.smul (2 * (D.R * D.S)) z2) (s.of [4398046511104 * c.k])
      have q := s.add (s.mul (s.mul (s.of [0, 0, 0, 0, 0, 1]) (s.add a (s.mul (s.of [0, -(4398046511104 * c.k)]) T4))) d)
        (s.smul (-1) (s.mul b b))
      have p1 := Rel.posOn hX d (by norm_num) g1 (x := r) (by push_cast; exact h0) (by simp only [last]; push_cast; exact g)
      have p2 := Rel.posOn hX q (by norm_num) g2 (x := r) (by push_cast; exact h0) (by simp only [last]; push_cast; exact g)
      rw [show rad0 = rads 0 from rfl, show rad1 = rads 1 from rfl, show rad2 = rads 2 from rfl] at p2
      rw [show rad2 = rads 2 from rfl] at p1
      simp only [lin_rad 0 (by norm_num) _ (scale_length _ _), lin_rad 1 (by norm_num) _ (scale_length _ _),
        lin_rad 2 (by norm_num) _ (scale_length _ _), ← ht, serD_scale, ev_cons, ev_nil, id] at p1 p2
      have y0 : ∑ l ∈ Icc 1 15, (D.b0.getD l 0 : ℝ) * Zonal.D l 0 t = D.S * zR D 0 0 t := by
        simp only [zR, bR, mul_sum]; exact sum_congr rfl fun l _ => by field_simp
      have y1 : ∑ l ∈ Icc 1 15, (D.b1.getD l 0 : ℝ) * Zonal.D l 1 t = D.S * zR D 1 1 t := by
        simp only [zR, bR, mul_sum]; exact sum_congr rfl fun l _ => by field_simp
      have y2 : ∑ l ∈ Icc 1 15, (D.b2.getD l 0 : ℝ) * Zonal.D l 2 t = D.S * zR D 2 2 t := by
        simp only [zR, bR, mul_sum]; exact sum_congr rfl fun l _ => by field_simp
      rw [y2] at p1
      rw [y0, y1, y2] at p2
      have E : (D.D₀ : ℝ) = D.R * (D.S * D.S) := by simp only [Four.D₀]; push_cast; ring
      have T : 4 * (1 - t^2) = 4 * r^2 - r^4 := by rw [ht]; ring
      refine ⟨(c.k : ℝ) / D.D₀, div_nonneg (by exact_mod_cast k0) D0.le, ?_, ?_⟩
      · have : 0 < 4398046511104 * (D.D₀ : ℝ) * (80000000000000000 * zR D 2 2 t + (c.k : ℝ) / D.D₀) := by
          refine p1.trans_eq ?_
          push_cast; rw [E]; field_simp; ring
        exact pos_of_mul_pos_right this (by positivity)
      · generalize zR D 0 0 t = Z0 at p2 ⊢
        generalize zR D 1 1 t = Z1 at p2 ⊢
        generalize zR D 2 2 t = Z2 at p2 ⊢
        have T' : 1 - t^2 = (4 * r^2 - r^4) / 4 := by linarith
        have : 0 < (4398046511104 * (D.D₀ : ℝ))^2 * r^6 * (4 * ((1 / r + Z0 - (1-t^2) * 40000000000000000 * Z2 - (D.mu : ℝ) / D.D₀) -
            (c.k : ℝ) / D.D₀ * (1-t^2)) * (80000000000000000 * Z2 + (c.k : ℝ) / D.D₀) -
            ((D.c : ℝ) / D.D₀ * 200000000 / r^3 + 200000000 * Z1)^2) := by
          refine p2.trans_eq ?_
          push_cast; rw [T', E]; field_simp; ring
        have := pos_of_mul_pos_right this (by positivity)
        linarith
    · exact ih c.y g3 r t r0 g.le (fun _ => g) h2 ht

/-- The condition for a free point and one mark. -/
theorem free_sound (hX : D.X2 = 2 * D.H2) (R0 : (0 : ℝ) < D.R) (S0 : (0 : ℝ) < D.S) (h : freeOk D = true)
    {r t n u : ℝ} (r0 : 0.63 ≤ r) (r2 : r ≤ 2) (ht : t = 1 - r^2/2) (n0 : 0 ≤ n) (n1 : n ≤ 40000000000000000) (hu : u^2 ≤ n * (1 - t^2)) :
    (D.mu : ℝ) / D.D₀ ≤ r⁻¹ + (D.c : ℝ) / D.D₀ * (u * r⁻¹^3) + ∑ l ∈ Icc 1 15, mF (bR D l) l n t u := by
  have rp : 0 < r := by linarith
  have ne : D.free = [] → ((5040 : ℤ) : ℝ) < 8000 * r := by
    intro e
    rw [freeOk, e] at h
    simp [freeGo] at h
  obtain ⟨k, k0, a, b⟩ := piece_sound hX R0 S0 _ _ h r t rp (by push_cast; linarith) ne r2 ht
  have T0 : 0 ≤ 1 - t^2 := by
    have : 1 - t^2 = r^2 * (4 - r^2) / 4 := by rw [ht]; ring
    rw [this]; have : 0 ≤ 4 - r^2 := by nlinarith
    positivity
  have := quad_free (w := u / 200000000) (s := n / 40000000000000000) T0 k0 a b (by positivity)
    (by rw [div_le_one (by norm_num)]; exact n1) (by rw [div_pow]; linarith)
  rw [four_sum]
  have e : 1 / r + zR D 0 0 t - (1-t^2) * 40000000000000000 * zR D 2 2 t - (D.mu : ℝ) / D.D₀ +
      ((D.c : ℝ) / D.D₀ * 200000000 / r^3 + 200000000 * zR D 1 1 t) * (u / 200000000) +
      80000000000000000 * zR D 2 2 t * (u / 200000000)^2 +
      (1 - n / 40000000000000000) * (1-t^2) * (80000000000000000 * zR D 2 2 t) / 2 =
    r⁻¹ + (D.c : ℝ) / D.D₀ * (u * r⁻¹^3) + (zR D 0 0 t + u * zR D 1 1 t + (2*u^2 - n*(1-t^2)) * zR D 2 2 t) - (D.mu : ℝ) / D.D₀ := by
    field_simp; ring
  rw [e] at this
  linarith

end T21.Two
