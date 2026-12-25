import T21.FanPlane

/-! Two points cannot lie inside the same 3-cycle: numerical part. All estimates are crude, two such points would have a
distance below 0.3. -/

namespace T21.Fan
open scoped RealInnerProductSpace
noncomputable section

theorem cos_mid {s m t k : ℝ} (s0 : 0.78 ≤ s) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t < 1)
    (h : k ^ 2 * (1 - t ^ 2) ≤ 0.78 ^ 2 - t ^ 2) :
    k * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  have gap : 0 ≤ s - m * t := by nlinarith [mul_le_mul_of_nonneg_right ms t0]
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pt : 0 ≤ 1 - t ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pt]
  have a : (s ^ 2 - t ^ 2) * (1 - m ^ 2) ≤ (s - m * t) ^ 2 := by nlinarith [sq_nonneg (t - s * m)]
  have ww : 0.78 ^ 2 ≤ s ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h pm, mul_le_mul_of_nonneg_right ww pm]

/-- The lower bound for the cosine of an incidence. -/
def inc (t : ℝ) : ℝ := 0.391 + 0.82 * (0.82 - t)

theorem inc_low {s m t : ℝ} (s0 : 0.78 ≤ s) (s1 : s < 1) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0.42 ≤ t) (t1 : t ≤ 0.82) :
    inc t * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  rcases le_total (0.78 ^ 2) t with h | h
  · refine cos_near (by norm_num) s0 s1 ms m1 (by linarith) h ?_
    rw [inc]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t1), mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t1)) (sub_nonneg.mpr h)]
  · refine cos_mid s0 ms m1 (by linarith) (by linarith) ?_
    rw [inc]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0), mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0)) (sub_nonneg.mpr h),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0)) (sub_nonneg.mpr t0), mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0)) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0))]

theorem inc_far {s m t : ℝ} (s0 : 0.78 ≤ s) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t ≤ 0.42) :
    0.7205 * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t :=
  cos_mid s0 ms m1 t0 (by linarith) (by nlinarith)

/-- The bound for a plane that lies clearly above `l`. -/
theorem inc_high {s m t : ℝ} (s0 : 0.78 ≤ s) (s1 : s < 1) (ms : m ≤ 0.589 * s) (m1 : m ^ 2 < 1) (t0 : 0.42 ≤ t) (t1 : t ≤ 0.82) :
    (0.0566 + 0.82 * t) * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  rcases le_total t 0.62 with h | h
  · refine cos_mid s0 (by linarith) m1 (by linarith) (by linarith) ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t0), sq_nonneg (t * (t - 0.42))]
  · have gap : 0 ≤ s - m * t := by nlinarith
    have pm : 0 ≤ 1 - m ^ 2 := by linarith
    have pt : 0 ≤ 1 - t ^ 2 := by nlinarith
    refine abs_le_of_sq_le_sq' ?_ gap |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pt]
    have k1 : (0.0566 + 0.82 * t) ^ 2 * (1 - t ^ 2) ≤ 0.2035 := by
      have e : (0.0566 + 0.82 * t) ^ 2 * (1 - t ^ 2) = ((0.0566 + 0.82 * t) * t) * ((0.0566 + 0.82 * t) * (1 / t - t)) := by
        field_simp
      nlinarith [sq_nonneg ((t - 0.69) * (t + 0.6)), sq_nonneg (t - 0.69), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t1)]
    have k2 : 0.2035 * (1 - m ^ 2) ≤ (s - m * t) ^ 2 := by
      rcases le_total m 0 with n | n
      · have : s ≤ s - m * t := by nlinarith
        nlinarith [sq_nonneg m]
      · have a : s - 0.82 * m ≤ s - m * t := by nlinarith
        have b : 0 ≤ s - 0.82 * m := by linarith
        have c : (s - 0.82 * m) ^ 2 ≤ (s - m * t) ^ 2 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr ms) n, mul_nonneg (sub_nonneg.mpr ms) (by linarith : (0 : ℝ) ≤ s), mul_nonneg (sub_nonneg.mpr ms) (sub_nonneg.mpr ms)]
    nlinarith [mul_le_mul_of_nonneg_right k1 pm]

end
end T21.Fan
