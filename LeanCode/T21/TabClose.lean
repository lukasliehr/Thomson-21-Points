import T21.RefTab

/-! The interval of a chord for any configuration of unit vectors close to the integer table. -/

namespace T21.Ref.Cert
open Finset
open scoped RealInnerProductSpace
variable {D : Dat}

private theorem sq_near {x y u v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |2 ^ 34 * x - u| ≤ 1) (hv : |2 ^ 34 * y - v| ≤ 1) :
    |2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2| ≤ 2 ^ 38 := by
  have a : |2 ^ 34 * (x - y) - (u - v)| ≤ 2 := by
    rw [show 2 ^ 34 * (x - y) - (u - v) = (2 ^ 34 * x - u) - (2 ^ 34 * y - v) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have b : |2 ^ 34 * (x - y) + (u - v)| ≤ 2 ^ 36 + 2 := by
    rw [show 2 ^ 34 * (x - y) + (u - v) = 2 ^ 35 * x + -(2 ^ 35 * y) + -(2 ^ 34 * (x - y) - (u - v)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 35)]
    linarith
  rw [show 2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2 = (2 ^ 34 * (x - y) - (u - v)) * (2 ^ 34 * (x - y) + (u - v)) by ring, abs_mul]
  calc _ ≤ 2 * (2 ^ 36 + 2 : ℝ) := mul_le_mul a b (abs_nonneg _) (by norm_num)
    _ ≤ 2 ^ 38 := by norm_num

/-- The interval of a chord. -/
theorem chord_close {X : Config} {i j : Fin 21} (i0 : Close (xP D i) (X i)) (j0 : Close (xP D j) (X j)) (ui : ‖X i‖ = 1) (uj : ‖X j‖ = 1) (c : chordOk D i j = true) :
    (sN D (cls D i j) : ℝ) < 2 ^ 20 * chord X i j ∧ 2 ^ 20 * chord X i j < sN D (cls D i j) + 2 := by
  unfold chordOk at c
  rw [frcN_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
  generalize sN D (cls D i j) = S at c ⊢
  obtain ⟨c1, c2⟩ := c
  have e : ((sqd D i j : ℤ) : ℝ) = ((xP D i).x - (xP D j).x : ℝ) ^ 2 + ((xP D i).y - (xP D j).y) ^ 2 + ((xP D i).z - (xP D j).z) ^ 2 := by
    rw [sqd, sq3_cast]
    have s : ∀ a b : ℤ, intAr.sub a b = a - b := fun _ _ => rfl
    simp only [sub3, s]
    push_cast; rfl
  have c1' : (S : ℝ) ^ 2 * 2 ^ 28 + 2 ^ 40 ≤ sqd D i j := by
    have : (((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) ≤ sqd D i j := c1
    have : ((((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) : ℝ) ≤ sqd D i j := by exact_mod_cast this
    push_cast at this; linarith
  have c2' : (sqd D i j : ℝ) + 2 ^ 40 ≤ (S + 2 : ℝ) ^ 2 * 2 ^ 28 := by
    have : (sqd D i j + 1099511627776 : ℤ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := c2
    have : ((sqd D i j + 1099511627776 : ℤ) : ℝ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨i0, i1, i2⟩ := i0
  obtain ⟨j0, j1, j2⟩ := j0
  have ai := abs_unit ui
  have aj := abs_unit uj
  have n := norm_xyz (X i - X j)
  simp only [PiLp.sub_apply] at n
  have s0 := abs_le.mp (sq_near (ai 0) (aj 0) i0 j0)
  have s1 := abs_le.mp (sq_near (ai 1) (aj 1) i1 j1)
  have s2 := abs_le.mp (sq_near (ai 2) (aj 2) i2 j2)
  have q : 2 ^ 68 * chord X i j ^ 2 = 2 ^ 68 * ((X i 0 - X j 0) ^ 2 + (X i 1 - X j 1) ^ 2 +
    (X i 2 - X j 2) ^ 2) := by rw [← n]; rfl
  have nn : 0 ≤ chord X i j := norm_nonneg _
  rw [e] at c1' c2'
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith

end T21.Ref.Cert
