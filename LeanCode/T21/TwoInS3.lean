import T21.TwoInVal

/-! The soundness of `Inn.pOk`: a plane and the opposite corner. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

variable {E : Inn}

theorem opp_ok (g : E.D.Good) (o : E.Ok) {a a' b b' : ℤ} {c : InCell} (h : E.pOk a a' b b' c = true) {s t h' : ℝ}
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s0 : (a : ℝ) ≤ 1000 * s) (s1 : 1000 * s < a') (t0 : (b : ℝ) ≤ 1000 * t) (t1 : 1000 * t < b') (sl : s < 1)
    (tl : t < 1) (g1 : (s * t - h')^2 ≤ (1 - s^2) * (1 - t^2)) (g0 : 0 ≤ s * t - h')
    (g2 : 0.8649 * ((1 - s^2) * (1 - t^2)) ≤ (s * t - h')^2) (a1 : a' ≤ 1000) (b1 : b' ≤ 1000) :
    E.psiR s + E.oppR t ≤ -∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t h' s) := by
  simp only [Inn.pOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨m1, m2, l0, x0, q0, q1, w1⟩, h⟩ := h
  generalize hx : last c.x₀ c.cuts = x₁ at *
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast a0
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast b0
  have a1 : (a' : ℝ) ≤ 1000 := by exact_mod_cast a1
  have b1 : (b' : ℝ) ≤ 1000 := by exact_mod_cast b1
  have m1 : (0 : ℝ) ≤ c.m₁ := by exact_mod_cast m1
  have m2 : (0 : ℝ) ≤ c.m₂ := by exact_mod_cast m2
  have l0 : (0 : ℝ) ≤ x₁ := by exact_mod_cast l0
  have x0 : (0 : ℝ) ≤ c.x₀ := by exact_mod_cast x0
  have q0 : (0 : ℝ) ≤ 2 * (a * b) - (2000000 - x₁ * x₁) := by exact_mod_cast q0
  have q1 : (4 * ((1000000 - a * a) * (1000000 - b * b)) : ℝ) ≤ (2 * (a * b) - (2000000 - x₁ * x₁)) * (2 * (a * b) - (2000000 - x₁ * x₁)) := by
    exact_mod_cast q1
  have w1 : (10000 * ((2 * (a' * b') - (2000000 - c.x₀ * c.x₀)) * (2 * (a' * b') - (2000000 - c.x₀ * c.x₀))) : ℝ) ≤
      34596 * ((1000000 - a' * a') * (1000000 - b' * b')) := by exact_mod_cast w1
  have sp : 0 ≤ s := by linarith
  have tp : 0 ≤ t := by linarith
  have up : (1 - s^2) * (1 - t^2) ≤ (1000000 - a * a) * (1000000 - b * b) / 1000000000000 := by
    have e1 : 1 - s^2 ≤ (1000000 - a * a) / 1000000 := by nlinarith only [s0, a0]
    have e2 : 1 - t^2 ≤ (1000000 - b * b) / 1000000 := by nlinarith only [t0, b0]
    refine (mul_le_mul e1 e2 (by nlinarith only [tp, tl]) (by nlinarith only [e1, sp, sl])).trans_eq (by ring)
  have dn : (1000000 - a' * a') * (1000000 - b' * b') / 1000000000000 ≤ (1 - s^2) * (1 - t^2) := by
    have e1 : (1000000 - a' * a') / 1000000 ≤ 1 - s^2 := by nlinarith only [s1, sp]
    have e2 : (1000000 - b' * b') / 1000000 ≤ 1 - t^2 := by nlinarith only [t1, tp]
    refine le_trans (le_of_eq (by ring)) (mul_le_mul e1 e2 (div_nonneg (by nlinarith only [b1, t1, tp]) (by norm_num)) (by nlinarith only [sp, sl]))
  have pl : (a * b : ℝ) ≤ 1000000 * (s * t) := by have := mul_le_mul s0 t0 b0 (by linarith); linarith
  have pu : 1000000 * (s * t) ≤ (a' * b' : ℝ) := by have := mul_le_mul s1.le t1.le (by linarith) (by linarith); linarith
  have lo : 2000000 - 2000000 * h' ≤ (x₁ : ℝ) * x₁ := by
    have : 2 * (1000000 * (s * t - h')) ≤ 2 * (a * b) - (2000000 - x₁ * x₁) := by
      refine le_of_sq_le_sq ?_ q0
      nlinarith only [g1, up, q1]
    linarith
  have hi : (c.x₀ : ℝ) * c.x₀ ≤ 2000000 - 2000000 * h' := by
    have : 2 * (a' * b') - (2000000 - c.x₀ * c.x₀) ≤ 2 * (1000000 * (s * t - h')) := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith only [g2, dn, w1]
    linarith
  obtain ⟨r, hr, r0, r1⟩ := chord_of x0 l0 hi lo
  have G := box_sound g.hX h s0 s1 t0 t1 r0 (by rw [hx]; exact r1)
  rw [npE_val o hr] at G
  have K0 := o.K0
  have z1 : 0 ≤ (c.m₁ : ℝ) * (1000000000000 * ((1 - s^2) * (1 - t^2) - (s * t - h')^2)) := mul_nonneg m1 (by linarith)
  have z2 : 0 ≤ (c.m₂ : ℝ) * (10000000000000000 * ((s * t - h')^2 - 0.8649 * ((1 - s^2) * (1 - t^2)))) := mul_nonneg m2 (by linarith)
  rw [Inn.psiR, Inn.oppR, ← add_div, div_le_iff₀ K0]
  linarith

end T21.Two
