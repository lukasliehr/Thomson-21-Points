import T21.TwoInVal

/-! The soundness of `Inn.nOk`: two planes at a common corner. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

variable {E : Inn}

theorem klow {a b a' b' u s s' k μ : ℝ} (a0 : 0 < a) (b0 : 0 < b) (hs : a ≤ s) (hs' : b ≤ s') (h1 : s ≤ a') (h1' : s' ≤ b') (u0 : 0 ≤ u)
    (c1 : u * b' ≤ a) (c2 : u * a' ≤ b) (c3 : 0.91 * u ≤ a * b) (c4 : 0.91 * (1 - u^2) ≤ a^2 + b^2 - 2 * (a * b) * u)
    (μ0 : 0 ≤ μ) (μ1 : μ ≤ 0.91) (k1 : k ≤ 1) (w : s^2 + s'^2 - 2 * (s * s') * k = μ * (1 - k^2)) (sum : 0.91 < a^2 + b^2) : u ≤ k := by
  by_contra! h
  rcases le_total k 0 with n | n
  · have p1 : a^2 + b^2 ≤ s^2 + s'^2 := by nlinarith only [hs, hs', a0, b0]
    have p2 : 0 ≤ -(s * s' * k) := by
      have : 0 ≤ s * s' := mul_nonneg (by linarith) (by linarith)
      nlinarith only [mul_nonneg this (neg_nonneg.mpr n)]
    have p3 : μ * (1 - k^2) ≤ 0.91 := by nlinarith only [μ1, mul_nonneg μ0 (sq_nonneg k)]
    linarith
  · have x1 : 2 * k * s' ≤ 2 * a := by have := mul_le_mul h.le h1' (by linarith) u0; linarith
    have x2 : 2 * k * a ≤ 2 * b := by have := mul_le_mul h.le (hs.trans h1) a0.le u0; linarith
    have p1 : 0 ≤ (s - a) * (s + a - 2 * k * s') := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (s' - b) * (s' + b - 2 * k * a) := mul_nonneg (by linarith) (by linarith)
    have m1 : a^2 + b^2 - 2 * (a * b) * k ≤ μ * (1 - k^2) := by rw [← w]; linarith
    have k2 : 0 ≤ 1 - k^2 := by nlinarith only [n, k1]
    have m2 : a^2 + b^2 - 2 * (a * b) * k ≤ 0.91 * (1 - k^2) := m1.trans (mul_le_mul_of_nonneg_right μ1 k2)
    nlinarith only [m2, c4, mul_pos (sub_pos.mpr h) (sub_pos.mpr h), mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr c3)]

theorem khigh {a' b' s s' k μ w : ℝ} (s0 : 0 ≤ s) (s0' : 0 ≤ s') (hs : s ≤ a') (hs' : s' ≤ b') (μ0 : 0.75 ≤ μ) (k0 : 0 ≤ k)
    (g0 : 0 ≤ s * s' - μ * k) (g : (s * s' - μ * k)^2 = (μ - s^2) * (μ - s'^2)) (ha : a'^2 ≤ 0.75) (hb : b'^2 ≤ 0.75)
    (h : (a' * b' - 0.75 * w)^2 ≤ (0.75 - a'^2) * (0.75 - b'^2)) : k ≤ w := by
  have e1 : s^2 ≤ a'^2 := by nlinarith only [s0, hs]
  have e2 : s'^2 ≤ b'^2 := by nlinarith only [s0', hs']
  have e : (0.75 - a'^2) * (0.75 - b'^2) ≤ (μ - s^2) * (μ - s'^2) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have f : a' * b' - 0.75 * w ≤ s * s' - μ * k := le_of_sq_le_sq (by rw [g]; exact h.trans e) g0
  have p := mul_le_mul hs hs' s0' (by linarith)
  have q := mul_le_mul_of_nonneg_right μ0 k0
  linarith

theorem two_ok (g : E.D.Good) (o : E.Ok) {a a' b b' : ℤ} {c : InCell} (h : E.nOk a a' b b' c = true) {s s' t k : ℝ}
    (a0 : 780 ≤ a) (b0 : 780 ≤ b) (s0 : (a : ℝ) ≤ 1000 * s) (s1 : 1000 * s < a') (t0 : (b : ℝ) ≤ 1000 * s') (t1 : 1000 * s' < b')
    (h0 : 0.5 ≤ t) (h1 : t < 0.82) (e1 : 2 * s^2 ≤ 1 + t) (e2 : 2 * s'^2 ≤ 1 + t) (k1 : k ≤ 0.92) (g0 : 0 ≤ s * s' - (1 + t) / 2 * k)
    (g1 : (s * s' - (1 + t) / 2 * k)^2 = ((1 + t) / 2 - s^2) * ((1 + t) / 2 - s'^2)) :
    E.chiR s t + E.chiR s' t ≤ -∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.u n s' * P n k) := by
  simp only [Inn.nOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨m1, l0, x0⟩, ⟨kl, kh⟩, h⟩ := h
  generalize hx : last c.x₀ c.cuts = x₁ at *
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (1 + t) / 2 := ⟨_, rfl⟩
  rw [← hμ] at g0 g1
  have μ0 : 0.75 ≤ μ := by linarith
  have μ1 : μ ≤ 0.91 := by linarith
  have w : s^2 + s'^2 - 2 * (s * s') * k = μ * (1 - k^2) := by
    have : μ * (s^2 + s'^2 - 2 * (s * s') * k) = μ * (μ * (1 - k^2)) := by linarith
    exact mul_left_cancel₀ (by linarith : μ ≠ 0) this
  have a0 : (780 : ℝ) ≤ a := by exact_mod_cast a0
  have b0 : (780 : ℝ) ≤ b := by exact_mod_cast b0
  have m1 : (0 : ℝ) ≤ c.m₁ := by exact_mod_cast m1
  have l0 : (0 : ℝ) ≤ x₁ := by exact_mod_cast l0
  have x0 : (0 : ℝ) ≤ c.x₀ := by exact_mod_cast x0
  simp only [kLow, decide_eq_true_eq] at kl
  obtain ⟨c0, c1, c2, c3, c4⟩ := kl
  have c0 : (0 : ℝ) ≤ 2000000 - x₁ * x₁ := by exact_mod_cast c0
  have c1 : (2000000 - x₁ * x₁) * b' ≤ (2000000 * a : ℝ) := by exact_mod_cast c1
  have c2 : (2000000 - x₁ * x₁) * a' ≤ (2000000 * b : ℝ) := by exact_mod_cast c2
  have c3 : 91 * (2000000 - x₁ * x₁) ≤ (200 * (a * b) : ℝ) := by exact_mod_cast c3
  have c4 : 91 * (4000000000000 - (2000000 - x₁ * x₁) * (2000000 - x₁ * x₁)) ≤
    (100 * (4000000 * (a * a + b * b) - 4 * (a * b) * (2000000 - x₁ * x₁)) : ℝ) := by exact_mod_cast c4
  have lo : (2000000 - x₁ * x₁ : ℝ) / 2000000 ≤ k :=
    klow (a := a / 1000) (b := b / 1000) (a' := a' / 1000) (b' := b' / 1000) (by positivity) (by positivity) (by linarith) (by linarith)
      (by linarith) (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) μ1 (by linarith) w
      (by nlinarith only [a0, b0])
  have k0 : 0 ≤ k := le_trans (by positivity) lo
  have hi : k ≤ (2000000 - c.x₀ * c.x₀ : ℝ) / 2000000 := by
    have cone : 0 ≤ (s - k * s') * (s' - k * s) := by
      have : (1 - k^2) * (s * s' - μ * k) = (s - k * s') * (s' - k * s) := by linear_combination k * w
      rw [← this]; exact mul_nonneg (by nlinarith only [k0, k1]) g0
    have sum : 0 < (s - k * s') + (s' - k * s) := by nlinarith only [k1, s0, t0, a0, b0]
    have both1 : k * s' ≤ s := by by_contra! q; nlinarith only [cone, q, sum]
    have both2 : k * s ≤ s' := by by_contra! q; nlinarith only [cone, q, sum]
    rw [le_div_iff₀ (by norm_num)]
    simp only [kHigh, Bool.or_eq_true, decide_eq_true_eq] at kh
    rcases kh with q | ⟨w0, q⟩ | ⟨w0, q⟩ | ⟨q1, q2, q⟩
    · have q : (1840000 : ℝ) ≤ 2000000 - c.x₀ * c.x₀ := by exact_mod_cast q
      linarith
    · have q : (2000000 * a' : ℝ) ≤ (2000000 - c.x₀ * c.x₀) * b := by exact_mod_cast q
      have z : k * b ≤ a' := by have := mul_le_mul_of_nonneg_left t0 k0; linarith
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < b)
      linarith
    · have q : (2000000 * b' : ℝ) ≤ (2000000 - c.x₀ * c.x₀) * a := by exact_mod_cast q
      have z : k * a ≤ b' := by have := mul_le_mul_of_nonneg_left s0 k0; linarith
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < a)
      linarith
    · have q1 : (a' : ℝ) ≤ 866 := by exact_mod_cast q1
      have q2 : (b' : ℝ) ≤ 866 := by exact_mod_cast q2
      have q : ((8 * (a' * b') - 3 * (2000000 - c.x₀ * c.x₀)) * (8 * (a' * b') - 3 * (2000000 - c.x₀ * c.x₀)) : ℝ) ≤
        64 * ((750000 - a' * a') * (750000 - b' * b')) := by exact_mod_cast q
      have := khigh (a' := a' / 1000) (b' := b' / 1000) (w := (2000000 - c.x₀ * c.x₀ : ℝ) / 2000000) (by linarith) (by linarith) (by linarith)
        (by linarith) μ0 k0 g0 g1 (by nlinarith only [q1, s1, s0, a0]) (by nlinarith only [q2, t1, t0, b0]) (by linarith)
      linarith
  obtain ⟨r, hr, r0, r1⟩ := chord_of (x := k) x0 l0 (by linarith) (by linarith)
  have G := box_sound g.hX h s0 s1 t0 t1 r0 (by rw [hx]; exact r1)
  rw [nnE_val o hr g1 (by linarith)] at G
  have K0 := o.K0
  have k2 : 0 < 1 - k^2 := by nlinarith only [k0, k1]
  have z1 : 0 ≤ (c.m₁ : ℝ) * (4000000 * ((1 - k^2) * (0.91 - μ))) :=
    mul_nonneg m1 (mul_nonneg (by norm_num) (mul_nonneg k2.le (by linarith)))
  have G := pos_of_mul_pos_right (lt_of_lt_of_le G (sub_le_self _ z1)) (by positivity)
  have e : 1000 + 1000 * t = 2000 * μ := by rw [hμ]; ring
  rw [Inn.chiR, Inn.chiR, ← add_div, div_le_iff₀ K0, e]
  linarith

end T21.Two
