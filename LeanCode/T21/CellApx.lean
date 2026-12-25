import T21.CellPair

/-! **The rounded coefficients of a pair**: the reciprocal chord with 50 bits, its third and fifth power by shifts. -/

namespace T21.Ref.Cell

/-- The rounded third and fifth powers of the reciprocal chord and the rounded linear coefficient. -/
theorem recip {s : ℝ} (h0 : 3 / 5 ≤ s) {u a3 b3 a5 : ℕ} {N : ℝ} (hN : N = 2 ^ 40 * s ^ 2)
    (h1 : 1393796574908084934183468428242578257575936 ≤ (u * u : ℝ) * N) (h2 : (u * u : ℝ) * N ≤ 1393796574908163946345982392040522594123776)
    (e3 : a3 = (u * u * u) / 2 ^ 98) (eb : b3 = a3 / 2 ^ 26) (e5 : a5 = (u * u * a3) / 2 ^ 126) :
    (0 ≤ 1 / s - u / 2 ^ 50 ∧ 1 / s - u / 2 ^ 50 ≤ 1 / 2 ^ 43) ∧ (0 ≤ 1 / s ^ 3 - a3 / 2 ^ 52 ∧ 1 / s ^ 3 - a3 / 2 ^ 52 ≤ 1 / 2 ^ 40) ∧
      (0 ≤ 1 / s ^ 3 - b3 / 2 ^ 26 ∧ 1 / s ^ 3 - b3 / 2 ^ 26 ≤ 1 / 2 ^ 25) ∧ (a5 : ℝ) / 2 ^ 26 ≤ 1 / s ^ 5 := by
  have s0 : 0 < s := by linarith
  set α := (u : ℝ) / 2 ^ 50 with hα
  have α0 : 0 ≤ α := by positivity
  set β := 1 / s with hβ
  have β0 : 0 < β := by positivity
  have βs : β * s = 1 := by rw [hβ]; field_simp
  have β1 : β ≤ 5 / 3 := by rw [hβ, div_le_iff₀ s0]; linarith
  have t : (u * u : ℝ) * N = 2 ^ 140 * (α * s) ^ 2 := by rw [hN, hα]; ring
  rw [t] at h1 h2
  have as0 : 0 ≤ α * s := by positivity
  have as1 : α * s ≤ 1 := by
    by_contra hc
    have hc := not_le.mp hc
    have : 1 < (α * s) ^ 2 := one_lt_pow₀ hc two_ne_zero
    have e : (2 : ℝ) ^ 140 = 1393796574908163946345982392040522594123776 := by norm_num
    rw [e] at h2
    linarith
  have as2 : 1 - 1 / 2 ^ 44 ≤ α * s := by
    by_contra hc
    have hc := not_le.mp hc
    have : (α * s) ^ 2 ≤ α * s := by rw [sq]; exact mul_le_of_le_one_left as0 as1
    have e : (2 : ℝ) ^ 140 = 1393796574908163946345982392040522594123776 := by norm_num
    have e' : (2 : ℝ) ^ 44 = 17592186044416 := by norm_num
    rw [e] at h1; rw [e'] at hc
    linarith
  have αβ : α = α * s * β := by rw [mul_assoc, mul_comm s, βs, mul_one]
  have a1 : α ≤ β := by rw [αβ]; exact mul_le_of_le_one_left β0.le as1
  have a2 : β - α ≤ 5 / 3 / 2 ^ 44 := by
    have : β - α = (1 - α * s) * β := by linear_combination (-1 : ℝ) * αβ
    rw [this]
    have h : 1 - α * s ≤ 1 / 2 ^ 44 := by linarith
    calc _ ≤ 1 / 2 ^ 44 * (5 / 3) := mul_le_mul h β1 β0.le (by positivity)
      _ = _ := by ring
  have fl : ∀ (x y : ℕ) (k : ℕ), y = x / 2 ^ k → (y : ℝ) ≤ x / 2 ^ k ∧ (x : ℝ) / 2 ^ k < y + 1 := by
    intro x y k h
    subst h
    have p : (0 : ℝ) < 2 ^ k := by positivity
    constructor
    · rw [le_div_iff₀ p]; exact_mod_cast Nat.div_mul_le_self x (2 ^ k)
    · rw [div_lt_iff₀ p]
      have := Nat.lt_div_mul_add (a := x) (Nat.two_pow_pos k)
      have : x < (x / 2 ^ k + 1) * 2 ^ k := by rw [add_mul, one_mul]; exact this
      exact_mod_cast this
  have f3 := fl _ _ _ e3
  have fb := fl _ _ _ eb
  have f5 := fl _ _ _ e5
  push_cast at f3 fb f5
  have u3 : (u : ℝ) * u * u / 2 ^ 98 = 2 ^ 52 * α ^ 3 := by rw [hα]; ring
  have u5 : (u : ℝ) * u * a3 / 2 ^ 126 = 2 ^ 26 * (α ^ 2 * (a3 / 2 ^ 52)) := by rw [hα]; ring
  rw [u3] at f3
  rw [u5] at f5
  have c1 : α ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ α0 a1 3
  have c2 : β ^ 3 - α ^ 3 ≤ 25 / 3 * (β - α) := by
    have : β ^ 3 - α ^ 3 = (β - α) * (β ^ 2 + β * α + α ^ 2) := by ring
    rw [this, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have x1 : β ^ 2 ≤ 25 / 9 := by nlinarith
    have x2 : β * α ≤ β ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left a1 β0.le
    have x3 : α ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ α0 a1 2
    linarith
  have e13 : 1 / s ^ 3 = β ^ 3 := by rw [hβ]; field_simp
  have e15 : 1 / s ^ 5 = β ^ 2 * β ^ 3 := by rw [hβ]; field_simp
  rw [e13, e15]
  have g3 : (a3 : ℝ) / 2 ^ 52 ≤ α ^ 3 := by rw [div_le_iff₀ (by positivity)]; linarith [f3.1]
  have g3' : α ^ 3 - 1 / 2 ^ 52 ≤ (a3 : ℝ) / 2 ^ 52 := by
    rw [le_div_iff₀ (by positivity)]; have := f3.2; norm_num at this ⊢; linarith
  have gb : (b3 : ℝ) / 2 ^ 26 ≤ a3 / 2 ^ 52 := by
    rw [div_le_iff₀ (by positivity)]; have := fb.1; norm_num at this ⊢; linarith
  have gb' : (a3 : ℝ) / 2 ^ 52 - 1 / 2 ^ 26 ≤ b3 / 2 ^ 26 := by
    rw [le_div_iff₀ (by positivity)]; have := fb.2; norm_num at this ⊢; linarith
  refine ⟨⟨by linarith, a2.trans (by norm_num)⟩, ⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩, ?_⟩
  · norm_num at g3' a2 ⊢; linarith
  · norm_num at g3' gb' a2 ⊢; linarith
  · rw [div_le_iff₀ (by positivity)]
    have : α ^ 2 * ((a3 : ℝ) / 2 ^ 52) ≤ β ^ 2 * β ^ 3 := mul_le_mul (pow_le_pow_left₀ α0 a1 2) (g3.trans c1) (by positivity) (by positivity)
    linarith [f5.1]

/-- **The form of a pair with rounded coefficients** is below the exact one, up to `2 ^ (-36) + 2 ^ (-18) D`. -/
theorem pair_apx {s r p q m D ε : ℝ} (h0 : 3 / 5 ≤ s) (hs2 : s ≤ 2) (hr : 3 / 5 ≤ r) (hq : 0 ≤ q) (hqD : q ≤ 2 * D) (hp : p ^ 2 ≤ s ^ 2 * q) (hm : m ^ 2 ≤ 2 * D)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2 ^ 23) {α a3 b3 a5 a8 : ℝ} (hα : 0 ≤ 1 / s - α ∧ 1 / s - α ≤ 1 / 2 ^ 43) (h3 : 0 ≤ 1 / s ^ 3 - a3 ∧ 1 / s ^ 3 - a3 ≤ 1 / 2 ^ 40)
    (hb : 0 ≤ 1 / s ^ 3 - b3 ∧ 1 / s ^ 3 - b3 ≤ 1 / 2 ^ 25) (h5 : a5 ≤ 1 / s ^ 5) (h8 : |a8 - (8 - 2 * ε) * a3| ≤ 1 / 2 ^ 50) :
    12 * α - 3 * ε * α - a8 * p + 4 * m * α + 6 * a5 * p ^ 2 - 2 * b3 * m * p + α * D - 2 * a3 * q ≤
      pf s p q m D ε - ε * (q / (s ^ 2 * r)) + (1 / 2 ^ 36 + 1 / 2 ^ 18 * D) := by
  have s0 : 0 < s := by linarith
  have r0 : 0 < r := by linarith
  have D0 : 0 ≤ D := by linarith
  have e : pf s p q m D ε = 12 * (1 / s) - 3 * ε * (1 / s) - (8 - 2 * ε) * (1 / s ^ 3) * p + 4 * m * (1 / s) + 6 * (1 / s ^ 5) * p ^ 2 -
      2 * (1 / s ^ 3) * q - 2 * (1 / s ^ 3) * m * p + 1 / s * D := by unfold pf; ring
  rw [e]
  have t1 : ε * (q / (s ^ 2 * r)) ≤ 1 / 2 ^ 23 * (10 * D) := by
    refine mul_le_mul ε1 ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have a : 9 / 25 ≤ s ^ 2 := by nlinarith
    have : 9 / 25 * (3 / 5) ≤ s ^ 2 * r := mul_le_mul a hr (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this D0]
  have p2 : p ^ 2 ≤ 8 * D := by
    have : s ^ 2 ≤ 4 := by nlinarith
    nlinarith
  generalize 1 / s = β at *
  generalize 1 / s ^ 3 = γ at *
  generalize 1 / s ^ 5 = δ at *
  have p1 : |p| ≤ 1 / 2 + 4 * D := by
    have := sq_nonneg (|p| - 1); rw [sub_sq, sq_abs] at this; linarith
  have m1 : |m| ≤ 1 / 2 + D := by
    have := sq_nonneg (|m| - 1); rw [sub_sq, sq_abs] at this; linarith
  have mp : |m * p| ≤ 4 * D := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    calc _ ≤ 2 * D * (8 * D) := mul_le_mul hm p2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have t2 : |(a8 - (8 - 2 * ε) * γ) * p| ≤ 1 / 2 ^ 36 * (1 / 2 + 4 * D) := by
    rw [abs_mul]
    refine mul_le_mul ?_ p1 (abs_nonneg _) (by positivity)
    have : a8 - (8 - 2 * ε) * γ = (a8 - (8 - 2 * ε) * a3) - (8 - 2 * ε) * (γ - a3) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    have w : |(8 - 2 * ε) * (γ - a3)| ≤ 8 * (1 / 2 ^ 40) := by
      rw [abs_mul, abs_of_nonneg h3.1, abs_of_nonneg (by norm_num at ε1 ⊢; linarith)]
      exact mul_le_mul (by linarith) h3.2 h3.1 (by norm_num)
    norm_num at w h8 ⊢; linarith
  have t3 : |m * (β - α)| ≤ (1 / 2 + D) * (1 / 2 ^ 43) := by
    rw [abs_mul, abs_of_nonneg hα.1]; exact mul_le_mul m1 hα.2 hα.1 (by positivity)
  have t4 : 0 ≤ (δ - a5) * p ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t5 : (γ - a3) * q ≤ 1 / 2 ^ 40 * (2 * D) := mul_le_mul h3.2 hqD hq (by positivity)
  have t6 : |(m * p) * (γ - b3)| ≤ 4 * D * (1 / 2 ^ 25) := by
    rw [abs_mul, abs_of_nonneg hb.1]; exact mul_le_mul mp hb.2 hb.1 (by positivity)
  have t7 : 0 ≤ (β - α) * D := mul_nonneg hα.1 D0
  have t8 : ε * (β - α) ≤ 1 / 2 ^ 23 * (1 / 2 ^ 43) := mul_le_mul ε1 hα.2 hα.1 (by positivity)
  have t2 := (abs_le.mp t2).1
  have t3 := (abs_le.mp t3).1
  have t6 := (abs_le.mp t6).2
  have t9 := hα.1
  norm_num at t1 t2 t3 t5 t6 t8 ⊢
  nlinarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, D0]

end T21.Ref.Cell
