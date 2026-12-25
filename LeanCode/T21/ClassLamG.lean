import T21.ClassLamS
import T21.ClassLamR

/-! # Geometry of one lane and the end of the class test -/
namespace T21.Ref.Lam
open T21.Ref.Cell

theorem geo_low {a h c c0 s0 α β : ℝ} (hc0 : 0 ≤ c0) (hs0 : 0 ≤ s0) (h1 : c0 ^ 2 + s0 ^ 2 = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h2 : α ^ 2 + β ^ 2 = 1)
    (hc : c0 ≤ c) (hc1 : c ≤ 1) (ha : α ≤ |a|) (ha1 : |a| ≤ 1) (hG : (h - c * a) ^ 2 ≤ (1 - c ^ 2) * (1 - a ^ 2)) (hp : 0 ≤ c0 * α - s0 * β) :
    (c0 * α - s0 * β) ^ 2 ≤ h ^ 2 := by
  have e1 : √(1 - α ^ 2) = β := by rw [← h2, add_sub_cancel_left, Real.sqrt_sq hβ]
  have e2 : √(1 - c0 ^ 2) = s0 := by rw [← h1, add_sub_cancel_left, Real.sqrt_sq hs0]
  have g1 : β ^ 2 = 1 - α ^ 2 := by linarith
  have g2 : s0 ^ 2 = 1 - c0 ^ 2 := by linarith
  have q := pow_le_pow_left₀ (mul_nonneg hs0 hβ) (sub_nonneg.mp hp) 2
  rw [mul_pow, mul_pow, g1, g2] at q
  have := LamR.ang_lo hG hc1 ha1 hc0 hc hα ha (by linarith)
  rw [e1, e2] at this
  have e : (c0 * α - s0 * β) ^ 2 = c0 ^ 2 * α ^ 2 + s0 ^ 2 * β ^ 2 - 2 * (c0 * s0) * (α * β) := by ring
  rw [e, g1, g2]
  linarith

theorem geo_up {a h c c0 s0 α β : ℝ} (hc0 : 0 ≤ c0) (hs0 : 0 ≤ s0) (h1 : c0 ^ 2 + s0 ^ 2 = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h2 : α ^ 2 + β ^ 2 = 1)
    (hc : c0 ≤ c) (hc1 : c ≤ 1) (ha : |a| ≤ α) (hG : (h - c * a) ^ 2 ≤ (1 - c ^ 2) * (1 - a ^ 2)) (hp : α ≤ c0) :
    h ^ 2 ≤ (c0 * α + s0 * β) ^ 2 := by
  have e1 : √(1 - α ^ 2) = β := by rw [← h2, add_sub_cancel_left, Real.sqrt_sq hβ]
  have e2 : √(1 - c0 ^ 2) = s0 := by rw [← h1, add_sub_cancel_left, Real.sqrt_sq hs0]
  have g1 : β ^ 2 = 1 - α ^ 2 := by linarith
  have g2 : s0 ^ 2 = 1 - c0 ^ 2 := by linarith
  have := LamR.ang_up hG hc1 hc ha hp
  rw [e1, e2] at this
  have e : (c0 * α + s0 * β) ^ 2 = c0 ^ 2 * α ^ 2 + s0 ^ 2 * β ^ 2 + 2 * (c0 * s0) * (α * β) := by ring
  rw [e, g1, g2]
  linarith

theorem le_cd {a b : ℕ} (hb : 1 ≤ b) : (a : ℝ) / b ≤ (cd a b : ℕ) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ b0]
  have : a ≤ cd a b * b := by
    show a ≤ (a + (b - 1)) / b * b
    have := Nat.div_add_mod (a + (b - 1)) b
    have := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm]
    omega
  exact_mod_cast this

/-- The second case: `K ≤ τ` and `8 δ + 2 K ≤ τ`. -/
theorem om_two {δ k K τ ω : ℝ} (h0 : 0 ≤ ω) (h2 : ω ≤ 2) (ht : 0 ≤ τ) (hk : k ≤ K) (h1 : K ≤ τ) (h : 8 * δ + 2 * K ≤ τ) : 2 * δ * ω ^ 2 + ω * k ≤ τ := by
  have a := mul_le_mul_of_nonneg_right h (sq_nonneg ω)
  have b := mul_le_mul_of_nonneg_left hk h0
  have c : 0 ≤ ω * (2 - ω) := mul_nonneg h0 (by linarith)
  have d := mul_le_mul_of_nonneg_right h1 c
  have e := mul_nonneg ht (sq_nonneg (ω - 2))
  linarith

set_option maxRecDepth 8000 in
theorem om_end {s1 s2 t v8 v9 v10 v11 v12 : ℕ} {F s w ρ f ω : ℝ} (h1 : 1 ≤ s1) (h2 : 1 ≤ s2) (ht : 1 ≤ t) (hs : (s1 : ℝ) / 2 ^ 32 ≤ s) (hs' : s ≤ (s2 : ℝ) / 2 ^ 32)
    (hl : 2 ^ 26 * lam w ρ ≤ (v8 : ℝ) - v9) (hk : 2 ^ 26 * kap w ρ ≤ (v10 : ℝ) - v11) (hq : v10 * v10 ≤ v12 * 67108864) (hF : F ≤ 2 ^ 52 * f ^ 2)
    (h0 : 0 ≤ ω) (h3 : ω ≤ 2)
    (H : ((cd (2 ^ 186) (s1 ^ 5) * v8 + cd (2 ^ 243) (s1 ^ 6 * t) * v12 : ℕ) : ℝ) ≤ F + ((2 ^ 186 / s2 ^ 5 * v9 : ℕ) : ℝ) ∨
      v10 ≤ s1 ^ 3 * t / 2 ^ 100 ∧
        ((cd (2 ^ 186) (s1 ^ 5) * v8 + cd (2 ^ 118) (s1 ^ 3) * v10 : ℕ) : ℝ) ≤ F + ((2 ^ 186 / s2 ^ 5 * v9 + (2 ^ 118 / s2 ^ 3 * v11 + 131072 * t) : ℕ) : ℝ)) :
    2 * (lam w ρ / s ^ 5 - f ^ 2) * ω ^ 2 + ω * kap w ρ / (4 * s ^ 3) ≤ (t : ℝ) / 2 ^ 32 := by
  have p1 : (0 : ℝ) < s1 := by exact_mod_cast h1
  have p2 : (0 : ℝ) < s2 := by exact_mod_cast h2
  have pt : (0 : ℝ) < t := by exact_mod_cast ht
  have q1 : (0 : ℝ) < (s1 : ℝ) / 2 ^ 32 := by positivity
  have hq' : (v10 : ℝ) * v10 ≤ v12 * 67108864 := by exact_mod_cast hq
  have n8 : (0 : ℝ) ≤ v8 := Nat.cast_nonneg _
  have n9 : (0 : ℝ) ≤ v9 := Nat.cast_nonneg _
  have n10 : (0 : ℝ) ≤ v10 := Nat.cast_nonneg _
  have n11 : (0 : ℝ) ≤ v11 := Nat.cast_nonneg _
  have n12 : (0 : ℝ) ≤ v12 := Nat.cast_nonneg _
  have a1 := LamR.over_pow (x := lam w ρ) (p := v8 / 2 ^ 26) (n := v9 / 2 ^ 26) 5 (by linarith) (by positivity) (by positivity) q1 hs hs'
  have a2 := LamR.over_pow (x := kap w ρ) (p := v10 / 2 ^ 26) (n := v11 / 2 ^ 26) 3 (by linarith) (by positivity) (by positivity) q1 hs hs'
  have c1 := mul_le_mul_of_nonneg_right (le_cd (a := 2 ^ 186) (Nat.one_le_pow 5 s1 h1)) n8
  have c2 := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := 2 ^ 186) (n := s2 ^ 5)) n9
  have c3 := mul_le_mul_of_nonneg_right (le_cd (a := 2 ^ 118) (Nat.one_le_pow 3 s1 h1)) n10
  have c4 := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := 2 ^ 118) (n := s2 ^ 3)) n11
  have c5 := mul_le_mul_of_nonneg_right (le_cd (a := 2 ^ 243) (Nat.mul_pos (Nat.pow_pos (n := 6) h1) ht)) n12
  push_cast at c1 c2 c3 c4 c5
  have e1 : (v8 : ℝ) / 2 ^ 26 / (s1 / 2 ^ 32) ^ 5 = 2 ^ 186 / (s1 : ℝ) ^ 5 * v8 / 2 ^ 52 := by field_simp
  have e2 : (v9 : ℝ) / 2 ^ 26 / (s2 / 2 ^ 32) ^ 5 = 2 ^ 186 / (s2 : ℝ) ^ 5 * v9 / 2 ^ 52 := by field_simp
  have e3 : (v10 : ℝ) / 2 ^ 26 / (s1 / 2 ^ 32) ^ 3 = 2 ^ 118 / (s1 : ℝ) ^ 3 * v10 / 2 ^ 48 := by field_simp
  have e4 : (v11 : ℝ) / 2 ^ 26 / (s2 / 2 ^ 32) ^ 3 = 2 ^ 118 / (s2 : ℝ) ^ 3 * v11 / 2 ^ 48 := by field_simp
  rw [e1, e2] at a1
  rw [e3, e4] at a2
  have ek : ω * kap w ρ / (4 * s ^ 3) = ω * (kap w ρ / s ^ 3 / 4) := by
    rw [div_div, mul_comm (s ^ 3), mul_div_assoc]
  rw [ek]
  rcases H with H | ⟨H0, H⟩
  · push_cast at H
    refine LamR.om_le (K := 2 ^ 118 / (s1 : ℝ) ^ 3 * v10 / 2 ^ 48 / 4) (L := 2 ^ 186 / (s1 : ℝ) ^ 5 * v8 / 2 ^ 52 - 2 ^ 186 / (s2 : ℝ) ^ 5 * v9 / 2 ^ 52) (F := f ^ 2)
      h0 h3 (by positivity) (by linarith) ?_ (Or.inr ⟨by positivity, ?_⟩)
    · have : 0 ≤ 2 ^ 118 / (s2 : ℝ) ^ 3 * v11 / 2 ^ 48 := by positivity
      linarith
    · have x : (2 ^ 118 / (s1 : ℝ) ^ 3 * v10 / 2 ^ 48 / 4) ^ 2 = 2 ^ 136 / (s1 : ℝ) ^ 6 * (v10 * v10) := by field_simp; ring
      have y : 2 ^ 136 / (s1 : ℝ) ^ 6 * (v12 * 67108864) = 8 * ((t : ℝ) / 2 ^ 32) * (2 ^ 243 / ((s1 : ℝ) ^ 6 * t) * v12 / 2 ^ 52) := by field_simp; ring
      rw [x]
      refine (mul_le_mul_of_nonneg_left hq' (by positivity)).trans ?_
      rw [y]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
  · push_cast at H
    refine om_two (K := (2 ^ 118 / (s1 : ℝ) ^ 3 * v10 / 2 ^ 48 - 2 ^ 118 / (s2 : ℝ) ^ 3 * v11 / 2 ^ 48) / 4) h0 h3 (by positivity) (by linarith) ?_ (by linarith)
    have x : ((v10 * 2 ^ 100 : ℕ) : ℝ) ≤ ((s1 ^ 3 * t : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).mp H0
    push_cast at x
    have y : 2 ^ 118 / (s1 : ℝ) ^ 3 * v10 / 2 ^ 48 / 4 = v10 * 2 ^ 100 / (s1 ^ 3 * 2 ^ 32) := by field_simp; ring
    have z : (v10 : ℝ) * 2 ^ 100 / (s1 ^ 3 * 2 ^ 32) ≤ t / 2 ^ 32 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have : 0 ≤ 2 ^ 118 / (s2 : ℝ) ^ 3 * v11 / 2 ^ 48 := by positivity
    linarith
end T21.Ref.Lam
