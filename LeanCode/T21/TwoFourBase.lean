import T21.TwoFourFree
import T21.TwoFourCell

/-! The constants of the four-mark certificate, and the reduction of the obstructions to one variable. -/
noncomputable section
namespace T21.Two
open Finset Zonal

variable {D : Four}

theorem ev_head (q : Poly) : ev q 0 = (q.headD 0 : ℤ) := by cases q <;> simp

theorem rad_one (k : ℕ) (hk : k ≤ 3) (l : ℕ) (hl : l < 22) :
    4398046511104 * Zonal.D l k 1 = (((rads k).getD l []).headD 0 : ℤ) := by
  have h := isRad k l hk hl 0
  rw [ev_head] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rads_length k hk]; exact hl), Option.getD_some, h]
  norm_num

theorem heads_nonneg : ∀ l < 16, 0 ≤ (rad1.getD l []).headD 0 ∧ 0 ≤ (rad2.getD l []).headD 0 := by decide

theorem mark_cost (r0 : D.rho.getD 0 0 = 0) (rho0 : ∀ l < 16, 0 ≤ D.rho.getD l 0) (R0 : (0 : ℝ) < D.R) (S0 : (0 : ℝ) < D.S)
    {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 40000000000000000) :
    ∑ l ∈ Icc 1 15, rhoR D l * mK (bR D l) l n n 1 0 0 n ≤ (costF D : ℝ) / (4398046511104 * D.D₀) := by
  have D0 : (0 : ℝ) < D.D₀ := by simp only [Four.D₀]; push_cast; positivity
  rw [le_div_iff₀ (by positivity), costF, sumI_tab, r0, sum_mul]
  simp only [zero_mul, Int.cast_zero, zero_add]
  refine sum_le_sum fun l hl => ?_
  have l16 : l < 16 := by have := (mem_Icc.mp hl).2; omega
  have h1 := rad_one 1 (by norm_num) l (by omega)
  have h2 := rad_one 2 (by norm_num) l (by omega)
  have g1 : (0 : ℝ) ≤ ((rads 1).getD l []).headD 0 := Int.cast_nonneg (heads_nonneg l l16).1
  have g2 : (0 : ℝ) ≤ ((rads 2).getD l []).headD 0 := Int.cast_nonneg (heads_nonneg l l16).2
  have rr : (0 : ℝ) ≤ D.rho.getD l 0 := Int.cast_nonneg (rho0 l l16)
  have one : Zonal.D l 0 1 = 1 := P_one l
  rw [show rad1 = rads 1 from rfl, show rad2 = rads 2 from rfl]
  push_cast
  rw [← h1] at g1 ⊢
  rw [← h2] at g2 ⊢
  have e : rhoR D l * mK (bR D l) l n n 1 0 0 n * (4398046511104 * (D.D₀ : ℝ)) =
      D.rho.getD l 0 * (4398046511104 * (D.b0.getD l 0 * D.b0.getD l 0 : ℝ) + (n * (D.b1.getD l 0 * D.b1.getD l 0) * (4398046511104 * Zonal.D l 1 1) +
        4 * (n * n) * (D.b2.getD l 0 * D.b2.getD l 0) * (4398046511104 * Zonal.D l 2 1))) := by
    simp only [rhoR, bR, mK, mF, mFt, mFu, mFtt, mFtu, Four.D₀, one]
    push_cast
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add ?_ ?_)) rr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n1 (mul_self_nonneg _)) g1
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)) g2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul n1 n1 n0 (by norm_num : (0:ℝ) ≤ 40000000000000000)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by norm_num)

/-- The constant part of the energy inequality. -/
theorem base_value (R0 : (0 : ℝ) < D.R) (S0 : (0 : ℝ) < D.S) (P0 : (0 : ℝ) < D.P) (hm : D.m.length = 16) {B : ℝ}
    (h : 0 < 100 * (baseF D : ℝ) + 8796093022208000000000 * D.P * (100 * (D.D₀ * B))) :
    U < 17 / 2 * (17 * coefs D.P D.m 0 - ∑ l ∈ range (15+1), coefs D.P D.m l) + 68 * ((D.mu : ℝ) / D.D₀) -
      2 * ((costF D : ℝ) / (4398046511104 * D.D₀)) + B := by
  have D0 : (0 : ℝ) < D.D₀ := by simp only [Four.D₀]; push_cast; positivity
  have s : ∑ l ∈ range (15+1), coefs D.P D.m l = (sumI D.m : ℝ) / D.P := by rw [sumI_16 hm, sum_div]; rfl
  rw [s, coefs, U]
  simp only [baseF] at h
  push_cast at h
  generalize (sumI D.m : ℝ) = M at h ⊢
  generalize (D.m.getD 0 0 : ℝ) = m0 at h ⊢
  generalize (costF D : ℝ) = C at h ⊢
  have : 0 < 879609302220800000000000 * (D.P : ℝ) * D.D₀ * (17 / 2 * (17 * (m0 / D.P) - M / D.P) + 68 * ((D.mu : ℝ) / D.D₀) -
      2 * (C / (4398046511104 * D.D₀)) + B - 167.6416224) := by
    refine h.trans_eq ?_
    field_simp
    ring
  have := pos_of_mul_pos_right this (by positivity)
  linarith

/-- The bound for the second obstruction. -/
theorem y_bound {q ξ y x₁ y₁ : ℝ} (ξ0 : 0 ≤ ξ) (hx : ξ ≤ x₁) (hq : 2 * (0.3969 + ξ) ≤ q) (hq' : q ≤ 1.0404)
    (y1 : 0 < y₁) (c1 : 1.0404 * x₁^2 * (y₁ + 0.2601) < y₁^2 * (1.0404 * 0.3969 - (0.3969 + x₁)^2))
    (c2 : x₁^2 * (2 * y₁ + 0.3969 + x₁) < y₁^2 * (0.3969 - x₁))
    (hy : y^2 * (q / 4 - ξ - (q/2 - 0.3969 - ξ)^2 / q) ≤ ξ^2 * (q / 4 + y)) : y < y₁ := by
  by_contra no
  push Not at no
  have q0 : 0 < q := by linarith
  have yp : 0 < y := by linarith
  have k : q / 4 - ξ - (q/2 - 0.3969 - ξ)^2 / q = 0.3969 - (0.3969 + ξ)^2 / q := by field_simp; ring
  rw [k] at hy
  have xx : ξ^2 ≤ x₁^2 := pow_le_pow_left₀ ξ0 hx 2
  have rr : (0.3969 + ξ)^2 ≤ (0.3969 + x₁)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- replace `y` by `y₁`
  have star : y₁^2 * (0.3969 - (0.3969 + ξ)^2 / q) ≤ ξ^2 * (q / 4 + y₁) := by
    have a : y₁^2 * (q / 4 + y) ≤ y^2 * (q / 4 + y₁) := by
      have a1 : y₁^2 * (q/4) ≤ y^2 * (q/4) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y1.le no 2) (by positivity)
      have a2 : y₁ * y * y₁ ≤ y₁ * y * y := mul_le_mul_of_nonneg_left no (by positivity)
      linarith
    have b := mul_le_mul_of_nonneg_left hy (sq_nonneg y₁)
    have c := mul_le_mul_of_nonneg_left a (sq_nonneg ξ)
    have : 0 ≤ y^2 * (ξ^2 * (q / 4 + y₁) - y₁^2 * (0.3969 - (0.3969 + ξ)^2 / q)) := by linarith
    linarith [nonneg_of_mul_nonneg_right this (by positivity)]
  have star' : y₁^2 * (0.3969 * q - (0.3969 + ξ)^2) ≤ ξ^2 * (q^2 / 4 + q * y₁) := by
    have := mul_le_mul_of_nonneg_right star q0.le
    have e : y₁^2 * (0.3969 - (0.3969 + ξ)^2 / q) * q = y₁^2 * (0.3969 * q - (0.3969 + ξ)^2) := by field_simp
    rw [e] at this; linarith
  have c1' : 1.0404 * ξ^2 * (y₁ + 0.2601) < y₁^2 * (1.0404 * 0.3969 - (0.3969 + ξ)^2) := by
    have a := mul_le_mul_of_nonneg_right xx (by linarith : 0 ≤ 1.0404 * (y₁ + 0.2601))
    have b := mul_le_mul_of_nonneg_left rr (sq_nonneg y₁)
    linarith
  have c2' : ξ^2 * (2 * y₁ + 0.3969 + ξ) < y₁^2 * (0.3969 - ξ) := by
    have a := mul_le_mul xx (by linarith : 2 * y₁ + 0.3969 + ξ ≤ 2 * y₁ + 0.3969 + x₁) (by linarith) (sq_nonneg x₁)
    have b := mul_le_mul_of_nonneg_left hx (sq_nonneg y₁)
    linarith
  -- the function of `q` is concave
  set q₀ := 2 * (0.3969 + ξ) with hq0
  have g0 : 0 < y₁^2 * (0.3969 * q₀ - (0.3969 + ξ)^2) - ξ^2 * (q₀^2 / 4 + q₀ * y₁) := by
    have : 0 < (0.3969 + ξ) * (y₁^2 * (0.3969 - ξ) - ξ^2 * (2 * y₁ + 0.3969 + ξ)) := mul_pos (by linarith) (by linarith)
    refine this.trans_eq ?_
    rw [hq0]; ring
  have g1 : 0 < y₁^2 * (0.3969 * 1.0404 - (0.3969 + ξ)^2) - ξ^2 * (1.0404^2 / 4 + 1.0404 * y₁) := by linarith
  have g : (y₁^2 * (0.3969 * q - (0.3969 + ξ)^2) - ξ^2 * (q^2 / 4 + q * y₁)) * (1.0404 - q₀) =
      (1.0404 - q) * (y₁^2 * (0.3969 * q₀ - (0.3969 + ξ)^2) - ξ^2 * (q₀^2 / 4 + q₀ * y₁)) +
      (q - q₀) * (y₁^2 * (0.3969 * 1.0404 - (0.3969 + ξ)^2) - ξ^2 * (1.0404^2 / 4 + 1.0404 * y₁)) +
      ξ^2 / 4 * ((q - q₀) * (1.0404 - q) * (1.0404 - q₀)) := by ring
  have p1 : 0 ≤ 1.0404 - q := by linarith
  have p2 : 0 ≤ q - q₀ := by linarith
  have p3 : 0 ≤ 1.0404 - q₀ := by linarith
  have t1 := mul_nonneg p1 g0.le
  have t2 := mul_nonneg p2 g1.le
  have t3 : 0 ≤ ξ^2 / 4 * ((q - q₀) * (1.0404 - q) * (1.0404 - q₀)) := by positivity
  have t4 : (y₁^2 * (0.3969 * q - (0.3969 + ξ)^2) - ξ^2 * (q^2 / 4 + q * y₁)) * (1.0404 - q₀) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) p3
  have z1 : (1.0404 - q) * (y₁^2 * (0.3969 * q₀ - (0.3969 + ξ)^2) - ξ^2 * (q₀^2 / 4 + q₀ * y₁)) = 0 := by linarith
  have e1 : 1.0404 - q = 0 := (mul_eq_zero.mp z1).resolve_right g0.ne'
  have e2 : q = 1.0404 := by linarith
  rw [e2] at star'
  linarith

/-- The rows of a case give positive total contributions. -/
theorem rowsOk_sound {c : FCase} {ξ y a b : ℝ} (ha : (c.a : ℝ) / 10000 ≤ a) (ha' : a < (c.a' : ℝ) / 10000)
    (aξ : ξ ≤ 1.720348 * (a - 0.860174)) (hb : 1.720348 * (0.860174 - b) ≤ y)
    (hy : ∀ x₁ y₁ : ℝ, ξ ≤ x₁ → x₁ < 0.3969 → 0 < y₁ → 1.0404 * x₁^2 * (y₁ + 0.2601) < y₁^2 * (1.0404 * 0.3969 - (0.3969 + x₁)^2) →
      x₁^2 * (2 * y₁ + 0.3969 + x₁) < y₁^2 * (0.3969 - x₁) → y < y₁) :
    ∀ (l : List FRow) (x : ℤ), rowsOk D c x l = true → (x : ℝ) ≤ 1000000 * ξ → ∃ A B : ℤ, (A : ℝ) ≤ 1000000 * a ∧ (B : ℝ) ≤ 1000000 * b ∧
      100 * c.b ≤ B ∧ 0 < 100 * baseF D + 8796093022208000000000 * D.P * (100 * (D.pair.α + 2 * c.s₁.α + 2 * c.s₂.α + c.z.α) +
        (2 * c.s₁.γ + c.z.β) * A + (2 * c.s₂.γ + c.z.γ) * B) := by
  intro l
  induction l with
  | nil =>
    intro x h hx
    simp only [rowsOk, decide_eq_true_eq] at h
    have h : (1720348 * (100 * c.a' - 860174) : ℝ) ≤ 1000000 * x := by exact_mod_cast h
    linarith
  | cons r l ih =>
    intro x h hx
    simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, y0, x3⟩, c1, c2, hA, ⟨hB, hB'⟩, tot, rest⟩ := h
    rcases le_total (1000000 * ξ) r.x with g | g
    · have c1 : (1040400 * (r.x * r.x) * (r.y + 260100) : ℝ) < r.y * r.y * (1040400 * 396900 - (396900 + r.x) * (396900 + r.x)) := by
        exact_mod_cast c1
      have c2 : (r.x * r.x * (2 * r.y + 396900 + r.x) : ℝ) < r.y * r.y * (396900 - r.x) := by exact_mod_cast c2
      have x3 : (r.x : ℝ) < 396900 := by exact_mod_cast x3
      have y0 : (0 : ℝ) < r.y := by exact_mod_cast y0
      have hB : (1000000 * r.y : ℝ) ≤ 1720348 * (860174 - r.B) := by exact_mod_cast hB
      have := hy (r.x / 1000000) (r.y / 1000000) (by linarith) (by linarith) (by positivity) (by linarith) (by linarith)
      refine ⟨r.A, r.B, ?_, by linarith, hB', tot⟩
      rcases hA with hA | hA
      · have hA : (r.A : ℝ) ≤ 100 * c.a := by exact_mod_cast hA
        linarith
      · have hA : (1720348 * (r.A - 860174) : ℝ) ≤ 1000000 * x := by exact_mod_cast hA
        linarith
    · exact ih r.x rest g

end T21.Two
