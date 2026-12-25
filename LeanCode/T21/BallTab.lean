import T21.BallTabK
import T21.BallGlue
import T21.RefTab

/-! **The ten start balls** and rounded products of their tables. -/

namespace T21.Glue
open Finset T21.Ref T21.Ref.Cert
open scoped RealInnerProductSpace

/-- The start balls in the order `Z`, `T`, `W1`, `W2`, `V1`, …, `V6`: the table and the bound of the squared Gram distance, `r² + 10 ^ (-6)`. -/
noncomputable def T (t : Fin 10) : Ball := ⟨tabC (datX (tx t)), (tr t : ℝ) ^ 2 / 10 ^ 8 + 1 / 10 ^ 6⟩

/-- The rounded products, unit `2 ^ (-40)`. -/
noncomputable def cT (t : Fin 10) (i j : Label) : ℝ := (tcZ t i j : ℝ) / 2 ^ 40

theorem tabChk_all (t : Fin 10) : tabChk t = true := by
  obtain ⟨t, ht⟩ := t
  interval_cases t
  exacts [tabChk0, tabChk1, tabChk2, tabChk3, tabChk4, tabChk5, tabChk6, tabChk7, tabChk8, tabChk9]

theorem allN_sound {f : ℕ → Bool} {n : ℕ} (h : allN f n = true) {k : ℕ} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : (f n && allN f n) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with c | c
    · exact ih h.2 c
    · rw [c]; exact h.1

theorem T_unitOk (t : Fin 10) (i : Label) : unitOk (datX (tx t)) i = true :=
  ((Bool.and_eq_true _ _).mp (allN_sound (tabChk_all t) i.isLt)).1

theorem T_norm (t : Fin 10) (i : Label) : ‖(T t).X i‖ = 1 := tab_unit (T_unitOk t i)

/-- The products of the tables: `2 ^ (-31)` is the error. -/
theorem T_prod (t : Fin 10) (i j : Label) : |⟪(T t).X i, (T t).X j⟫ - cT t i j| ≤ 1 / 2 ^ 31 := by
  have h := allN_sound ((Bool.and_eq_true _ _).mp (allN_sound (tabChk_all t) i.isLt)).2 j.isLt
  set D := datX (tx t)
  have ui := T_unitOk t i
  have uj := T_unitOk t j
  unfold prOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have e : Int.sub (Int.add (Int.mul (xP D i).x (xP D j).x) (Int.add (Int.mul (xP D i).y (xP D j).y) (Int.mul (xP D i).z (xP D j).z))) (Int.mul (tcZ t i j) 268435456) =
    (xP D i).x * (xP D j).x + ((xP D i).y * (xP D j).y + (xP D i).z * (xP D j).z) - tcZ t i j * 268435456 := rfl
  have h1 : -134217729 ≤ (xP D i).x * (xP D j).x + ((xP D i).y * (xP D j).y + (xP D i).z * (xP D j).z) - tcZ t i j * 268435456 := h.1
  have h2 : (xP D i).x * (xP D j).x + ((xP D i).y * (xP D j).y + (xP D i).z * (xP D j).z) - tcZ t i j * 268435456 ≤ 134217729 := h.2
  have g : |((xP D i).x * (xP D j).x + ((xP D i).y * (xP D j).y + (xP D i).z * (xP D j).z) : ℝ) - tcZ t i j * 268435456| ≤ 134217729 := by
    rw [abs_le]
    constructor
    · have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this; linarith
    · have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this; linarith
  have p : ⟪rawV D i, rawV D j⟫ = ((xP D i).x * (xP D j).x + ((xP D i).y * (xP D j).y + (xP D i).z * (xP D j).z) : ℝ) := by
    simp [rawV, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [← p] at g
  have ni := abs_le.mp (rawV_near ui)
  have nj := abs_le.mp (rawV_near uj)
  have pi := rawV_pos ui
  have pj := rawV_pos uj
  set a := ‖rawV D i‖
  set b := ‖rawV D j‖
  set x : ℝ := ⟪(T t).X i, (T t).X j⟫ with hx
  have x1 : |x| ≤ 1 := by
    have := abs_real_inner_le_norm ((T t).X i) ((T t).X j)
    rwa [T_norm, T_norm, one_mul] at this
  have q : ⟪rawV D i, rawV D j⟫ = x * (a * b) := by
    have : x = a⁻¹ * (b⁻¹ * ⟪rawV D i, rawV D j⟫) := by
      rw [hx]; change ⟪a⁻¹ • rawV D i, b⁻¹ • rawV D j⟫ = _
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [this]; field_simp
  rw [q] at g
  have ab : |a * b - 2 ^ 68| ≤ 2 ^ 36 := by
    have : a * b - 2 ^ 68 = (a - 2 ^ 34) * b + 2 ^ 34 * (b - 2 ^ 34) := by ring
    rw [this, abs_le]
    constructor <;> nlinarith
  have y : |x * (a * b - 2 ^ 68)| ≤ 2 ^ 36 := by
    rw [abs_mul]
    exact (mul_le_mul x1 ab (abs_nonneg _) zero_le_one).trans (by norm_num)
  have g := abs_le.mp g
  have y := abs_le.mp y
  rw [cT, abs_le]
  constructor <;> linarith

/-- From the rounded products to the start ball. -/
theorem T_gram {t : Fin 10} {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (h : Quad.dev (cT t) Y < (tr t : ℝ) ^ 2 / 10 ^ 8) : gram (T t).X Y < (T t).G :=
  gram_lt_of_dev (ε := 1 / 2 ^ 31) (by norm_num) (T_norm t) hY (fun i j _ => T_prod t i j) h (by
    change (tr t : ℝ) ^ 2 / 10 ^ 8 + _ ≤ (tr t : ℝ) ^ 2 / 10 ^ 8 + 1 / 10 ^ 6
    norm_num)

end T21.Glue
