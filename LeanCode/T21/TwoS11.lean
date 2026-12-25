import T21.TwoExpose
import T21.TwoFourEnergy
import T21.TwoFourBase
import T21.TwoC11a
import T21.TwoC11b
import T21.TwoC11c
import T21.TwoC11d
import T21.TwoC11e
import T21.TwoC11f
import T21.TwoC11g



/-! S11: a contact of a minimizer is an edge of every triangulation of the hull. Two points that obstruct the
exposing plane give, together with the pair, four marks which move toward the axis of the pair. -/
noncomputable section
namespace T21.Two
open Finset T21.CaseGeometry Zonal
open scoped RealInnerProductSpace

/-! ### Marks and the pole -/

/-- The unit direction at `X` toward `n`, for `a = ⟪n, X⟫`. -/
def toPole (n X : V) : V := (√(1 - ⟪n, X⟫^2))⁻¹ • (n - ⟪n, X⟫ • X)

theorem toPole_ortho {n X : V} (hn : ‖n‖ = 1) (hX : ‖X‖ = 1) (h : ⟪n, X⟫^2 < 1) : Ortho X (toPole n X) := by
  have p : 0 < 1 - ⟪n, X⟫^2 := by linarith
  have s := Real.sqrt_pos.mpr p
  have xx : ⟪X, X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX, one_pow]
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have q : ‖n - ⟪n, X⟫ • X‖^2 = 1 - ⟪n, X⟫^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, xx, nn, real_inner_comm n X]
    ring
  refine ⟨hX, ?_, ?_⟩
  · rw [toPole, norm_smul, norm_inv, Real.norm_of_nonneg s.le, ← Real.sqrt_sq (norm_nonneg (n - ⟪n, X⟫ • X)), q, inv_mul_cancel₀ s.ne']
  · rw [toPole, real_inner_smul_right, inner_sub_right, real_inner_smul_right, xx, real_inner_comm, mul_one, sub_self, mul_zero]

theorem toPole_scale {n X : V} (h : ⟪n, X⟫^2 < 1) (c : ℝ) :
    (c * √(1 - ⟪n, X⟫^2)) • toPole n X = c • (n - ⟪n, X⟫ • X) := by
  have s := Real.sqrt_pos.mpr (by linarith : 0 < 1 - ⟪n, X⟫^2)
  rw [toPole, smul_smul, mul_assoc, mul_inv_cancel₀ s.ne', mul_one]

theorem ortho_bessel {X e z : V} (h : Ortho X e) (hz : ‖z‖ = 1) : ⟪e, z⟫^2 ≤ 1 - ⟪X, z⟫^2 := by
  have a : 0 ≤ ‖z - ⟪X, z⟫ • X - ⟪e, z⟫ • e‖^2 := sq_nonneg _
  have xx : ⟪X, X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.hx, one_pow]
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.he, one_pow]
  have zz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have ex : ⟪e, X⟫ = 0 := by rw [real_inner_comm]; exact h.hxe
  rw [← real_inner_self_eq_norm_sq] at a
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, xx, ee, zz, h.hxe, ex,
    real_inner_comm X z, real_inner_comm e z] at a
  linarith

/-! ### The data of the marks -/

variable {D : Four}

/-- The facts that `baseOk` and `freeOk` check. -/
structure Four.Good (D : Four) : Prop where
  hX : D.X = 2 * D.H
  hX2 : D.X2 = 2 * D.H2
  R0 : (0 : ℝ) < D.R
  S0 : (0 : ℝ) < D.S
  P0 : (0 : ℝ) < D.P
  len : D.m.length = 16
  r0 : D.rho.getD 0 0 = 0
  pay : ∀ l < 16, payF D l = true
  vel : velOk D.ph 8601 = true
  vels : ∀ c ∈ D.cases, velOk c.pa c.a = true ∧ velOk c.pb c.b = true
  ser : posOn D.X D.H 33 (residO (pk D.X) D.P D.m) 1000 630 D.cutsR = true ∧ last 630 D.cutsR = 2000

theorem good_of (h : baseOk D = true) : D.Good := by
  simp only [baseOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5, h6, h7, h8, h9, h10, h11⟩

theorem vel_bound {p a₀ : ℤ} (h : velOk p a₀ = true) {a : ℝ} (ha : (a₀ : ℝ) / 10000 ≤ a) :
    (20000 * p)^2 * (1 - a^2) ≤ 40000000000000000 := by
  simp only [velOk, decide_eq_true_eq] at h
  obtain ⟨p0, a0, h⟩ := h
  have a0 : (0 : ℝ) ≤ a₀ := by exact_mod_cast a0
  have h : ((p : ℝ) * p * (100000000 - a₀ * a₀)) ≤ 10000000000000000 := by exact_mod_cast h
  have s := pow_le_pow_left₀ (by positivity) ha 2
  have t := mul_le_mul_of_nonneg_left s (sq_nonneg (p : ℝ))
  linarith

section marks
variable (D) (Y : Config) (n : V) (p : Label → ℤ)

/-- The speed of a mark. -/
def spd (i : Label) : ℝ := 20000 * p i * √(1 - ⟪n, Y i⟫^2)
def mQ (i : Label) (l : ℕ) : Feat l := mshift (bR D) (Y i) (toPole n (Y i)) (spd Y n p i) l
def mG (i : Label) : V := (20000 * p i : ℝ) • (n - ⟪n, Y i⟫ • Y i)
/-- The contribution of a pair of marks. -/
def mW (i j : Label) : ℝ := ‖Y i - Y j‖⁻¹ + (D.c : ℝ) / D.D₀ * ((⟪mG Y n p i, Y j⟫ + ⟪mG Y n p j, Y i⟫) * ‖Y i - Y j‖⁻¹^3) -
  ∑ l ∈ Icc 1 15, rhoR D l * ⟪mQ D Y n p i l, mQ D Y n p j l⟫
end marks

variable {Y : Config} {n : V} {p : Label → ℤ}

theorem mark_inner (hn : ‖n‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) {i j : Label} (hi : ⟪n, Y i⟫^2 < 1) (hj : ⟪n, Y j⟫^2 < 1) (l : ℕ) :
    ⟪mQ D Y n p i l, mQ D Y n p j l⟫ = mK (bR D l) l ((20000 * p i)^2 * (1 - ⟪n, Y i⟫^2)) ((20000 * p j)^2 * (1 - ⟪n, Y j⟫^2))
      ⟪Y i, Y j⟫ (20000 * p i * (⟪n, Y j⟫ - ⟪n, Y i⟫ * ⟪Y i, Y j⟫)) (20000 * p j * (⟪n, Y i⟫ - ⟪n, Y j⟫ * ⟪Y i, Y j⟫))
      (20000 * p i * (20000 * p j) * (1 - ⟪n, Y i⟫^2 - ⟪n, Y j⟫^2 + ⟪n, Y i⟫ * ⟪n, Y j⟫ * ⟪Y i, Y j⟫)) := by
  have oi := toPole_ortho hn (hy i) hi
  have oj := toPole_ortho hn (hy j) hj
  have gi := toPole_scale hi (20000 * p i)
  have gj := toPole_scale hj (20000 * p j)
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have e1 : spd Y n p i * ⟪toPole n (Y i), Y j⟫ = 20000 * p i * (⟪n, Y j⟫ - ⟪n, Y i⟫ * ⟪Y i, Y j⟫) := by
    rw [spd, ← real_inner_smul_left, gi, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have e2 : spd Y n p j * ⟪Y i, toPole n (Y j)⟫ = 20000 * p j * (⟪n, Y i⟫ - ⟪n, Y j⟫ * ⟪Y i, Y j⟫) := by
    rw [spd, ← real_inner_smul_right, gj, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm n (Y i)]
  have e3 : spd Y n p i * spd Y n p j * ⟪toPole n (Y i), toPole n (Y j)⟫ =
      20000 * p i * (20000 * p j) * (1 - ⟪n, Y i⟫^2 - ⟪n, Y j⟫^2 + ⟪n, Y i⟫ * ⟪n, Y j⟫ * ⟪Y i, Y j⟫) := by
    have : spd Y n p i * spd Y n p j * ⟪toPole n (Y i), toPole n (Y j)⟫ =
        ⟪spd Y n p i • toPole n (Y i), spd Y n p j • toPole n (Y j)⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [this, spd, spd, gi, gj]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, nn, real_inner_comm n (Y i)]
    ring
  have s : ∀ k, ⟪n, Y k⟫^2 < 1 → spd Y n p k^2 = (20000 * p k)^2 * (1 - ⟪n, Y k⟫^2) := fun k hk => by
    rw [spd, mul_pow, Real.sq_sqrt (by linarith)]
  rw [mQ, mQ, mshift_inner (bR D) oi oj, e1, e2, e3, s i hi, s j hj]

theorem mG_inner (i j : Label) : ⟪mG Y n p i, Y j⟫ = 20000 * p i * (⟪n, Y j⟫ - ⟪n, Y i⟫ * ⟪Y i, Y j⟫) := by
  rw [mG, real_inner_smul_left, inner_sub_left, real_inner_smul_left]

/-- A cell bounds the contribution of a pair. -/
theorem pair_low (g : D.Good) (hn : ‖n‖ = 1) (hY : admissible Y) {i j : Label} (hij : i ≠ j) (hi : ⟪n, Y i⟫^2 < 1) (hj : ⟪n, Y j⟫^2 < 1)
    {a a' b b' κ κ' x₀ : ℤ} {c : FCell} (h : cellOk D (p i) (p j) a a' b b' κ κ' x₀ c = true)
    (h1 : (a : ℝ) ≤ 10000 * ⟪n, Y i⟫) (h2 : 10000 * ⟪n, Y i⟫ < a') (h3 : (b : ℝ) ≤ 10000 * ⟪n, Y j⟫) (h4 : 10000 * ⟪n, Y j⟫ < b')
    (h5 : (x₀ : ℝ) ≤ 1000 * ‖Y i - Y j‖) (h6 : 1000 * ‖Y i - Y j‖ ≤ last x₀ c.cuts) :
    lowR c.α c.β c.γ c.σ κ κ' c.m₁ c.m₂ (10000 * ⟪n, Y i⟫) (10000 * ⟪n, Y j⟫) (2 * ⟪Y i, Y j⟫) / D.D₀ < mW D Y n p i j := by
  have C := cell_sound g.hX g.r0 g.S0 g.R0 h h1 h2 h3 h4 (chord_pos hY hij) h5 h6 (inner_eq_chord hY.2 i j)
    (U := 20000 * p i * (⟪n, Y j⟫ - ⟪n, Y i⟫ * ⟪Y i, Y j⟫)) (V := 20000 * p j * (⟪n, Y i⟫ - ⟪n, Y j⟫ * ⟪Y i, Y j⟫))
    (S := 20000 * p i * (20000 * p j) * (1 - ⟪n, Y i⟫^2 - ⟪n, Y j⟫^2 + ⟪n, Y i⟫ * ⟪n, Y j⟫ * ⟪Y i, Y j⟫))
    (n := (20000 * p i)^2 * (1 - ⟪n, Y i⟫^2)) (n' := (20000 * p j)^2 * (1 - ⟪n, Y j⟫^2))
    (by ring) (by ring) (by ring) (by ring) (by ring)
  rw [mW, mG_inner, mG_inner, real_inner_comm (Y i) (Y j)]
  simp only [mark_inner hn hY.2 hi hj]
  exact C

/-- The energy inequality of the certificate. -/
theorem four_bound (g : D.Good) (hf : freeOk D = true) (hY : minimizes Y) (sep : ∀ i j, i ≠ j → 0.63 < ‖Y i - Y j‖) (hn : ‖n‖ = 1)
    {i j z w : Label} (ij : i ≠ j) (iz : i ≠ z) (iw : i ≠ w) (jz : j ≠ z) (jw : j ≠ w) (zw : z ≠ w)
    (hh : ∀ k ∈ ({i, j, z, w} : Finset Label), ⟪n, Y k⟫^2 < 1 ∧ (20000 * p k)^2 * (1 - ⟪n, Y k⟫^2) ≤ 40000000000000000) :
    17 / 2 * (17 * coefs D.P D.m 0 - ∑ l ∈ range (15+1), coefs D.P D.m l) + 68 * ((D.mu : ℝ) / D.D₀) -
      2 * ((costF D : ℝ) / (4398046511104 * D.D₀)) +
      (mW D Y n p i j + mW D Y n p i z + mW D Y n p j z + mW D Y n p i w + mW D Y n p j w + mW D Y n p z w) ≤ energy Y := by
  have hy := hY.1.2
  have P0 : 0 < D.P := by exact_mod_cast g.P0
  have pay : ∀ l < 16, 0 ≤ D.m.getD l 0 ∧ 0 ≤ D.rho.getD l 0 ∧ (D.P * D.R ≤ D.m.getD l 0 * D.rho.getD l 0 ∨
      (D.b0.getD l 0 = 0 ∧ D.b1.getD l 0 = 0 ∧ D.b2.getD l 0 = 0)) := fun l hl => by
    simpa only [payF, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] using g.pay l hl
  have nn0 : ∀ k ∈ ({i, j, z, w} : Finset Label), 0 ≤ (20000 * p k : ℝ)^2 * (1 - ⟪n, Y k⟫^2) :=
    fun k hk => mul_nonneg (sq_nonneg _) (by linarith [(hh k hk).1])
  refine four_energy hY ij iz iw jz jw zw 15 (coefs D.P D.m) ?_ (mQ D Y n p) (rhoR D) ?_ (mG Y n p) ?_ _ _ _ ?_ ?_ (mW D Y n p) (fun _ _ => rfl)
  · intro a b ab
    rw [hs_serD _ _ 15 g.len, inner_eq_chord hy]
    refine (resid_sound g.hX P0 (by rw [g.len]; norm_num) (by norm_num) g.ser.1 (chord_pos hY.1 ab) ?_ ?_).le
    · have := sep a b ab; push_cast; linarith
    · rw [g.ser.2]; have := chord_le hy a b; push_cast; linarith
  · intro l hl
    obtain ⟨h1, h2, h3⟩ := pay l (by have := (mem_Icc.mp hl).2; omega)
    refine ⟨div_nonneg (Int.cast_nonneg h1) g.P0.le, ?_⟩
    rcases h3 with h3 | ⟨z0, z1, z2⟩
    · left
      have h3 : (D.P * D.R : ℝ) ≤ D.m.getD l 0 * D.rho.getD l 0 := by exact_mod_cast h3
      rw [coefs, rhoR, div_mul_div_comm, le_div_iff₀ (mul_pos g.P0 g.R0), one_mul]
      exact h3
    · right
      intro k
      simp only [mQ, mshift, bR, z0, z1, z2, Int.cast_zero, zero_div, zero_mul, zero_smul, add_zero]
  · intro k _
    rw [mG_inner, real_inner_self_eq_norm_sq, hy k]; ring
  · intro y k hk ky
    have o := toPole_ortho hn (hy k) (hh k hk).1
    have sq : spd Y n p k^2 = (20000 * p k)^2 * (1 - ⟪n, Y k⟫^2) := by rw [spd, mul_pow, Real.sq_sqrt (by linarith [(hh k hk).1])]
    have e1 : spd Y n p k * ⟪toPole n (Y k), Y y⟫ = ⟪mG Y n p k, Y y⟫ := by
      rw [spd, ← real_inner_smul_left, toPole_scale (hh k hk).1]; rfl
    have b := mul_le_mul_of_nonneg_left (ortho_bessel o (hy y)) (sq_nonneg (spd Y n p k))
    rw [← mul_pow, e1, sq] at b
    have F := free_sound g.hX2 g.R0 g.S0 hf (sep k y ky).le (chord_le hy k y) (inner_eq_chord hy k y) (nn0 k hk) (hh k hk).2 b
    refine F.trans_eq ?_
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [mQ, mshift_eval (bR D) o (hy y), e1, sq]
  · intro k hk
    have C := mark_cost g.r0 (fun l hl => (pay l hl).2.1) g.R0 g.S0 (nn0 k hk) (hh k hk).2
    refine le_of_eq_of_le (sum_congr rfl fun l _ => ?_) C
    rw [mark_inner hn hy (hh k hk).1 (hh k hk).1, real_inner_self_eq_norm_sq, hy k]
    congr 2 <;> ring

/-! ### The two obstructions -/

theorem obst1 {q x t u v w : ℝ} (q0 : 0 < q) (q1 : q ≤ 1.0404) (W : w^2 = q / 4 - x - x^2 / (4 - q) - (u - v)^2 / q)
    (hx : x = u + v - 1 - t) (ht : t = 1 - q / 2) (hu : u ≤ 0.80155) (hv : v ≤ 0.80155) (x0 : 0 ≤ x) :
    2 * (0.3969 + x) ≤ q ∧ q / 4 - x - x^2 / (4 - q) - (q/2 - 0.3969 - x)^2 / q ≤ w^2 ∧ 0 < w^2 := by
  have e1 : u - v ≤ q/2 - 0.3969 - x := by linarith
  have e2 : -(q/2 - 0.3969 - x) ≤ u - v := by linarith
  have a : 2 * (0.3969 + x) ≤ q := by linarith
  have b : (u - v)^2 / q ≤ (q/2 - 0.3969 - x)^2 / q := div_le_div_of_nonneg_right (sq_le_sq' e2 e1) q0.le
  have c : q / 4 - x - x^2 / (4 - q) - (q/2 - 0.3969 - x)^2 / q ≤ w^2 := by linarith
  refine ⟨a, c, lt_of_lt_of_le ?_ c⟩
  have k : q / 4 - x - x^2 / (4 - q) - (q/2 - 0.3969 - x)^2 / q = 0.3969 - (0.3969 + x)^2 / q - x^2 / (4 - q) := by
    field_simp; ring
  have x1 : x ≤ 0.1233 := by linarith
  have h1 : (0.3969 + x)^2 / q ≤ (0.3969 + x) / 2 := by
    rw [div_le_div_iff₀ q0 (by norm_num)]; nlinarith
  have h2 : x^2 / (4 - q) ≤ 0.0052 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [k]; linarith

theorem obst2 {q ξ x w w' d : ℝ} (q0 : 0 < q)
    (W : q / 4 - ξ - ξ^2 / (4 - q) - (q/2 - 0.3969 - ξ)^2 / q ≤ w^2) (W' : w'^2 = q / 4 - x - x^2 / (4 - q) - d^2 / q)
    (s : 0 ≤ ξ * |w'| + x * |w|) :
    (max 0 (-x))^2 * (q / 4 - ξ - (q/2 - 0.3969 - ξ)^2 / q) ≤ ξ^2 * (q / 4 + max 0 (-x)) := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left (by linarith), zero_pow (by norm_num), zero_mul, add_zero]
    positivity
  · rw [max_eq_right (by linarith)]
    have a : (-x * |w|)^2 ≤ (ξ * |w'|)^2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (abs_nonneg _)) (by linarith) 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at a
    have b := mul_le_mul_of_nonneg_left W (sq_nonneg (-x))
    have c : 0 ≤ ξ^2 * (d^2 / q) := by positivity
    rw [W'] at a
    have e : (-x)^2 * (ξ^2 / (4 - q)) = ξ^2 * (x^2 / (4 - q)) := by ring
    linarith

theorem case_of {a : ℝ} : ∀ (l : List FCase) (x : ℤ), caseChain x l = true → (x : ℝ) ≤ 10000 * a → 10000 * a < 9319 →
    ∃ c ∈ l, (c.a : ℝ) ≤ 10000 * a ∧ 10000 * a < c.a' := by
  intro l
  induction l with
  | nil =>
    intro x h hx h1
    simp only [caseChain, beq_iff_eq] at h
    rw [h] at hx; push_cast at hx; linarith
  | cons c l ih =>
    intro x h hx h1
    simp only [caseChain, Bool.and_eq_true, beq_iff_eq] at h
    rcases lt_or_ge (10000 * a) c.a' with k | k
    · exact ⟨c, List.mem_cons_self, h.1 ▸ hx, k⟩
    · obtain ⟨c', m, r⟩ := ih _ h.2 k h1
      exact ⟨c', List.mem_cons_of_mem _ m, r⟩

/-- All checks of the certificate. -/
structure Four.Cert (D : Four) : Prop extends D.Good where
  free : freeOk D = true
  pairs : pairOk D = true
  side1 : ∀ c ∈ D.cases, side1Ok D c = true
  side2 : ∀ c ∈ D.cases, side2Ok D c = true
  cross : ∀ c ∈ D.cases, crossOk D c = true
  total : totalOk D = true
  ends : ∀ c ∈ D.cases, 0 ≤ last 630 c.s₁.cuts ∧ 0 ≤ last 630 c.s₂.cuts ∧ 0 ≤ last 630 c.z.cuts

/-- The contributions of the two pairs `i z`, `j z`. -/
theorem sides_low (g : D.Good) (hn : ‖n‖ = 1) (hY : admissible Y) (sep : ∀ i j, i ≠ j → 0.63 < ‖Y i - Y j‖)
    {i j z : Label} (iz : i ≠ z) (jz : j ≠ z) {h a : ℝ} (hi : ⟪n, Y i⟫ = h) (hj : ⟪n, Y j⟫ = h) (hz : ⟪n, Y z⟫ = a)
    (h0 : 0.8601 ≤ h) (h1 : h < 0.8953) (a1 : a < 1) (sum : ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ = 2 * (h * a))
    {b b' : ℤ} {c : FCell} (b0 : 0 ≤ b) (hb : (b : ℝ) ≤ 10000 * a) (hb' : 10000 * a < b') (ends : 0 ≤ last 630 c.cuts)
    (rng : 400000000000 - 39690000000 - 400 * (8601 * b) * 10 ≤ 100000 * (last 630 c.cuts * last 630 c.cuts))
    (pi : cellOk D (p i) (p z) 8601 8953 b b' 1 0 630 c = true) (pj : p j = p i) (c1 : c.β = 0) (c2 : c.m₁ = 0) (c3 : c.m₂ = 0) :
    (2 * c.α + 2 * c.γ * (10000 * a)) / D.D₀ < mW D Y n p i z + mW D Y n p j z := by
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast b0
  have a0 : 0 ≤ a := by linarith
  have rng : (400000000000 - 39690000000 - 400 * (8601 * b) * 10 : ℝ) ≤ 100000 * (last 630 c.cuts * last 630 c.cuts) := by exact_mod_cast rng
  have ends : (0 : ℝ) ≤ last 630 c.cuts := by exact_mod_cast ends
  have ha : (b : ℝ) * 0.8601 ≤ 10000 * (h * a) := by
    have := mul_le_mul hb h0 (by norm_num) (by linarith)
    linarith
  have top : ∀ k l, k ≠ z → ⟪Y k, Y z⟫ + ⟪Y l, Y z⟫ = 2 * (h * a) → l ≠ z → 1000 * ‖Y k - Y z‖ ≤ last 630 c.cuts := by
    intro k l kz s lz
    refine le_of_sq_le_sq ?_ ends
    have e1 := inner_eq_chord hY.2 k z
    have e2 := inner_eq_chord hY.2 l z
    have e3 := pow_le_pow_left₀ (by norm_num) (sep l z lz).le 2
    norm_num at e3
    rw [mul_pow]
    linarith
  have hs : h^2 < 1 := by nlinarith
  have as : a^2 < 1 := by nlinarith
  have L : ∀ k, k ≠ z → ⟪n, Y k⟫ = h → p k = p i → 1000 * ‖Y k - Y z‖ ≤ last 630 c.cuts →
      (c.α + c.γ * (10000 * a) + c.σ * (1000 * (100000000 * (2 * ⟪Y k, Y z⟫) - 2 * (100000000 * (h * a))))) / D.D₀ < mW D Y n p k z := by
    intro k kz hk pk tp
    have := pair_low (p := p) (c := c) (a := 8601) (a' := 8953) (b := b) (b' := b') (κ := 1) (κ' := 0) (x₀ := 630) g hn hY kz
      (by rw [hk]; exact hs) (by rw [hz]; exact as) (by rw [pk]; exact pi) (by rw [hk]; push_cast; linarith) (by rw [hk]; push_cast; linarith)
      (by rw [hz]; exact hb) (by rw [hz]; exact hb') (by have := sep k z kz; push_cast; linarith) tp
    refine lt_of_eq_of_lt ?_ this
    rw [lowR, hk, hz, c1, c2, c3]; push_cast; ring
  have Li := L i iz hi rfl (top i j iz sum jz)
  have Lj := L j jz hj pj (top j i jz (by linarith) iz)
  refine lt_of_eq_of_lt ?_ (add_lt_add Li Lj)
  have : ⟪Y j, Y z⟫ = 2 * (h * a) - ⟪Y i, Y z⟫ := by linarith
  rw [this, ← add_div]
  exact congrArg (fun x : ℝ => x / D.D₀) (by ring)

theorem gram_two {a b : ℝ} {x y : V} (hn : ‖n‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ha : ⟪n, x⟫ = a) (hb : ⟪n, y⟫ = b) :
    (⟪x, y⟫ - a * b)^2 ≤ (1 - a^2) * (1 - b^2) := by
  have h := real_inner_mul_inner_self_le (x - a • n) (y - b • n)
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have xx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have yy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have ha' : ⟪x, n⟫ = a := by rw [real_inner_comm, ha]
  have hb' : ⟪y, n⟫ = b := by rw [real_inner_comm, hb]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, nn, xx, yy, ha, hb, ha', hb'] at h
  linarith

/-- The contribution of the two obstructing points. -/
theorem cross_low (g : D.Good) (hn : ‖n‖ = 1) (hY : admissible Y) (sep : ∀ i j, i ≠ j → 0.63 < ‖Y i - Y j‖)
    {z w : Label} (zw : z ≠ w) {a b : ℝ} (hz : ⟪n, Y z⟫ = a) (hw : ⟪n, Y w⟫ = b) (a1 : a < 1) (b1 : b < 0.9319)
    {c : FCase} (h : crossOk D c = true) (ends : 0 ≤ last 630 c.z.cuts) (a0 : 0 ≤ c.a) (b0 : 0 ≤ c.b)
    (ha : (c.a : ℝ) ≤ 10000 * a) (ha' : 10000 * a < c.a') (hb : (c.b : ℝ) ≤ 10000 * b) (pz : p z = c.pa) (pw : p w = c.pb) :
    (c.z.α + c.z.β * (10000 * a) + c.z.γ * (10000 * b)) / D.D₀ < mW D Y n p z w := by
  simp only [crossOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨s0, m1, m2, mm⟩, rng, h⟩ := h
  have a0 : (0 : ℝ) ≤ c.a := by exact_mod_cast a0
  have b0 : (0 : ℝ) ≤ c.b := by exact_mod_cast b0
  have s0 : (0 : ℝ) ≤ c.z.σ := by exact_mod_cast s0
  have m1 : (0 : ℝ) ≤ c.z.m₁ := by exact_mod_cast m1
  have m2 : (0 : ℝ) ≤ c.z.m₂ := by exact_mod_cast m2
  have mm : (1000000 : ℝ) ≤ c.z.m₁ * c.z.m₂ := by exact_mod_cast mm
  have ends : (0 : ℝ) ≤ last 630 c.z.cuts := by exact_mod_cast ends
  have rng : (2000 * (100000000 - c.a * c.b) + c.z.m₁ * (100000000 - c.a * c.a) + c.z.m₂ * (100000000 - c.b * c.b) : ℝ) ≤
      100000 * (last 630 c.z.cuts * last 630 c.z.cuts) := by exact_mod_cast rng
  have G := gram_two hn (hY.2 z) (hY.2 w) hz hw
  have pa : 0 ≤ 1 - a^2 := by nlinarith
  have pb : 0 ≤ 1 - b^2 := by nlinarith
  have B : 0 ≤ 2000 * (⟪Y z, Y w⟫ - a * b) + c.z.m₁ * (1 - a^2) + c.z.m₂ * (1 - b^2) := by
    have s : 0 ≤ c.z.m₁ * (1 - a^2) + c.z.m₂ * (1 - b^2) := by positivity
    have : (2000 * (⟪Y z, Y w⟫ - a * b))^2 ≤ (c.z.m₁ * (1 - a^2) + c.z.m₂ * (1 - b^2))^2 := by
      have k := mul_le_mul_of_nonneg_right mm (mul_nonneg pa pb)
      have := sq_nonneg (c.z.m₁ * (1 - a^2) - c.z.m₂ * (1 - b^2))
      linarith
    have := (abs_le.mp (abs_le_of_sq_le_sq this s)).1
    linarith
  have ab : (c.a * c.b : ℝ) ≤ 100000000 * (a * b) := by
    have := mul_le_mul ha hb b0 (by linarith); linarith
  have aa : (c.a * c.a : ℝ) ≤ 100000000 * a^2 := by
    have := mul_le_mul ha ha a0 (by linarith); linarith
  have bb : (c.b * c.b : ℝ) ≤ 100000000 * b^2 := by
    have := mul_le_mul hb hb b0 (by linarith); linarith
  have tp : 1000 * ‖Y z - Y w‖ ≤ last 630 c.z.cuts := by
    refine le_of_sq_le_sq ?_ ends
    have e1 := inner_eq_chord hY.2 z w
    have k1 := mul_le_mul_of_nonneg_left aa m1
    have k2 := mul_le_mul_of_nonneg_left bb m2
    rw [mul_pow]
    linarith
  have := pair_low (p := p) (c := c.z) (a := c.a) (a' := c.a') (b := c.b) (b' := 9319) (κ := 1) (κ' := 0) (x₀ := 630) g hn hY zw
    (by rw [hz]; nlinarith) (by rw [hw]; nlinarith) (by rw [pz, pw]; exact h) (by rw [hz]; exact ha) (by rw [hz]; exact ha')
    (by rw [hw]; exact hb) (by rw [hw]; push_cast; linarith) (by have := sep z w zw; push_cast; linarith) tp
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by have := g.R0; have := g.S0; simp only [Four.D₀]; push_cast; positivity)) this
  rw [lowR, hz, hw]
  have := mul_nonneg s0 B
  push_cast
  linarith

theorem sq_lt_one' {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : a^2 < 1 := by nlinarith

/-- The certificate for given heights of the four marks. -/
theorem four_contra (g : D.Cert) (hY : minimizes Y) (sep : ∀ i j, i ≠ j → 0.63 < ‖Y i - Y j‖) (hn : ‖n‖ = 1)
    {i j z w : Label} (ij : i ≠ j) (iz : i ≠ z) (iw : i ≠ w) (jz : j ≠ z) (jw : j ≠ w) (zw : z ≠ w) {h a b ξ y : ℝ}
    (ni : ⟪n, Y i⟫ = h) (nj : ⟪n, Y j⟫ = h) (na : ⟪n, Y z⟫ = a) (nb : ⟪n, Y w⟫ = b) (hL : 0.860174 ≤ h) (hU : h < 0.8953)
    (h2 : h^2 = (1 + ⟪Y i, Y j⟫) / 2) (sa : a * (2 * h) = ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫) (sb : b * (2 * h) = ⟪Y i, Y w⟫ + ⟪Y j, Y w⟫)
    (d0 : 0.890 ≤ ‖Y i - Y j‖) (con : ‖Y i - Y j‖ ≤ con%) (ah : h ≤ a) (a1 : a < 0.9319) (b1 : b < 0.9319) (x0 : 0 ≤ ξ)
    (aξ : ξ ≤ 1.720348 * (a - 0.860174)) (hb : 1.720348 * (0.860174 - b) ≤ y)
    (hy : ∀ x₁ y₁ : ℝ, ξ ≤ x₁ → x₁ < 0.3969 → 0 < y₁ → 1.0404 * x₁^2 * (y₁ + 0.2601) < y₁^2 * (1.0404 * 0.3969 - (0.3969 + x₁)^2) →
      x₁^2 * (2 * y₁ + 0.3969 + x₁) < y₁^2 * (0.3969 - x₁) → y < y₁) : U < energy Y := by
  classical
  have hp : 0 < h := by linarith
  have T := g.total
  simp only [totalOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at T
  obtain ⟨T1, ⟨z1, z2, z3, z4⟩, T3⟩ := T
  obtain ⟨c, hc, c1, c2⟩ := case_of (a := a) _ _ T1 (by push_cast; linarith) (by linarith)
  obtain ⟨⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩, T4⟩ := T3 c hc
  obtain ⟨v1, v2⟩ := g.vels c hc
  obtain ⟨e1, e2, e3⟩ := g.ends c hc
  obtain ⟨A, B, rA, rB, cb, tot⟩ := rowsOk_sound (D := D) (c := c) (ξ := ξ) (y := y) (a := a) (b := b) (by linarith) (by linarith) aξ hb hy _ _ T4 (by push_cast; linarith)
  have cb : (100 * c.b : ℝ) ≤ B := by exact_mod_cast cb
  have cb' : (c.b : ℝ) ≤ 10000 * b := by linarith
  have ca0 : 0 ≤ c.a := by simp only [velOk, decide_eq_true_eq] at v1; exact v1.2.1
  have cb0 : 0 ≤ c.b := by simp only [velOk, decide_eq_true_eq] at v2; exact v2.2.1
  have b0 : 0 ≤ b := by have : (0 : ℝ) ≤ c.b := by exact_mod_cast cb0
                        linarith
  -- the speeds
  let p : Label → ℤ := fun k => if k = z then c.pa else if k = w then c.pb else D.ph
  have pz : p z = c.pa := if_pos rfl
  have pw : p w = c.pb := by simp only [p, if_neg zw.symm, if_pos]
  have pi : p i = D.ph := by simp only [p, if_neg iz, if_neg iw]
  have pj : p j = D.ph := by simp only [p, if_neg jz, if_neg jw]
  have P := g.pairs
  simp only [pairOk, Bool.and_eq_true, beq_iff_eq] at P
  have S1 := g.side1 c hc
  have S2 := g.side2 c hc
  simp only [side1Ok, side2Ok, Bool.and_eq_true, decide_eq_true_eq] at S1 S2
  have hs := sq_lt_one' hp.le (by linarith)
  have as := sq_lt_one' (hp.le.trans ah) (by linarith)
  have bs := sq_lt_one' b0 (by linarith)
  have W0 := pair_low (p := p) (c := D.pair) (a := 8601) (a' := 8953) (b := 8601) (b' := 8953) (κ := 2) (κ' := 1) (x₀ := 890) g.toGood hn hY.1 ij
    (by rw [ni]; exact hs) (by rw [nj]; exact hs) (by rw [pi, pj]; exact P.1) (by rw [ni]; push_cast; linarith) (by rw [ni]; push_cast; linarith)
    (by rw [nj]; push_cast; linarith) (by rw [nj]; push_cast; linarith)
    (by push_cast; linarith) (by rw [P.2]; push_cast; linarith)
  have W1 := sides_low (p := p) (c := c.s₁) g.toGood hn hY.1 sep iz jz ni nj na (by linarith) hU (by linarith) (by linarith) ca0 c1 c2 e1 S1.1
    (by rw [pi, pz]; exact S1.2) (by rw [pi, pj]) u5 u7 u8
  have W2 := sides_low (p := p) (c := c.s₂) g.toGood hn hY.1 sep iw jw ni nj nb (by linarith) hU (by linarith) (by linarith) cb0 cb' (b' := 9319)
    (by push_cast; linarith) e2 S2.1 (by rw [pi, pw]; exact S2.2) (by rw [pi, pj]) u6 u9 u10
  have W3 := cross_low (p := p) g.toGood hn hY.1 sep zw na nb (by linarith) b1 (g.cross c hc) e3 ca0 cb0 c1 c2 cb' pz pw
  have D0 : (0 : ℝ) < D.D₀ := by have := g.R0; have := g.S0; simp only [Four.D₀]; push_cast; positivity
  have E := four_bound (p := p) g.toGood g.free hY sep hn ij iz iw jz jw zw (by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · rw [ni, pi]; exact ⟨hs, vel_bound g.vel (by push_cast; linarith)⟩
    · rw [nj, pj]; exact ⟨hs, vel_bound g.vel (by push_cast; linarith)⟩
    · rw [na, pz]; exact ⟨as, vel_bound v1 (by linarith)⟩
    · rw [nb, pw]; exact ⟨bs, vel_bound v2 (by linarith)⟩)
  rw [lowR, ni, nj, z1, z2, z3, z4] at W0
  have W0 : (D.pair.α : ℝ) / D.D₀ < mW D Y n p i j := by
    refine lt_of_eq_of_lt ?_ W0
    refine congrArg (fun x : ℝ => x / D.D₀) ?_
    push_cast
    linear_combination 400000000 * 1000 * D.pair.σ * h2
  obtain ⟨low, hlow⟩ : ∃ low : ℝ, low = (D.pair.α : ℝ) / D.D₀ + (2 * c.s₁.α + 2 * c.s₁.γ * (10000 * a)) / D.D₀ + (2 * c.s₂.α + 2 * c.s₂.γ * (10000 * b)) / D.D₀ +
    (c.z.α + c.z.β * (10000 * a) + c.z.γ * (10000 * b)) / D.D₀ := ⟨_, rfl⟩
  have V := base_value (D := D) (B := low) g.R0 g.S0 g.P0 g.len (by
    have e : D.D₀ * low = (D.pair.α + 2 * c.s₁.α + 2 * c.s₂.α + c.z.α) + (2 * c.s₁.γ + c.z.β) * (10000 * a) + (2 * c.s₂.γ + c.z.γ) * (10000 * b) := by
      rw [hlow]; field_simp; ring
    rw [e]
    refine lt_of_lt_of_le (Int.cast_pos.mpr tot) ?_
    push_cast
    have u1 : (0 : ℝ) ≤ c.s₁.γ := by exact_mod_cast u1
    have u2 : (0 : ℝ) ≤ c.s₂.γ := by exact_mod_cast u2
    have u3 : (0 : ℝ) ≤ c.z.β := by exact_mod_cast u3
    have u4 : (0 : ℝ) ≤ c.z.γ := by exact_mod_cast u4
    have k1 := mul_le_mul_of_nonneg_left rA (by positivity : (0 : ℝ) ≤ 2 * c.s₁.γ + c.z.β)
    have k2 := mul_le_mul_of_nonneg_left rB (by positivity : (0 : ℝ) ≤ 2 * c.s₂.γ + c.z.γ)
    have P0 := g.P0
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith)
  linarith

/-- Two points that obstruct the exposing planes give the energy `U`. -/
theorem obstructed (g : D.Cert) (hY : minimizes Y) (sep : ∀ i j, i ≠ j → 0.63 < ‖Y i - Y j‖) {m : V} (hm : ‖m‖ = 1)
    {i j z w : Label} (ij : i ≠ j) (iz : i ≠ z) (iw : i ≠ w) (jz : j ≠ z) (jw : j ≠ w) (zw : z ≠ w)
    (mi : ⟪m, Y i⟫ = 0) (mj : ⟪m, Y j⟫ = 0) (con : ‖Y i - Y j‖ ≤ con%) (x0 : 0 ≤ ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫)
    (s : 0 ≤ (⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫) * |⟪m, Y w⟫| + (⟪Y i, Y w⟫ + ⟪Y j, Y w⟫ - 1 - ⟪Y i, Y j⟫) * |⟪m, Y z⟫|) :
    U < energy Y := by
  have hy := hY.1.2
  have far : ∀ k l, k ≠ l → ⟪Y k, Y l⟫ ≤ 0.80155 := by
    intro k l kl
    have e1 := inner_eq_chord hy k l
    have e2 := pow_le_pow_left₀ (by norm_num) (sep k l kl).le 2
    norm_num at e2 ⊢
    linarith
  have te := inner_eq_chord hy i j
  set q := ‖Y i - Y j‖^2 with hq
  have q0 : 0 < q := by have := sep i j ij; positivity
  have q1 : q ≤ 1.0404 := by
    have := pow_le_pow_left₀ (norm_nonneg _) con 2
    norm_num at this ⊢; exact this
  set t := ⟪Y i, Y j⟫ with ht
  set ξ := ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - t with hξ
  set x := ⟪Y i, Y w⟫ + ⟪Y j, Y w⟫ - 1 - t with hx
  obtain ⟨o1, o2, _⟩ := obst1 q0 q1 (normal_sq (normal_part (hy i) (hy j) hm (hy z) mi mj) (by rw [← ht]; linarith) hξ q0 (by linarith)) hξ te
    (far i z iz) (far j z jz) x0
  have o3 := obst2 q0 o2 (normal_sq (normal_part (hy i) (hy j) hm (hy w) mi mj) (by rw [← ht]; linarith) hx q0 (by linarith)) s
  set y := max 0 (-x) with hyy
  have y0 : 0 ≤ y := le_max_left _ _
  have yx : -x ≤ y := le_max_right _ _
  -- the pole
  set h := √((1 + t) / 2) with hh
  have h2 : h^2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
  have hL : 0.860174 ≤ h := Real.le_sqrt_of_sq_le (by norm_num at q1 ⊢; linarith)
  have hU : h < 0.8953 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num at o1 ⊢; linarith)
  have hp : 0 < h := by linarith
  set n : V := (2 * h)⁻¹ • (Y i + Y j) with hn'
  have ii : ⟪Y i, Y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have jj : ⟪Y j, Y j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have ji : ⟪Y j, Y i⟫ = t := real_inner_comm _ _
  have two : (2 * h) * (2 * h) = 2 + 2 * t := by linarith
  have hn : ‖n‖ = 1 := by
    have : ‖n‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hn', real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        inner_add_right, ii, jj, ji, ← ht, ← mul_assoc, ← mul_inv, two]
      have : 2 + 2 * t ≠ 0 := by rw [← two]; positivity
      rw [inv_mul_eq_one₀ this]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hgt : ∀ k, ⟪n, Y k⟫ * (2 * h) = ⟪Y i, Y k⟫ + ⟪Y j, Y k⟫ := by
    intro k; rw [hn', real_inner_smul_left, inner_add_left]; field_simp
  have ni : ⟪n, Y i⟫ = h := by
    have := hgt i
    rw [ii, ji] at this
    exact mul_right_cancel₀ (by positivity : 2 * h ≠ 0) (by linarith)
  have nj : ⟪n, Y j⟫ = h := by
    have := hgt j
    rw [jj, ← ht] at this
    exact mul_right_cancel₀ (by positivity : 2 * h ≠ 0) (by linarith)
  obtain ⟨a, na⟩ : ∃ a, ⟪n, Y z⟫ = a := ⟨_, rfl⟩
  obtain ⟨b, nb⟩ : ∃ b, ⟪n, Y w⟫ = b := ⟨_, rfl⟩
  have sa := hgt z
  have sb := hgt w
  rw [na] at sa
  rw [nb] at sb
  have fz := add_le_add (far i z iz) (far j z jz)
  have fw := add_le_add (far i w iw) (far j w jw)
  have a1 : a < 0.9319 := by
    by_contra no
    have := mul_le_mul (not_lt.mp no) hL (by norm_num) (by linarith)
    norm_num at this fz; linarith
  have b1 : b < 0.9319 := by
    by_contra no
    have := mul_le_mul (not_lt.mp no) hL (by norm_num) (by linarith)
    norm_num at this fw; linarith
  -- `a = h + ξ / (2 h)`, `b = h + x / (2 h)`
  have ea : (a - h) * (2 * h) = ξ := by rw [hξ]; linarith
  have eb : (b - h) * (2 * h) = x := by rw [hx]; linarith
  have ah : h ≤ a := by
    by_contra no
    have := mul_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp no)) (by positivity : 0 < 2 * h)
    linarith
  have aξ : ξ ≤ 1.720348 * (a - 0.860174) := by
    have h3 : 0 ≤ (h - 0.860174) * (1.720348 - 2 * (a - h)) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hb : 1.720348 * (0.860174 - b) ≤ y := by
    rcases le_total h b with k | k
    · linarith
    · have h3 : 0 ≤ (h - b) * (h - 0.860174) := mul_nonneg (by linarith) (by linarith)
      linarith
  have d0 : 0.890 ≤ ‖Y i - Y j‖ := le_of_sq_le_sq (by rw [← hq]; norm_num at o1 ⊢; linarith) (norm_nonneg _)
  exact four_contra g hY sep hn ij iz iw jz jw zw ni nj na nb hL hU h2 sa sb d0 con ah a1 b1 x0 aξ hb
    (fun x₁ y₁ k1 _ k3 k4 k5 => y_bound x0 k1 o1 q1 k3 k4 k5 o3)

theorem cert_four : four.Cert where
  toGood := good_of four_base
  free := four_free
  pairs := four_pair
  side1 := fun c hc => by
    rw [← List.take_append_drop 2 four.cases, List.mem_append] at hc
    exact hc.elim (List.all_eq_true.mp four_side10 c) (List.all_eq_true.mp four_side11 c)
  side2 := fun c hc => by
    rw [← List.take_append_drop 2 four.cases, List.mem_append] at hc
    exact hc.elim (List.all_eq_true.mp four_side20 c) (List.all_eq_true.mp four_side21 c)
  cross := fun c hc => by
    rw [← List.take_append_drop 2 four.cases, List.mem_append] at hc
    exact hc.elim (List.all_eq_true.mp four_cross0 c) (List.all_eq_true.mp four_cross1 c)
  total := four_total
  ends := by decide +kernel

theorem s11 (h7 : S07) (h10 : S10) : S11 := by
  intro Y hY A i j ⟨ij, hd⟩
  obtain ⟨hU, _⟩ := h7 Y hY
  have hy := hY.1.2
  have sep : ∀ i j, i ≠ j → 0.63 < ‖Y i - Y j‖ := fun i j ij => by have := (h7 Y hY).2 i j ij; rw [chord] at this; linarith
  have cap := h10 Y hY.1 hU.le
  obtain ⟨n, hn, ni, nj, c⟩ := exposed_or hy i j
  by_contra no
  rcases c with ⟨m, d, mi, mj, lt⟩ | ⟨z, zi, zj, w0, x0⟩ | ⟨z, z', zz, zi, zj, zi', zj', _, _, s⟩
  · exact no (edge_of_exposed hY.1 A (by norm_num) cap ij mi mj lt)
  · have te := inner_eq_chord hy i j
    have d0 := sep i j ij
    have d1 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have far : ∀ k l, k ≠ l → ⟪Y k, Y l⟫ ≤ 0.80155 := by
      intro k l kl
      have e1 := inner_eq_chord hy k l
      have e2 := pow_le_pow_left₀ (by norm_num) (sep k l kl).le 2
      norm_num at e2 ⊢
      linarith
    norm_num at d1
    have := (obst1 (by positivity) (by norm_num; exact d1) (normal_sq (normal_part (hy i) (hy j) hn (hy z) ni nj) (by linarith) rfl
      (by positivity : 0 < ‖Y i - Y j‖^2) (by linarith)) rfl te (far i z zi.symm) (far j z zj.symm) x0).2.2
    rw [w0] at this; norm_num at this
  · rcases le_or_gt 0 (⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫) with h | h
    · exact absurd (obstructed cert_four hY sep hn ij zi.symm zi'.symm zj.symm zj'.symm zz ni nj hd h s) (not_lt.mpr hU.le)
    · rcases le_or_gt 0 (⟪Y i, Y z'⟫ + ⟪Y j, Y z'⟫ - 1 - ⟪Y i, Y j⟫) with h' | h'
      · exact absurd (obstructed cert_four hY sep hn ij zi'.symm zi.symm zj'.symm zj.symm zz.symm ni nj hd h' (by linarith)) (not_lt.mpr hU.le)
      · rename_i w1 w2
        have := mul_neg_of_neg_of_pos h (abs_pos.mpr w2.ne)
        have := mul_neg_of_neg_of_pos h' (abs_pos.mpr w1.ne')
        linarith

end T21.Two
