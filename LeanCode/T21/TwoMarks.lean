import T21.TwoBound

/-! The lower bound with two marked points and polynomial shifts up to order three. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

/-- Angular factors without a square root: `w = v - t u`, `q = (1 - t²)(1 - u²)`. -/
def facT : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, w, _ => w
  | 2, w, q => 2*w^2 - q
  | 3, w, q => 4*w^3 - 3*w*q
  | _, _, _ => 0

theorem fac_scale (k : ℕ) (hk : k ≤ 3) {s u w : ℝ} (hs : s ≠ 0) :
    s^k * fac k u (w / s) = facT k w (s^2 * (1 - u^2)) := by
  interval_cases k <;> simp only [fac, facT] <;> field_simp

/-- Products of the summed shifts at a pair with angle `θ`. -/
def gram (l : ℕ) (q : Poly) (θ : ℝ) (k j : ℕ) : ℝ :=
  Real.sin θ^(k+j) * (2 * (ev (sameP l q k j).1 1 + cv (crossP l q k j) θ) / 2097152)

/-- The free part of the shift. -/
def pull (N : ℕ) (h : ℕ → ℕ → ℝ) (t u v : ℝ) : ℝ :=
  ∑ l ∈ Icc 1 N, ∑ k ∈ range 4, h l k * (D l k u * facT k (v - t*u) ((1-t^2)*(1-u^2)))

structure Frame (x y : V) (t θ : ℝ) (e e' : V) : Prop where
  ox : Ortho x e
  oy : Ortho y e'
  hy : y = cur x e θ
  he' : e' = Real.sin θ • x - Real.cos θ • e
  hx : x = cur y e' θ
  he : e = Real.sin θ • y - Real.cos θ • e'
  c : Real.cos θ = t
  s : 0 < Real.sin θ
  ex : ∀ z, ⟪e, z⟫ = (⟪y, z⟫ - t * ⟪x, z⟫) / Real.sin θ
  ey : ∀ z, ⟪e', z⟫ = (⟪x, z⟫ - t * ⟪y, z⟫) / Real.sin θ

theorem exists_frame {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h0 : -1 < ⟪x, y⟫) (h1 : ⟪x, y⟫ < 1) :
    ∃ θ e e', Frame x y ⟪x, y⟫ θ e e' := by
  set t := ⟪x, y⟫ with ht
  have c : Real.cos (Real.arccos t) = t := Real.cos_arccos h0.le h1.le
  have s2 : Real.sin (Real.arccos t)^2 = 1 - t^2 := by
    have := Real.sin_sq_add_cos_sq (Real.arccos t); rw [c] at this; linarith
  have s : 0 < Real.sin (Real.arccos t) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr h1)
      ((Real.arccos_lt_pi).mpr h0)
  set S := Real.sin (Real.arccos t) with hS
  have s0 := s.ne'
  have ex : ∀ z, ⟪S⁻¹ • (y - t • x), z⟫ = (⟪y, z⟫ - t * ⟪x, z⟫) / S := by
    intro z; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]; field_simp
  have ey : ∀ z, ⟪S⁻¹ • (x - t • y), z⟫ = (⟪x, z⟫ - t * ⟪y, z⟫) / S := by
    intro z; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]; field_simp
  have xx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have yy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have yx : ⟪y, x⟫ = t := by rw [real_inner_comm]
  have unit : ∀ a : V, ⟪a, a⟫ = 1 → ‖a‖ = 1 := by
    intro a h; rw [real_inner_self_eq_norm_sq] at h
    have := norm_nonneg a; nlinarith
  have ox : Ortho x (S⁻¹ • (y - t • x)) := ⟨hx, unit _ (by
    rw [ex, inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, xx, yy, yx, ← ht]
    field_simp; rw [s2]; ring), by rw [real_inner_comm, ex, yx, xx]; simp⟩
  have oy : Ortho y (S⁻¹ • (x - t • y)) := ⟨hy, unit _ (by
    rw [ey, inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, xx, yy, yx, ← ht]
    field_simp; rw [s2]; ring), by rw [real_inner_comm, ey, yy, ← ht]; simp⟩
  have cancel : ∀ a : V, S • S⁻¹ • a = a := fun a => by rw [smul_smul, mul_inv_cancel₀ s0, one_smul]
  have key : ∀ a b : V, S⁻¹ • (a - t • b) = S • a - t • S⁻¹ • (b - t • a) := by
    intro a b
    have r : S = S⁻¹ * (1 - t^2) := by rw [← s2]; field_simp
    nth_rewrite 2 [r]
    module
  refine ⟨Real.arccos t, S⁻¹ • (y - t • x), S⁻¹ • (x - t • y), ox, oy, ?_, ?_, ?_, ?_, c, s, ex, ey⟩
  · rw [cur, c, ← hS, cancel]; module
  · rw [c, ← hS]; exact key x y
  · rw [cur, c, ← hS, cancel]; module
  · rw [c, ← hS]; exact key y x

/-- The shift of degree `l` at both points. -/
def bothShift (h : ℕ → ℕ → ℝ) (x y e e' : V) (S : ℝ) (l : ℕ) : Feat l :=
  ∑ k ∈ range 4, (h l k * S^k) • (shift l x e k + shift l y e' k)

theorem bothShift_eval (h : ℕ → ℕ → ℝ) {x y e e' z : V} {t θ : ℝ} (f : Frame x y t θ e e')
    (hz : ‖z‖ = 1) (l : ℕ) :
    ⟪bothShift h x y e e' (Real.sin θ) l, feat l z⟫ = ∑ k ∈ range 4, h l k *
      (D l k ⟪x, z⟫ * facT k (⟪y, z⟫ - t * ⟪x, z⟫) ((1-t^2)*(1-⟪x, z⟫^2)) +
        D l k ⟪y, z⟫ * facT k (⟪x, z⟫ - t * ⟪y, z⟫) ((1-t^2)*(1-⟪y, z⟫^2))) := by
  rw [bothShift, sum_inner]
  refine sum_congr rfl fun k hk => ?_
  have k3 : k ≤ 3 := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hk)
  have s2 : Real.sin θ^2 = 1 - t^2 := by
    have := Real.sin_sq_add_cos_sq θ; rw [f.c] at this; linarith
  rw [real_inner_comm, inner_smul_right, inner_add_right, shift_eval l f.ox hz k k3,
    shift_eval l f.oy hz k k3, f.ex, f.ey, ← s2, ← fac_scale k k3 f.s.ne', ← fac_scale k k3 f.s.ne']
  ring

theorem bothShift_norm (h : ℕ → ℕ → ℝ) {x y e e' : V} {t θ : ℝ} (f : Frame x y t θ e e')
    (l : ℕ) {q : Poly} (hq : IsLeg l q) :
    ‖bothShift h x y e e' (Real.sin θ) l‖^2 =
      ∑ k ∈ range 4, ∑ j ∈ range 4, h l k * h l j * gram l q θ k j := by
  rw [← real_inner_self_eq_norm_sq, bothShift, sum_inner]
  refine sum_congr rfl fun k hk => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j hj => ?_
  have k3 : k ≤ 3 := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hk)
  have a := shift_same l hq f.ox k j k3
  have b := shift_same l hq f.oy k j k3
  have c := shift_cross l hq f.ox θ k j k3
  have d := shift_cross l hq f.oy θ k j k3
  rw [← f.hy, ← f.he'] at c
  rw [← f.hx, ← f.he] at d
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, a, b, c, d,
    gram]
  ring

theorem others_card {i j : Label} (hij : i ≠ j) : (({i, j} : Finset Label)ᶜ).card = 19 := by
  rw [card_compl, card_pair hij]; rfl

/-- The stationarity equations of both points along the connecting direction. -/
theorem pair_force {Y : Config} (hY : minimizes Y) {i j : Label} (hij : i ≠ j) :
    (1 + ⟪Y i, Y j⟫) * ‖Y i - Y j‖⁻¹ + ∑ z ∈ ({i, j} : Finset Label)ᶜ,
      ((⟪Y j, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y i, Y z⟫) * (‖Y i - Y z‖⁻¹)^3 +
        (⟪Y i, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y j, Y z⟫) * (‖Y j - Y z‖⁻¹)^3) = 0 := by
  have st := stationary_of_minimizes hY
  have a := directed_force st i j
  have b := directed_force st j i
  have e1 : (univ.erase i : Finset Label) = insert j ({i, j} : Finset Label)ᶜ := by
    ext z; simp only [mem_erase, mem_univ, and_true, mem_insert, mem_compl, mem_singleton]
    by_cases h : z = j
    · simp [h, hij.symm]
    · simp [h]
  have e2 : (univ.erase j : Finset Label) = insert i ({i, j} : Finset Label)ᶜ := by
    ext z; simp only [mem_erase, mem_univ, and_true, mem_insert, mem_compl, mem_singleton]
    by_cases h : z = i
    · simp [h, hij]
    · simp [h]
  rw [e1, sum_insert (by simp), force_diag hY.1 hij] at a
  rw [e2, sum_insert (by simp), force_diag hY.1 hij.symm] at b
  rw [real_inner_comm, norm_sub_rev] at b
  simp only [tangentProduct] at a b
  rw [sum_add_distrib]
  have a' := sum_congr (s₁ := ({i, j} : Finset Label)ᶜ) rfl fun z _ =>
    mul_comm ((‖Y i - Y z‖⁻¹)^3) (⟪Y j, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y i, Y z⟫)
  have b' := sum_congr (s₁ := ({i, j} : Finset Label)ᶜ) rfl fun z _ =>
    mul_comm ((‖Y j - Y z‖⁻¹)^3) (⟪Y i, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y j, Y z⟫)
  rw [a'] at a
  simp only [real_inner_comm (Y i) (Y j)] at b
  rw [b'] at b
  linarith

/-- The function of one free point. -/
def freeTerm (N : ℕ) (h : ℕ → ℕ → ℝ) (c t u v r s : ℝ) : ℝ :=
  r⁻¹ + s⁻¹ + (pull N h t u v + pull N h t v u) + c * ((v - t*u) * r⁻¹^3 + (u - t*v) * s⁻¹^3)

theorem two_marks {Y : Config} (hY : minimizes Y) {i j : Label} (hij : i ≠ j)
    (N : ℕ) (hN : N < 22) (p : ℕ → ℝ) (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹)
    (h : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ k, h l k = 0))
    (c : ℝ) (h0 : -1 < ⟪Y i, Y j⟫) {θ : ℝ} (hc : Real.cos θ = ⟪Y i, Y j⟫) (hs0 : 0 < Real.sin θ) :
    (1 + c * (1 + ⟪Y i, Y j⟫)) * ‖Y i - Y j‖⁻¹ + 19 / 2 * (19 * p 0 - ∑ l ∈ range (N+1), p l) -
      1 / 2 * (∑ l ∈ Icc 1 N, ρ l *
        ∑ k ∈ range 4, ∑ j ∈ range 4, h l k * h l j * gram l (leg.getD l []) θ k j) +
      ∑ z ∈ ({i, j} : Finset Label)ᶜ, freeTerm N h c ⟪Y i, Y j⟫ ⟪Y i, Y z⟫ ⟪Y j, Y z⟫
        ‖Y i - Y z‖ ‖Y j - Y z‖ ≤ energy Y := by
  have hy := hY.1.2
  have h1 : ⟪Y i, Y j⟫ < 1 := by
    rw [inner_eq_chord hy]
    have : 0 < ‖Y i - Y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hY.1.1.ne hij))
    nlinarith [sq_pos_of_pos this]
  obtain ⟨θ', e, e', f⟩ := exists_frame (hy i) (hy j) h0 h1
  have cs : Real.cos θ' = Real.cos θ := by rw [f.c, hc]
  have ss : Real.sin θ' = Real.sin θ := by
    have a := Real.sin_sq_add_cos_sq θ
    have b := Real.sin_sq_add_cos_sq θ'
    rw [cs] at b
    have := f.s
    nlinarith
  have gg : ∀ l k j, gram l (leg.getD l []) θ' k j = gram l (leg.getD l []) θ k j := by
    intro l k j; simp only [gram, cv, cs, ss]
  have E := free_energy hy (({i, j} : Finset Label)ᶜ) N p
    (bothShift h (Y i) (Y j) e e' (Real.sin θ'))
    (fun l => ρ l * ∑ k ∈ range 4, ∑ j ∈ range 4, h l k * h l j * gram l (leg.getD l []) θ k j)
    (by
      intro l hl
      have q := isLeg_leg l (by have := (mem_Icc.mp hl).2; omega)
      have n := bothShift_norm h f l q
      simp only [gg] at n
      rcases (hρ l hl).2 with a | a
      · rw [← n]; exact pays_of (hρ l hl).1 a _
      · have z : bothShift h (Y i) (Y j) e e' (Real.sin θ') l = 0 := by simp [bothShift, a]
        have z' : (ρ l * ∑ k ∈ range 4, ∑ j ∈ range 4, h l k * h l j * gram l (leg.getD l []) θ k j) = 0 := by
          simp [a]
        beta_reduce
        rw [z, z']; exact pays_zero (hρ l hl).1)
    (fun _ _ => 0) (fun a b hab => by simpa using hp a b hab)
  have S := energy_split Y {i, j}
  have F := congrArg (c * ·) (pair_force hY hij)
  simp only [mul_zero] at F
  have m : ∑ a ∈ ({i, j} : Finset Label), ∑ b ∈ ({i, j} : Finset Label), ‖Y a - Y b‖⁻¹ =
      2 * ‖Y i - Y j‖⁻¹ := by
    rw [sum_pair hij, sum_pair hij, sum_pair hij, norm_sub_rev (Y j) (Y i)]; simp; ring
  have T : ∑ z ∈ ({i, j} : Finset Label)ᶜ, freeTerm N h c ⟪Y i, Y j⟫ ⟪Y i, Y z⟫ ⟪Y j, Y z⟫
        ‖Y i - Y z‖ ‖Y j - Y z‖ =
      (∑ b ∈ ({i, j} : Finset Label)ᶜ, ∑ a ∈ ({i, j} : Finset Label), ‖Y a - Y b‖⁻¹) +
      (∑ z ∈ ({i, j} : Finset Label)ᶜ, ∑ l ∈ Icc 1 N,
        ⟪bothShift h (Y i) (Y j) e e' (Real.sin θ') l, feat l (Y z)⟫) +
      c * ∑ z ∈ ({i, j} : Finset Label)ᶜ,
        ((⟪Y j, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y i, Y z⟫) * (‖Y i - Y z‖⁻¹)^3 +
          (⟪Y i, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y j, Y z⟫) * (‖Y j - Y z‖⁻¹)^3) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [sum_pair hij, bothShift_eval h f (hy z), freeTerm, pull, ← sum_add_distrib, mul_add]
  rw [T]
  rw [others_card hij] at E
  rw [m] at S
  simp only [sum_const_zero, add_zero] at E
  push_cast at E
  rw [mul_add] at F
  linarith

end T21.Two
