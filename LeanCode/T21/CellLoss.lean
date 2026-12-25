import T21.CellPair

/-! **The remainder of a centre is a sum of squares of quadratic forms** that do not depend on the centre: one square for a pair, one for a point. -/

namespace T21.Ref.Cell
open Finset
open scoped RealInnerProductSpace

/-- The scalar inequality of a class of pairs: `c0` the bound of the cosine between the chord `s ∈ [s1, s2]` of the centre and the direction of the
region, `E` the bound of `|e|`, `τ` the charge of the points, `a h² - b` the feature. `w` is the change of the chord over `|e|`, `z = |e| / s`,
`w - z (1 - w²) / 2` the cosine between `e` and the chord, `h` the cosine between `e` and the direction (Gram determinant), `ω = |e|² / D`. -/
def ClassLam (c0 s1 s2 E τ a b : ℝ) : Prop :=
  ∀ s w z h c ω : ℝ, s1 ≤ s → s ≤ s2 → |w| ≤ 1 → 0 ≤ z → z * s ≤ E → 63 / 100 ≤ s * (1 + w * z) → c0 ≤ c → c ≤ 1 → |h| ≤ 1 →
    (h - c * (w - z * (1 - w ^ 2) / 2)) ^ 2 ≤ (1 - c ^ 2) * (1 - (w - z * (1 - w ^ 2) / 2) ^ 2) → 0 ≤ ω → ω ≤ 2 →
    2 * (lam w (1 + w * z) / s ^ 5 - (a * h ^ 2 - b) ^ 2) * ω ^ 2 + ω * kap w (1 + w * z) / (4 * s ^ 3) ≤ τ

/-- The square of a pair. -/
noncomputable def zp (l A B : ℝ) (g e : V) : ℝ := l * (A * ⟪g, e⟫ ^ 2 - B * ‖g‖ ^ 2 * ‖e‖ ^ 2)

/-- The Gram determinant of three directions. -/
theorem gram3 {x g e : V} (hx : x ≠ 0) (hg : g ≠ 0) (he : e ≠ 0) :
    (⟪g, e⟫ / (‖g‖ * ‖e‖) - ⟪g, x⟫ / (‖g‖ * ‖x‖) * (⟪x, e⟫ / (‖x‖ * ‖e‖))) ^ 2 ≤
      (1 - (⟪g, x⟫ / (‖g‖ * ‖x‖)) ^ 2) * (1 - (⟪x, e⟫ / (‖x‖ * ‖e‖)) ^ 2) := by
  have nx := norm_ne_zero_iff.mpr hx
  have ng := norm_ne_zero_iff.mpr hg
  have ne := norm_ne_zero_iff.mpr he
  set c := ⟪g, x⟫ / (‖g‖ * ‖x‖) with hc
  set p := ⟪x, e⟫ / (‖x‖ * ‖e‖) with hp
  set h := ⟪g, e⟫ / (‖g‖ * ‖e‖) with hh
  have c' : ⟪g, x⟫ = c * (‖g‖ * ‖x‖) := by rw [hc]; field_simp
  have p' : ⟪x, e⟫ = p * (‖x‖ * ‖e‖) := by rw [hp]; field_simp
  have h' : ⟪g, e⟫ = h * (‖g‖ * ‖e‖) := by rw [hh]; field_simp
  have c'' : ⟪x, g⟫ = c * (‖g‖ * ‖x‖) := by rw [real_inner_comm, c']
  have p'' : ⟪e, x⟫ = p * (‖x‖ * ‖e‖) := by rw [real_inner_comm, p']
  have k := real_inner_mul_inner_self_le (‖g‖⁻¹ • g - (c * ‖x‖⁻¹) • x) (‖e‖⁻¹ • e - (p * ‖x‖⁻¹) • x)
  have k1 : ⟪‖g‖⁻¹ • g - (c * ‖x‖⁻¹) • x, ‖e‖⁻¹ • e - (p * ‖x‖⁻¹) • x⟫ = h - c * p := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq x, c', p', h']; field_simp; ring
  have k2 : ⟪‖g‖⁻¹ • g - (c * ‖x‖⁻¹) • x, ‖g‖⁻¹ • g - (c * ‖x‖⁻¹) • x⟫ = 1 - c ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq g, c', c'']; field_simp; ring
  have k3 : ⟪‖e‖⁻¹ • e - (p * ‖x‖⁻¹) • x, ‖e‖⁻¹ • e - (p * ‖x‖⁻¹) • x⟫ = 1 - p ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq e, p', p'']; field_simp; ring
  rw [k1, k2, k3] at k
  rw [pow_two (h - c * p)]; exact k

theorem cos_abs {g e : V} (hg : g ≠ 0) (he : e ≠ 0) : |⟪g, e⟫ / (‖g‖ * ‖e‖)| ≤ 1 := by
  have ng := norm_pos_iff.mpr hg
  have ne := norm_pos_iff.mpr he
  rw [abs_div, abs_of_pos (mul_pos ng ne), div_le_one (mul_pos ng ne)]
  exact abs_real_inner_le_norm _ _

/-- **One pair**: the remainder and the mixed term of the points are below a square and the fourth powers of the points. -/
theorem pair_loss {x e g : V} (hx : x ≠ 0) (hg : g ≠ 0) (he : e ≠ 0) (hr : x + e ≠ 0) {c0 s1 s2 E A B l τ Di Dj : ℝ}
    (C : ClassLam c0 s1 s2 E τ (l * ‖g‖ ^ 2 * A) (l * ‖g‖ ^ 2 * B)) (hc : c0 * (‖g‖ * ‖x‖) ≤ ⟪g, x⟫) (h1 : s1 ≤ ‖x‖) (h2 : ‖x‖ ≤ s2)
    (hE : ‖e‖ ≤ E) (hρ : 63 / 100 ≤ ‖x + e‖) (hD : ‖e‖ ^ 2 ≤ 2 * (Di + Dj)) (hτ : 0 ≤ τ) :
    4 * (‖e‖ ^ 4 / ‖x‖ ^ 5 * lam ((‖x + e‖ - ‖x‖) / ‖e‖) (‖x + e‖ / ‖x‖)) + (Di + Dj) * (‖e‖ ^ 2 * kap ((‖x + e‖ - ‖x‖) / ‖e‖) (‖x + e‖ / ‖x‖) / (2 * ‖x‖ ^ 3)) ≤
      4 * zp l A B g e ^ 2 + 4 * τ * (Di ^ 2 + Dj ^ 2) := by
  have nx := norm_pos_iff.mpr hx
  have ng := norm_pos_iff.mpr hg
  have ne := norm_pos_iff.mpr he
  have nr := norm_pos_iff.mpr hr
  have G := gram3 hx hg he
  have Hc := cos_abs hg hx
  have c1 : c0 ≤ ⟪g, x⟫ / (‖g‖ * ‖x‖) := by rw [le_div_iff₀ (by positivity)]; exact hc
  set s := ‖x‖
  set r := ‖x + e‖
  set k := ‖e‖
  have hs : r ^ 2 = s ^ 2 + 2 * ⟪x, e⟫ + k ^ 2 := norm_add_sq_real x e
  have hw : |r - s| ≤ k := by
    have := abs_norm_sub_norm_le (x + e) x
    rwa [add_sub_cancel_left] at this
  rw [cos_exact nx ne hs] at G
  set w := (r - s) / k
  have w1 : |w| ≤ 1 := by rw [abs_div, abs_of_pos ne, div_le_one ne]; exact hw
  have e1 : r / s = 1 + w * (k / s) := by simp only [w]; field_simp; ring
  set h := ⟪g, e⟫ / (‖g‖ * k) with hh
  have k2 : 0 < k ^ 2 := by positivity
  have D0 : 0 < Di + Dj := by linarith
  set D := Di + Dj
  have c := C s w (k / s) h _ (k ^ 2 / D) h1 h2 w1 (by positivity) (by rwa [div_mul_cancel₀ _ nx.ne']) (by rw [← e1, mul_div_cancel₀ _ nx.ne']; exact hρ)
    c1 (abs_le.mp Hc).2 (cos_abs hg he) G (by positivity) (by rw [div_le_iff₀ D0]; exact hD)
  rw [← e1] at c
  set L := lam w (r / s)
  set K := kap w (r / s)
  have z2 : zp l A B g e = k ^ 2 * (l * ‖g‖ ^ 2 * A * h ^ 2 - l * ‖g‖ ^ 2 * B) := by
    have : ⟪g, e⟫ = h * (‖g‖ * k) := by rw [hh]; field_simp
    unfold zp
    rw [this]
    ring
  rw [z2]
  set f := l * ‖g‖ ^ 2 * A * h ^ 2 - l * ‖g‖ ^ 2 * B
  have q2 : 4 * (k ^ 4 / s ^ 5 * L) + D * (k ^ 2 * K / (2 * s ^ 3)) - 4 * (k ^ 2 * f) ^ 2 ≤ 2 * τ * D ^ 2 := by
    have e1 : 4 * (k ^ 4 / s ^ 5 * L) + D * (k ^ 2 * K / (2 * s ^ 3)) - 4 * (k ^ 2 * f) ^ 2 =
        2 * D ^ 2 * (2 * (L / s ^ 5 - f ^ 2) * (k ^ 2 / D) ^ 2 + k ^ 2 / D * K / (4 * s ^ 3)) := by field_simp; ring
    have e2 : 2 * τ * D ^ 2 = 2 * D ^ 2 * τ := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  have s3 : D ^ 2 ≤ 2 * (Di ^ 2 + Dj ^ 2) := by linarith only [sq_nonneg (Di - Dj), show D ^ 2 = Di ^ 2 + 2 * Di * Dj + Dj ^ 2 by ring]
  have s4 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 2 * τ)
  linarith

theorem kap_le {s r k : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k) (hw : |r - s| ≤ k) :
    k ^ 2 * kap ((r - s) / k) (r / s) / (2 * s ^ 3) ≤ k ^ 2 / (s ^ 2 * r) := by
  have w1 : ((r - s) / k) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    exact sq_le_sq' (by linarith [abs_le.mp hw]) (abs_le.mp hw).2
  have a : kap ((r - s) / k) (r / s) ≤ 2 * s / r := by
    have b : (1 + 2 / (r / s)) * ((r - s) / k) ^ 2 ≤ 1 + 2 / (r / s) := mul_le_of_le_one_right (by positivity) w1
    have c : 2 / (r / s) = 2 * s / r := by field_simp
    unfold kap
    rw [c] at b ⊢
    linarith
  have e : k ^ 2 / (s ^ 2 * r) = k ^ 2 * (2 * s / r) / (2 * s ^ 3) := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)

/-- The data of a region in real numbers, for the pairs `i < j` and the points. -/
structure RegR where
  g : Config
  c0 : Fin 21 → Fin 21 → ℝ
  s1 : Fin 21 → Fin 21 → ℝ
  s2 : Fin 21 → Fin 21 → ℝ
  E : ℝ
  A : Fin 21 → Fin 21 → ℝ
  B : Fin 21 → Fin 21 → ℝ
  l : Fin 21 → Fin 21 → ℝ
  τ : Fin 21 → Fin 21 → ℝ
  μ : ℝ
  ν : Fin 21 → ℝ

/-- The conditions of a pair of a region for the centre `c` and the configuration `Y`. -/
structure RegR.Pair (R : RegR) (c Y : Config) (i j : Fin 21) : Prop where
  C : ClassLam (R.c0 i j) (R.s1 i j) (R.s2 i j) R.E (R.τ i j) (R.l i j * ‖R.g i - R.g j‖ ^ 2 * R.A i j) (R.l i j * ‖R.g i - R.g j‖ ^ 2 * R.B i j)
  g0 : R.g i - R.g j ≠ 0
  x0 : c i - c j ≠ 0
  y0 : Y i - Y j ≠ 0
  ca : R.c0 i j * (‖R.g i - R.g j‖ * ‖c i - c j‖) ≤ ⟪R.g i - R.g j, c i - c j⟫
  sl : R.s1 i j ≤ ‖c i - c j‖
  sh : ‖c i - c j‖ ≤ R.s2 i j
  eh : ‖(Y - c) i - (Y - c) j‖ ≤ R.E
  rl : 63 / 100 ≤ ‖Y i - Y j‖
  t0 : 0 ≤ R.τ i j

/-- The sum of the squares of a region. -/
noncomputable def RegR.sq (R : RegR) (d : Config) : ℝ :=
  pairSum (fun i j => zp (R.l i j) (R.A i j) (R.B i j) (R.g i - R.g j) (d i - d j) ^ 2) + ∑ i, (R.ν i * ‖d i‖ ^ 2) ^ 2

/-- `ε i`. -/
noncomputable def ep (c : Config) (i : Fin 21) : ℝ := 1 - ‖c i‖ ^ 2

theorem radial {c Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (i : Fin 21) : ‖(Y - c) i‖ ^ 2 = ep c i - 2 * ⟪c i, (Y - c) i⟫ := by
  rw [Pi.sub_apply, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hY, ep, real_inner_comm]; ring
theorem radial' {c Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (i : Fin 21) : 2 * ⟪Y i, (Y - c) i⟫ = ‖(Y - c) i‖ ^ 2 + ep c i := by
  rw [Pi.sub_apply, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hY, ep]; ring

theorem pairSum_nodes (t : Fin 21 → Fin 21 → ℝ) (D : Fin 21 → ℝ) :
    pairSum (fun i j => t i j * (D i + D j)) = ∑ i, (∑ j, if i < j then t i j else if j < i then t j i else 0) * D i := by
  have a : ∀ i, (∑ j, if i < j then t i j else if j < i then t j i else 0) * D i =
      (∑ j, if i < j then t i j * D i else 0) + ∑ j, if j < i then t j i * D i else 0 := by
    intro i
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_pos h, if_neg h.not_gt, add_zero]
    · subst h; simp
    · rw [if_neg h.not_gt, if_pos h, if_neg h.not_gt, if_pos h, zero_add]
  simp only [a, sum_add_distrib]
  rw [sum_comm (f := fun i j => if j < i then t j i * D i else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **The energy of a stationary configuration against a centre.** -/
theorem center_lower (R : RegR) {c Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (H : ∀ i j, i < j → R.Pair c Y i j) (hν : ∀ i, (∑ j, if i < j then R.τ i j else if j < i then R.τ j i else 0) + R.μ ≤ R.ν i ^ 2)
    (hμ : 0 ≤ R.μ) (hε : ∀ i, 0 ≤ ep c i) :
    (pairSum fun i j => pf ‖c i - c j‖ ⟪c i - c j, (Y - c) i - (Y - c) j⟫ (‖(Y - c) i - (Y - c) j‖ ^ 2)
        (⟪c i, (Y - c) i⟫ + ⟪c j, (Y - c) j⟫) (‖(Y - c) i‖ ^ 2 + ‖(Y - c) j‖ ^ 2) (ep c i + ep c j) -
        (ep c i + ep c j) * (‖(Y - c) i - (Y - c) j‖ ^ 2 / (‖c i - c j‖ ^ 2 * ‖Y i - Y j‖))) +
      16 * R.μ * ∑ i, ⟪c i, (Y - c) i⟫ ^ 2 - 4 * R.μ * ∑ i, ep c i ^ 2 ≤ 12 * energy Y + 4 * R.sq (Y - c) := by
  set d := Y - c with hd
  have key : ∀ i j, i < j → pf ‖c i - c j‖ ⟪c i - c j, d i - d j⟫ (‖d i - d j‖ ^ 2) (⟪c i, d i⟫ + ⟪c j, d j⟫) (‖d i‖ ^ 2 + ‖d j‖ ^ 2) (ep c i + ep c j) -
        (ep c i + ep c j) * (‖d i - d j‖ ^ 2 / (‖c i - c j‖ ^ 2 * ‖Y i - Y j‖)) ≤
      4 * (3 / ‖Y i - Y j‖ + ⟪Y i - Y j, d i - d j⟫ / ‖Y i - Y j‖ ^ 3 - (2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫) / 4 / ‖Y i - Y j‖) +
      (4 * zp (R.l i j) (R.A i j) (R.B i j) (R.g i - R.g j) (d i - d j) ^ 2 + 4 * R.τ i j * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2)) := by
    intro i j hij
    have h := H i j hij
    have nx := norm_pos_iff.mpr h.x0
    have nr := norm_pos_iff.mpr h.y0
    have yx : Y i - Y j = (c i - c j) + (d i - d j) := by simp only [hd, Pi.sub_apply]; abel
    have e1 : 2 * ⟪Y i, d i⟫ + 2 * ⟪Y j, d j⟫ = (‖d i‖ ^ 2 + ‖d j‖ ^ 2) + (ep c i + ep c j) := by
      rw [radial' hY, radial' hY]; ring
    have e2 : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 = (ep c i + ep c j) - 2 * (⟪c i, d i⟫ + ⟪c j, d j⟫) := by
      rw [radial hY, radial hY]; ring
    rw [e1]
    by_cases z : d i - d j = 0
    · have : ‖Y i - Y j‖ = ‖c i - c j‖ := by rw [yx, z, add_zero]
      rw [z, this, inner_zero_right, inner_zero_right, norm_zero]
      have a := pair_zero nx e2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero, sub_zero, add_zero] at a ⊢
      rw [a]
      have := h.t0
      have : 0 ≤ 4 * zp (R.l i j) (R.A i j) (R.B i j) (R.g i - R.g j) 0 ^ 2 + 4 * R.τ i j * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2) := by positivity
      linarith
    · have ne := norm_pos_iff.mpr z
      have hs : ‖Y i - Y j‖ ^ 2 = ‖c i - c j‖ ^ 2 + 2 * ⟪c i - c j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by rw [yx]; exact norm_add_sq_real _ _
      have hw : |‖Y i - Y j‖ - ‖c i - c j‖| ≤ ‖d i - d j‖ := by
        have := abs_norm_sub_norm_le (Y i - Y j) (c i - c j)
        rwa [show Y i - Y j - (c i - c j) = d i - d j by rw [yx]; abel] at this
      have a := pair_exact nx nr ne hs e2
      have a2 := mul_le_mul_of_nonneg_left (kap_le nx nr ne hw) (add_nonneg (hε i) (hε j))
      have hD2 : ‖d i - d j‖ ^ 2 ≤ 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
        have := parallelogram_law_with_norm ℝ (d i) (d j)
        nlinarith [mul_self_nonneg ‖d i + d j‖]
      have b := pair_loss (Di := ‖d i‖ ^ 2) (Dj := ‖d j‖ ^ 2) h.x0 h.g0 z (by rw [← yx]; exact h.y0) h.C h.ca h.sl h.sh h.eh (by rw [← yx]; exact h.rl) hD2 h.t0
      rw [← yx] at b
      have c1 : ⟪Y i - Y j, d i - d j⟫ = ⟪c i - c j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
        rw [yx, inner_add_left, real_inner_self_eq_norm_sq]
      rw [c1]
      linarith
  have sum := pairSum_le key
  rw [pairSum_add] at sum
  rw [← energy_center hY sy (c := c)] at sum
  have s1 : pairSum (fun i j => 4 * zp (R.l i j) (R.A i j) (R.B i j) (R.g i - R.g j) (d i - d j) ^ 2 + 4 * R.τ i j * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2)) =
      4 * pairSum (fun i j => zp (R.l i j) (R.A i j) (R.B i j) (R.g i - R.g j) (d i - d j) ^ 2) +
      4 * ∑ i, (∑ j, if i < j then R.τ i j else if j < i then R.τ j i else 0) * (‖d i‖ ^ 2) ^ 2 := by
    rw [← pairSum_nodes R.τ fun i => (‖d i‖ ^ 2) ^ 2, ← pairSum_mul, ← pairSum_mul, ← pairSum_add]
    exact pairSum_congr fun i j _ => by ring
  have s2 : ∑ i, (∑ j, if i < j then R.τ i j else if j < i then R.τ j i else 0) * (‖d i‖ ^ 2) ^ 2 + R.μ * ∑ i, (‖d i‖ ^ 2) ^ 2 ≤
      ∑ i, (R.ν i * ‖d i‖ ^ 2) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (hν i) (sq_nonneg (‖d i‖ ^ 2))
    have e : (R.ν i * ‖d i‖ ^ 2) ^ 2 = R.ν i ^ 2 * (‖d i‖ ^ 2) ^ 2 := by ring
    rw [e]
    linarith
  have s3 : 4 * ∑ i, ⟪c i, d i⟫ ^ 2 - ∑ i, ep c i ^ 2 ≤ ∑ i, (‖d i‖ ^ 2) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have a := radial hY (c := c) i
    rw [← hd] at a
    have b := mul_nonneg (hε i) (sq_nonneg ‖d i‖)
    have e : 4 * ⟪c i, d i⟫ ^ 2 = (ep c i - ‖d i‖ ^ 2) ^ 2 := by rw [a]; ring
    rw [e]
    linarith
  have s4 := mul_le_mul_of_nonneg_left s3 hμ
  rw [s1] at sum
  rw [RegR.sq]
  linarith

end T21.Ref.Cell
