import T21.CellLoss

/-! **The scalar inequality of a pair on one cell** `z ∈ [z1, z2]`, `w ∈ [w1, w2]`: bounds of the three functions of `ClassLam` by numbers of the cell. -/

namespace T21.Ref.Cell.LamR

/-! ### The variable `ω` -/

theorem om_le {δ K k L τ F ω : ℝ} (h0 : 0 ≤ ω) (h2 : ω ≤ 2) (ht : 0 < τ) (hd : δ ≤ L - F) (hk : k ≤ K)
    (h : (2 * K ≤ τ ∧ 8 * (L - F) + 2 * K ≤ τ) ∨ (0 ≤ K ∧ K ^ 2 ≤ 8 * τ * (F - L))) : 2 * δ * ω ^ 2 + ω * k ≤ τ := by
  have w2 : 0 ≤ ω ^ 2 := sq_nonneg ω
  have a : 2 * δ * ω ^ 2 + ω * k ≤ 2 * (L - F) * ω ^ 2 + ω * K := by
    have := mul_le_mul_of_nonneg_right hd w2
    have := mul_le_mul_of_nonneg_left hk h0
    linarith
  refine a.trans ?_
  set d := L - F with hd'
  rcases h with ⟨h1, h2'⟩ | ⟨hK, h1⟩
  · rcases le_total d 0 with n | n
    · have b : 2 * d * ω ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) w2
      rcases le_total K 0 with m | m
      · have := mul_nonpos_of_nonneg_of_nonpos h0 m; linarith
      · have := mul_le_mul_of_nonneg_right h2 m; linarith
    · have b : ω ^ 2 ≤ 2 * ω := by nlinarith
      have c := mul_le_mul_of_nonneg_left b n
      have e : 2 * d * ω ^ 2 + ω * K ≤ ω * (4 * d + K) := by linarith
      rcases le_total (4 * d + K) 0 with m | m
      · have := mul_nonpos_of_nonneg_of_nonpos h0 m; linarith
      · have := mul_le_mul_of_nonneg_right h2 m; linarith
  · have h1 : K ^ 2 ≤ 8 * τ * -d := by rw [hd']; linarith
    have e : 8 * τ * (τ - (2 * d * ω ^ 2 + ω * K)) = 2 * (2 * τ - ω * K) ^ 2 + 2 * ω ^ 2 * (8 * τ * -d - K ^ 2) := by ring
    have f : 0 ≤ 8 * τ * (τ - (2 * d * ω ^ 2 + ω * K)) := by
      rw [e]
      have := mul_nonneg w2 (sub_nonneg.mpr h1)
      have := sq_nonneg (2 * τ - ω * K)
      linarith
    have := nonneg_of_mul_nonneg_right f (by linarith : 0 < 8 * τ)
    linarith

/-! ### The ranges -/

theorem ray_range {w w1 w2 z z1 z2 : ℝ} (h1 : w1 ≤ w) (h2 : w ≤ w2) (l1 : -1 ≤ w1) (l2 : w2 ≤ 1) (g0 : 0 ≤ z1) (g1 : z1 ≤ z) (g2 : z ≤ z2) (g3 : z2 ≤ 1) :
    w1 - z2 * (1 - w1 ^ 2) / 2 ≤ w - z * (1 - w ^ 2) / 2 ∧ w - z * (1 - w ^ 2) / 2 ≤ w2 - z1 * (1 - w2 ^ 2) / 2 := by
  have w0 : 0 ≤ 1 - w ^ 2 := by nlinarith
  constructor
  · have a := mul_nonneg (sub_nonneg.mpr g2) w0
    have b : 0 ≤ 2 + z2 * (w + w1) := by nlinarith
    have c := mul_nonneg (sub_nonneg.mpr h1) b
    linarith
  · have a := mul_nonneg (sub_nonneg.mpr g1) w0
    have b : 0 ≤ 2 + z1 * (w + w2) := by nlinarith
    have c := mul_nonneg (sub_nonneg.mpr h2) b
    linarith

theorem rho_pos {w w1 w2 z z1 z2 : ℝ} (h0 : 0 ≤ w1) (h1 : w1 ≤ w) (h2 : w ≤ w2) (g0 : 0 ≤ z1) (g1 : z1 ≤ z) (g2 : z ≤ z2) :
    1 + w1 * z1 ≤ 1 + w * z ∧ 1 + w * z ≤ 1 + w2 * z2 := by
  constructor
  · have := mul_le_mul h1 g1 g0 (h0.trans h1); linarith
  · have := mul_le_mul h2 g2 (g0.trans g1) (h0.trans (h1.trans h2)); linarith

theorem rho_neg {w w1 w2 z z1 z2 : ℝ} (h0 : w2 ≤ 0) (h1 : w1 ≤ w) (h2 : w ≤ w2) (g0 : 0 ≤ z1) (g1 : z1 ≤ z) (g2 : z ≤ z2) :
    1 + w1 * z2 ≤ 1 + w * z ∧ 1 + w * z ≤ 1 + w2 * z1 := by
  constructor
  · have := mul_le_mul (neg_le_neg h1) g2 (g0.trans g1) (by linarith); linarith
  · have := mul_le_mul (neg_le_neg h2) g1 g0 (by linarith); linarith

/-! ### `lam` and `kap` -/

/-- `lam` with separate values of the ratio. -/
noncomputable def lm (u R r : ℝ) : ℝ := 3 / 8 * (1 - u) ^ 2 - u * (1 - u) * (3 / (2 * R) + 1 / (2 * R ^ 3)) + u * (2 * u - 1) / r ^ 2

theorem lm_conv {u u1 u2 R r L : ℝ} (hR : 0 < R) (hr : 0 < r) (h1 : u1 ≤ u) (h2 : u ≤ u2) (a : lm u1 R r ≤ L) (b : lm u2 R r ≤ L) : lm u R r ≤ L := by
  unfold lm at *
  have q0 : 0 ≤ 3 / (2 * R) + 1 / (2 * R ^ 3) := by positivity
  have p0 : 0 ≤ 1 / r ^ 2 := by positivity
  set q := 3 / (2 * R) + 1 / (2 * R ^ 3)
  have e : ∀ x : ℝ, x * (2 * x - 1) / r ^ 2 = x * (2 * x - 1) * (1 / r ^ 2) := fun x => by ring
  rw [e] at a b ⊢
  set p := 1 / r ^ 2
  rcases (h1.trans h2).lt_or_eq with h | h
  · have k : (u2 - u1) * (3 / 8 * (1 - u) ^ 2 - u * (1 - u) * q + u * (2 * u - 1) * p) =
        (u2 - u) * (3 / 8 * (1 - u1) ^ 2 - u1 * (1 - u1) * q + u1 * (2 * u1 - 1) * p) + (u - u1) * (3 / 8 * (1 - u2) ^ 2 - u2 * (1 - u2) * q + u2 * (2 * u2 - 1) * p) -
          (u2 - u1) * ((u - u1) * (u2 - u)) * (3 / 8 + q + 2 * p) := by ring
    have c1 := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h2)
    have c2 := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)
    have c3 : 0 ≤ (u2 - u1) * ((u - u1) * (u2 - u)) * (3 / 8 + q + 2 * p) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))) (by linarith)
    have c4 : (u2 - u1) * (3 / 8 * (1 - u) ^ 2 - u * (1 - u) * q + u * (2 * u - 1) * p) ≤ (u2 - u1) * L := by rw [k]; linarith
    exact le_of_mul_le_mul_left c4 (sub_pos.mpr h)
  · have : u = u1 := le_antisymm (by linarith) h1
    rw [this]; exact a

theorem lam_le {w ρ rl rh : ℝ} (hw : w ^ 2 ≤ 1) (h0 : 0 < rl) (h1 : rl ≤ ρ) (h2 : ρ ≤ rh) : lam w ρ ≤ max (lm (w ^ 2) rh rl) (lm (w ^ 2) rh rh) := by
  have ρ0 := h0.trans_le h1
  have a : 3 / (2 * rh) + 1 / (2 * rh ^ 3) ≤ 3 / (2 * ρ) + 1 / (2 * ρ ^ 3) := by gcongr
  have b := mul_le_mul_of_nonneg_left a (mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw))
  unfold lam lm
  rcases le_total 0 (2 * w ^ 2 - 1) with s | s
  · have c : w ^ 2 * (2 * w ^ 2 - 1) / ρ ^ 2 ≤ w ^ 2 * (2 * w ^ 2 - 1) / rl ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg w) s) (by positivity) (by gcongr)
    exact le_max_of_le_left (by linarith)
  · have c : w ^ 2 * (2 * w ^ 2 - 1) / ρ ^ 2 ≤ w ^ 2 * (2 * w ^ 2 - 1) / rh ^ 2 := by
      have n := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) s
      have := div_le_div_of_nonneg_left (neg_nonneg.mpr n) (by positivity : 0 < ρ ^ 2) (by gcongr : ρ ^ 2 ≤ rh ^ 2)
      rw [neg_div, neg_div] at this
      linarith
    exact le_max_of_le_right (by linarith)

/-- **The bound of `lam` on a cell**: at an end `u` the value with `rl` if `2 u ≥ 1`, with `rh` otherwise. -/
theorem lam_cell {w ρ rl rh u1 u2 L : ℝ} (h0 : 0 < rl) (h1 : rl ≤ ρ) (h2 : ρ ≤ rh) (g0 : 0 ≤ u1) (g1 : u1 ≤ w ^ 2) (g2 : w ^ 2 ≤ u2) (g3 : u2 ≤ 1)
    (a : lm u1 rh (if 1 ≤ 2 * u1 then rl else rh) ≤ L) (b : lm u2 rh (if 1 ≤ 2 * u2 then rl else rh) ≤ L) : lam w ρ ≤ L := by
  have rh0 := h0.trans_le (h1.trans h2)
  have sq : 1 / rh ^ 2 ≤ 1 / rl ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le (h1.trans h2) 2)
  have key : ∀ u : ℝ, 0 ≤ u → lm u rh (if 1 ≤ 2 * u then rl else rh) ≤ L → lm u rh rl ≤ L ∧ lm u rh rh ≤ L := by
    intro u u0 h
    have e : ∀ r : ℝ, u * (2 * u - 1) / r ^ 2 = u * (2 * u - 1) * (1 / r ^ 2) := fun r => by ring
    split_ifs at h with q
    · refine ⟨h, le_trans ?_ h⟩
      have := mul_le_mul_of_nonneg_left sq (mul_nonneg u0 (by linarith : 0 ≤ 2 * u - 1))
      unfold lm; rw [e, e]; linarith
    · refine ⟨le_trans ?_ h, h⟩
      have := mul_le_mul_of_nonneg_left sq (mul_nonneg u0 (by linarith : 0 ≤ 1 - 2 * u))
      unfold lm; rw [e, e]; linarith
  have a := key u1 g0 a
  have b := key u2 (g0.trans (g1.trans g2)) b
  exact (lam_le (g2.trans g3) h0 h1 h2).trans (max_le (lm_conv rh0 h0 g1 g2 a.1 b.1) (lm_conv rh0 rh0 g1 g2 a.2 b.2))

theorem kap_cell {w ρ rl u2 : ℝ} (h0 : 0 < rl) (h1 : rl ≤ ρ) (g2 : w ^ 2 ≤ u2) : kap w ρ ≤ (1 + 2 / rl) * u2 - 1 := by
  unfold kap
  have : 2 / ρ ≤ 2 / rl := div_le_div_of_nonneg_left (by norm_num) h0 h1
  have := mul_le_mul (by linarith : 1 + 2 / ρ ≤ 1 + 2 / rl) g2 (sq_nonneg w) (by positivity)
  linarith

/-- A bound `p - n` over a power of the chord. -/
theorem over_pow {x p n s s1 s2 : ℝ} (k : ℕ) (hx : x ≤ p - n) (hp : 0 ≤ p) (hn : 0 ≤ n) (h0 : 0 < s1) (h1 : s1 ≤ s) (h2 : s ≤ s2) :
    x / s ^ k ≤ p / s1 ^ k - n / s2 ^ k := by
  have s0 := h0.trans_le h1
  have a : x / s ^ k ≤ (p - n) / s ^ k := div_le_div_of_nonneg_right hx (by positivity)
  have b : p / s ^ k ≤ p / s1 ^ k := div_le_div_of_nonneg_left hp (by positivity) (by gcongr)
  have c : n / s2 ^ k ≤ n / s ^ k := div_le_div_of_nonneg_left hn (by positivity) (by gcongr)
  rw [sub_div] at a
  linarith

/-! ### The angle -/

theorem gram_sqrt {h c p : ℝ} (hc : c ^ 2 ≤ 1) (g : (h - c * p) ^ 2 ≤ (1 - c ^ 2) * (1 - p ^ 2)) : |h - c * p| ≤ √(1 - c ^ 2) * √(1 - p ^ 2) := by
  rw [← Real.sqrt_mul (by linarith)]
  exact Real.abs_le_sqrt g

/-- **The least cosine**: `l ≤ |p|`, `c1 ≤ c`, angle of `l` plus angle of `c1` at most a right angle. -/
theorem ang_lo {h c p c1 l : ℝ} (g : (h - c * p) ^ 2 ≤ (1 - c ^ 2) * (1 - p ^ 2)) (hc : c ≤ 1) (hp : |p| ≤ 1) (c0 : 0 ≤ c1) (h1 : c1 ≤ c)
    (l0 : 0 ≤ l) (h2 : l ≤ |p|) (q : 1 ≤ l ^ 2 + c1 ^ 2) :
    1 + (2 * l ^ 2 - 1) * (2 * c1 ^ 2 - 1) - (2 * l * √(1 - l ^ 2)) * (2 * c1 * √(1 - c1 ^ 2)) ≤ 2 * h ^ 2 := by
  have cc : 0 ≤ c := c0.trans h1
  have c2 : c ^ 2 ≤ 1 := pow_le_one₀ cc hc
  have p2 : p ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hp
  have lp : l ^ 2 ≤ p ^ 2 := by rw [← sq_abs p]; exact pow_le_pow_left₀ l0 h2 2
  have cp : c1 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ c0 h1 2
  have a := gram_sqrt c2 g
  have s1 : √(1 - c ^ 2) ≤ √(1 - c1 ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have s2 : √(1 - p ^ 2) ≤ √(1 - l ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have m1 := mul_le_mul s1 s2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have m2 := mul_le_mul h1 h2 l0 cc
  have b : c1 * l - √(1 - c1 ^ 2) * √(1 - l ^ 2) ≤ |h| := by
    have t : |c * p| - |h| ≤ |h - c * p| := by rw [abs_sub_comm h]; exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_nonneg cc] at t
    linarith
  have x1 := Real.sq_sqrt (show 0 ≤ 1 - c1 ^ 2 by linarith)
  have x2 := Real.sq_sqrt (show 0 ≤ 1 - l ^ 2 by linarith)
  have n : 0 ≤ c1 * l - √(1 - c1 ^ 2) * √(1 - l ^ 2) := by
    refine sub_nonneg.mpr (abs_le_of_sq_le_sq' ?_ (mul_nonneg c0 l0)).2
    rw [mul_pow, x1, x2]
    linarith
  have k := pow_le_pow_left₀ n b 2
  rw [sq_abs] at k
  have e : (c1 * l - √(1 - c1 ^ 2) * √(1 - l ^ 2)) ^ 2 = c1 ^ 2 * l ^ 2 + √(1 - c1 ^ 2) ^ 2 * √(1 - l ^ 2) ^ 2 - 2 * (c1 * √(1 - c1 ^ 2)) * (l * √(1 - l ^ 2)) := by ring
  rw [e, x1, x2] at k
  linarith

/-- `x y + √(1 - x²) √(1 - y²)` grows in `x` up to `x = y`. -/
theorem cos_mono {x x' y : ℝ} (x0 : 0 ≤ x) (l1 : x ≤ x') (l2 : x' ≤ y) (l3 : y ≤ 1) :
    y * x + √(1 - y ^ 2) * √(1 - x ^ 2) ≤ y * x' + √(1 - y ^ 2) * √(1 - x' ^ 2) := by
  have x0' := x0.trans l1
  have y0 := x0'.trans l2
  have e3 : y ^ 2 ≤ 1 := pow_le_one₀ y0 l3
  have e2 : x' ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ x0' l2 2
  have e1 : x ^ 2 ≤ x' ^ 2 := pow_le_pow_left₀ x0 l1 2
  have q1 := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith)
  have q2 := Real.sq_sqrt (show 0 ≤ 1 - x' ^ 2 by linarith)
  have n1 := Real.sqrt_nonneg (1 - x ^ 2)
  have n2 := Real.sqrt_nonneg (1 - x' ^ 2)
  have n3 := Real.sqrt_nonneg (1 - y ^ 2)
  have o1 : √(1 - y ^ 2) ≤ √(1 - x' ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have o2 : √(1 - x' ^ 2) ≤ √(1 - x ^ 2) := Real.sqrt_le_sqrt (by linarith)
  set r := √(1 - x ^ 2)
  set r' := √(1 - x' ^ 2)
  set v := √(1 - y ^ 2)
  have f : (r - r') * (r + r') = (x' - x) * (x' + x) := by linarith
  have g1 : v * (x' + x) ≤ y * (r + r') := by
    have a1 := mul_le_mul l2 (o1.trans o2) n3 y0
    have a2 := mul_le_mul (l1.trans l2) o1 n3 y0
    linarith
  rcases (add_nonneg n1 n2).lt_or_eq with p | p
  · have h1 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.mpr l1)
    have h2 : v * (r - r') * (r + r') ≤ y * (x' - x) * (r + r') := by
      have : v * (r - r') * (r + r') = v * ((r - r') * (r + r')) := by ring
      rw [this, f]; linarith
    have := le_of_mul_le_mul_right h2 p
    linarith
  · have r0 : r = 0 := by linarith
    have r0' : r' = 0 := by linarith
    rw [r0, r0']
    have := mul_le_mul_of_nonneg_left l1 y0
    linarith

/-- **The largest cosine**: `|p| ≤ m ≤ c1 ≤ c`. -/
theorem ang_up {h c p c1 m : ℝ} (g : (h - c * p) ^ 2 ≤ (1 - c ^ 2) * (1 - p ^ 2)) (hc : c ≤ 1) (h1 : c1 ≤ c) (h2 : |p| ≤ m) (h3 : m ≤ c1) :
    2 * h ^ 2 ≤ 1 + (2 * m ^ 2 - 1) * (2 * c1 ^ 2 - 1) + (2 * m * √(1 - m ^ 2)) * (2 * c1 * √(1 - c1 ^ 2)) := by
  have m0 : 0 ≤ m := (abs_nonneg _).trans h2
  have c0 : 0 ≤ c1 := m0.trans h3
  have cc : 0 ≤ c := c0.trans h1
  have c2 : c ^ 2 ≤ 1 := pow_le_one₀ cc hc
  have c12 : c1 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ c0 h1 2
  have m2 : m ^ 2 ≤ c1 ^ 2 := pow_le_pow_left₀ m0 h3 2
  have a := gram_sqrt c2 g
  have b : |h| ≤ c * |p| + √(1 - c ^ 2) * √(1 - p ^ 2) := by
    have t := abs_sub_abs_le_abs_sub h (c * p)
    rw [abs_mul, abs_of_nonneg cc] at t
    linarith
  have d1 := cos_mono (abs_nonneg p) h2 (h3.trans h1) hc
  rw [sq_abs] at d1
  have d2 := cos_mono (Real.sqrt_nonneg (1 - c ^ 2)) (Real.sqrt_le_sqrt (by linarith : 1 - c ^ 2 ≤ 1 - c1 ^ 2)) (Real.sqrt_le_sqrt (by linarith : 1 - c1 ^ 2 ≤ 1 - m ^ 2))
    (Real.sqrt_le_one.mpr (by linarith [sq_nonneg m]))
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), sub_sub_cancel, sub_sub_cancel, sub_sub_cancel,
    Real.sqrt_sq cc, Real.sqrt_sq c0, Real.sqrt_sq m0] at d2
  have x1 := Real.sq_sqrt (show 0 ≤ 1 - c1 ^ 2 by linarith)
  have x2 := Real.sq_sqrt (show 0 ≤ 1 - m ^ 2 by linarith)
  have b : |h| ≤ c1 * m + √(1 - c1 ^ 2) * √(1 - m ^ 2) := by linarith
  have k := pow_le_pow_left₀ (abs_nonneg _) b 2
  have e : (c1 * m + √(1 - c1 ^ 2) * √(1 - m ^ 2)) ^ 2 = c1 ^ 2 * m ^ 2 + √(1 - c1 ^ 2) ^ 2 * √(1 - m ^ 2) ^ 2 + 2 * (c1 * √(1 - c1 ^ 2)) * (m * √(1 - m ^ 2)) := by ring
  rw [sq_abs, e, x1, x2] at k
  linarith
end T21.Ref.Cell.LamR
