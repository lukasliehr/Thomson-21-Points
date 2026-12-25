import T21.ClassLamS
import T21.ClassLamR
import T21.FaceNode
import T21.FaceLoop

/-! # One cell of the table: the integer test `celK` gives `Fac` -/
namespace T21.Ref.Lam
open T21.Ref.Cell T21.Face.K T21.Face

theorem dsq (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) * (((a - b) + (b - a) : ℕ) : ℝ) = ((a : ℝ) - b) ^ 2 := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]; ring
theorem dsq' (a b : ℕ) : (((a - b) * (a - b) + (b - a) * (b - a) : ℕ) : ℝ) = ((a : ℝ) - b) ^ 2 := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.zero_add, Nat.cast_mul, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.add_zero, Nat.cast_mul, Nat.cast_sub h]; ring
theorem dsub (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
theorem sq_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (pow_le_pow_iff_left₀ ha hb two_ne_zero).mp h

/-- the sine that belongs to the cosine `l / 2^26` -/
noncomputable def be (l : ℕ) : ℝ := √(1 - ((l : ℝ) / 2 ^ 26) ^ 2)

structure Ang (l : ℕ) : Prop where
  o : ((l : ℝ) / 2 ^ 26) ^ 2 + be l ^ 2 = 1
  s : (2 * ((l : ℝ) / 2 ^ 26) * be l) ^ 2 = 4 * ((l : ℝ) * l / 2 ^ 52) * (1 - (l : ℝ) * l / 2 ^ 52)

theorem ang_of {l : ℕ} (h : l * l ≤ 4503599627370496) : Ang l := by
  have h' : (l : ℝ) * l ≤ 4503599627370496 := by exact_mod_cast h
  have a : ((l : ℝ) / 2 ^ 26) ^ 2 = (l : ℝ) * l / 2 ^ 52 := by ring
  have b : be l ^ 2 = 1 - (l : ℝ) * l / 2 ^ 52 := by
    unfold be; rw [Real.sq_sqrt, a]; rw [a, sub_nonneg, div_le_one (by norm_num)]; linarith
  exact ⟨by rw [a, b]; ring, by rw [mul_pow, mul_pow, a, b]; ring⟩

theorem angK_ok {l x x2 y : ℕ} (h : angK (l * l) x x2 y = true) :
    Ang l ∧ (x : ℝ) ≤ 2 ^ 26 * (2 * ((l : ℝ) / 2 ^ 26) ^ 2) ∧ 2 ^ 26 * (2 * ((l : ℝ) / 2 ^ 26) ^ 2) ≤ (x : ℝ) + 1 ∧
      (x2 : ℝ) ≤ 2 ^ 26 * (2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1) ^ 2 ∧ (y : ℝ) ≤ 2 ^ 26 * (2 * ((l : ℝ) / 2 ^ 26) * be l) ∧
      2 ^ 26 * (2 * ((l : ℝ) / 2 ^ 26) * be l) ≤ (y : ℝ) + 1 := by
  simp only [angK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.pow_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have A := ang_of h0
  have s := A.s
  have n : 0 ≤ 2 * ((l : ℝ) / 2 ^ 26) * be l := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have a : ((l : ℝ) / 2 ^ 26) ^ 2 = (l : ℝ) * l / 2 ^ 52 := by ring
  have r1 : (x : ℝ) * 67108864 ≤ 2 * (l * l) := by exact_mod_cast h1
  have r2 : 2 * ((l : ℝ) * l) ≤ (x + 1) * 67108864 := by exact_mod_cast h2
  have r3 : (x2 : ℝ) * 2 ^ 78 ≤ (2 * ((l : ℝ) * l) - 4503599627370496) ^ 2 := by
    have : ((x2 * 2 ^ 78 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h3
    rw [Nat.cast_mul (α := ℝ) (2 * (l * l) - 4503599627370496 + (4503599627370496 - 2 * (l * l))), dsq] at this
    push_cast at this
    linarith
  have r4 : (y : ℝ) * y * 4503599627370496 ≤ 4 * (l * l) * (4503599627370496 - l * l) := by
    have : ((y * y * 4503599627370496 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h4
    rw [Nat.cast_mul (α := ℝ) (4 * (l * l)), Nat.cast_sub h0] at this
    push_cast at this
    exact this
  have r5 : 4 * ((l : ℝ) * l) * (4503599627370496 - l * l) ≤ (y + 1) * (y + 1) * 4503599627370496 := by
    have : ((4 * (l * l) * (4503599627370496 - l * l) : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h5
    rw [Nat.cast_mul (α := ℝ) (4 * (l * l)), Nat.cast_sub h0] at this
    push_cast at this
    exact this
  refine ⟨A, by rw [a]; linarith, by rw [a]; linarith, by rw [a]; linarith, ?_, ?_⟩
  · refine sq_le' (Nat.cast_nonneg _) (by positivity) ?_
    rw [mul_pow, s]; linarith
  · refine sq_le' (by positivity) (by positivity) ?_
    rw [mul_pow, s]; linarith

theorem xy2_cast {l : ℕ} (h : l * l ≤ 4503599627370496) :
    ((xy2 (l * l) : ℕ) : ℝ) = 2 ^ 156 * (2 ^ 26 * ((2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1) * (2 * ((l : ℝ) / 2 ^ 26) * be l))) ^ 2 := by
  have a : ((l : ℝ) / 2 ^ 26) ^ 2 = (l : ℝ) * l / 2 ^ 52 := by ring
  rw [mul_pow, mul_pow, (ang_of h).s, a]
  simp only [xy2, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  rw [Nat.cast_mul (α := ℝ) ((2 * (l * l) - 4503599627370496 + (4503599627370496 - 2 * (l * l))) * _), Nat.cast_mul (α := ℝ) (2 * (l * l) - 4503599627370496 + (4503599627370496 - 2 * (l * l))),
    dsq, Nat.cast_mul (α := ℝ) (4 * (l * l)), Nat.cast_sub h]
  push_cast
  ring

theorem xyU_ok {l v : ℕ} (h0 : l * l ≤ 4503599627370496) (h : xyU (l * l) v = true) :
    2 ^ 26 * ((2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1) * (2 * ((l : ℝ) / 2 ^ 26) * be l) + 1) ≤ (v : ℝ) := by
  have c := xy2_cast h0
  have n : 0 ≤ 2 * ((l : ℝ) / 2 ^ 26) * be l := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have a : 2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1 = (2 * ((l : ℝ) * l) - 4503599627370496) / 2 ^ 52 := by ring
  simp only [xyU, Bool.cond_eq_ite, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq] at h
  split_ifs at h with q
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    have q' : (4503599627370496 : ℝ) ≤ 2 * (l * l) := by exact_mod_cast q
    have X : 0 ≤ 2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1 := by rw [a]; exact div_nonneg (by linarith) (by norm_num)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [Nat.add_sub_cancel_left] at h2
    have h2 : ((xy2 (l * l) : ℕ) : ℝ) ≤ m * m * 2 ^ 156 := by exact_mod_cast h2
    rw [c] at h2
    have := sq_le' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 26) (mul_nonneg X n)) (Nat.cast_nonneg m) (by linarith)
    push_cast; linarith
  · rw [Nat.ble_eq] at h
    have q' : 2 * ((l : ℝ) * l) ≤ 4503599627370496 := by exact_mod_cast (not_le.mp q).le
    have X : 0 ≤ -(2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1) := by rw [a, ← neg_div]; exact div_nonneg (by linarith) (by norm_num)
    have w : (67108864 : ℝ) ≤ v + ((67108864 - v : ℕ) : ℝ) := by exact_mod_cast (by omega : 67108864 ≤ v + (67108864 - v))
    generalize 67108864 - v = m at h w
    have h2 : (m : ℝ) * m * 2 ^ 156 ≤ ((xy2 (l * l) : ℕ) : ℝ) := by exact_mod_cast h
    rw [c] at h2
    have := sq_le' (Nat.cast_nonneg m) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 26) (mul_nonneg X n)) (by linarith)
    linarith

theorem xyL_ok {l v : ℕ} (h0 : l * l ≤ 4503599627370496) (h : xyL (l * l) v = true) :
    (v : ℝ) ≤ 2 ^ 26 * ((2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1) * (2 * ((l : ℝ) / 2 ^ 26) * be l) + 1) := by
  have c := xy2_cast h0
  have n : 0 ≤ 2 * ((l : ℝ) / 2 ^ 26) * be l := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have a : 2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1 = (2 * ((l : ℝ) * l) - 4503599627370496) / 2 ^ 52 := by ring
  simp only [xyL, Bool.cond_eq_ite, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq] at h
  split_ifs at h with q
  · rw [Nat.ble_eq] at h
    have q' : (4503599627370496 : ℝ) ≤ 2 * (l * l) := by exact_mod_cast q
    have X : 0 ≤ 2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1 := by rw [a]; exact div_nonneg (by linarith) (by norm_num)
    have w : (v : ℝ) ≤ 67108864 + ((v - 67108864 : ℕ) : ℝ) := by exact_mod_cast (by omega : v ≤ 67108864 + (v - 67108864))
    generalize v - 67108864 = m at h w
    have h2 : (m : ℝ) * m * 2 ^ 156 ≤ ((xy2 (l * l) : ℕ) : ℝ) := by exact_mod_cast h
    rw [c] at h2
    have := sq_le' (Nat.cast_nonneg m) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 26) (mul_nonneg X n)) (by linarith)
    linarith
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    have q' : 2 * ((l : ℝ) * l) ≤ 4503599627370496 := by exact_mod_cast (not_le.mp q).le
    have X : 0 ≤ -(2 * ((l : ℝ) / 2 ^ 26) ^ 2 - 1) := by rw [a, ← neg_div]; exact div_nonneg (by linarith) (by norm_num)
    have w : (v : ℝ) + ((67108864 - v : ℕ) : ℝ) = 67108864 := by exact_mod_cast (by omega : v + (67108864 - v) = 67108864)
    generalize 67108864 - v = m at h2 w
    have h2 : ((xy2 (l * l) : ℕ) : ℝ) ≤ m * m * 2 ^ 156 := by exact_mod_cast h2
    rw [c] at h2
    have := sq_le' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 26) (mul_nonneg X n)) (Nat.cast_nonneg m) (by linarith)
    linarith

/-! ### `lam` and `kap` -/
theorem lam_real {r R U a b d1 d2 e : ℝ} (hr : 0 < r) (hR : 0 < R) (he : e = 262144 - U) (hd : d1 - d2 = 2 * U - 262144)
    (h : 3 * (e * e) * (R * R * R) * (r * r) + 8 * U * d1 * 4294967296 * (R * R * R) + b * 8192 * (R * R * R) * (r * r) ≤
      4 * (U * e) * (3 * (R * R) * 65536 + 281474976710656) * (r * r) + 8 * U * d2 * 4294967296 * (R * R * R) + a * 8192 * (R * R * R) * (r * r)) :
    LamR.lm (U / 2 ^ 18) (R / 2 ^ 16) (r / 2 ^ 16) ≤ (a - b) / 2 ^ 26 := by
  have p : 0 < 2 ^ 39 * (R * R * R) * (r * r) := by positivity
  have k : LamR.lm (U / 2 ^ 18) (R / 2 ^ 16) (r / 2 ^ 16) * (2 ^ 39 * (R * R * R) * (r * r)) =
      3 * (e * e) * (R * R * R) * (r * r) + 8 * U * (d1 - d2) * 4294967296 * (R * R * R) - 4 * (U * e) * (3 * (R * R) * 65536 + 281474976710656) * (r * r) := by
    rw [hd, he]; unfold LamR.lm; field_simp; ring
  refine le_of_mul_le_mul_right ?_ p
  rw [k]
  linarith

theorem lamK_ok {rl rh U a b k n : ℕ} (h1 : 0 < rl) (h2 : 0 < rh) (hU : U ≤ 262144) (h : lamK rl rh U a b k n = true) :
    LamR.lm ((U : ℝ) / 2 ^ 18) ((rh : ℝ) / 2 ^ 16) (if 1 ≤ 2 * ((U : ℝ) / 2 ^ 18) then (rl : ℝ) / 2 ^ 16 else (rh : ℝ) / 2 ^ 16) ≤ ((a : ℝ) - b) / 2 ^ 26 ∧
      2 ^ 26 * ((1 + 2 / ((rl : ℝ) / 2 ^ 16)) * ((U : ℝ) / 2 ^ 18) - 1) ≤ (k : ℝ) - n := by
  simp only [lamK, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Bool.cond_eq_ite] at h
  obtain ⟨h3, h4⟩ := h
  have p1 : (0 : ℝ) < rl := by exact_mod_cast h1
  have p2 : (0 : ℝ) < rh := by exact_mod_cast h2
  have hd : ((2 * U - 262144 : ℕ) : ℝ) - ((262144 - 2 * U : ℕ) : ℝ) = 2 * U - 262144 := by have := dsub (2 * U) 262144; push_cast at this; exact this
  have he : ((262144 - U : ℕ) : ℝ) = 262144 - U := by rw [Nat.cast_sub hU]; norm_num
  constructor
  · generalize 2 * U - 262144 = d1 at h3 hd
    generalize 262144 - 2 * U = d2 at h3 hd
    generalize 262144 - U = e at h3 he
    have c : (1 : ℝ) ≤ 2 * ((U : ℝ) / 2 ^ 18) ↔ 262144 ≤ 2 * U := by
      constructor
      · intro t; have : (262144 : ℝ) ≤ 2 * U := by linarith
        exact_mod_cast this
      · intro t; have : (262144 : ℝ) ≤ 2 * U := by exact_mod_cast t
        linarith
    simp only [c]
    split_ifs at h3 ⊢ with q
    · exact lam_real p1 p2 he hd (by exact_mod_cast h3)
    · exact lam_real p2 p2 he hd (by exact_mod_cast h3)
  · have h4 : ((rl : ℝ) + 131072) * U * 256 + n * rl ≤ (k + 67108864) * rl := by exact_mod_cast h4
    have e : 2 ^ 26 * ((1 + 2 / ((rl : ℝ) / 2 ^ 16)) * ((U : ℝ) / 2 ^ 18) - 1) = ((rl + 131072) * U * 256 - 67108864 * rl) / rl := by field_simp; ring
    rw [e, div_le_iff₀ p1]
    linarith

/-! ### The cell -/
theorem cell_lam {j k v8 v9 v10 v11 v13 RL RH : ℕ} (hRL : RL = 65536 + (k - 512) * j - (512 - k) * (j + 1)) (hRH : RH = 65536 + (k - 511) * (j + 1) - (511 - k) * j) (hj : j < 64) (hk : k < 1024)
    (L1 : lamK RL RH ((k - 512) * (k - 512) + (512 - k) * (512 - k)) v8 v9 v10 v11 = true)
    (L2 : lamK RL RH ((k - 511) * (k - 511) + (511 - k) * (511 - k)) v8 v9 v10 v11 = true)
    (H : RH * 1024 ≤ v13)
    {w z : ℝ} (z1 : (j : ℝ) / 128 ≤ z) (z2 : z ≤ ((j : ℝ) + 1) / 128) (w1 : ((k : ℝ) - 512) / 512 ≤ w) (w2 : w ≤ ((k : ℝ) - 511) / 512) :
    ∃ u1 u2 rl rh : ℝ, 0 < rl ∧ rl ≤ 1 + w * z ∧ 1 + w * z ≤ rh ∧ 0 ≤ u1 ∧ u1 ≤ w ^ 2 ∧ w ^ 2 ≤ u2 ∧ u2 ≤ 1 ∧
      LamR.lm u1 rh (if 1 ≤ 2 * u1 then rl else rh) ≤ ((v8 : ℝ) - v9) / 2 ^ 26 ∧ LamR.lm u2 rh (if 1 ≤ 2 * u2 then rl else rh) ≤ ((v8 : ℝ) - v9) / 2 ^ 26 ∧
      2 ^ 26 * ((1 + 2 / rl) * u2 - 1) ≤ (v10 : ℝ) - v11 ∧ rh * 2 ^ 26 ≤ v13 := by
  have hj' : (j : ℝ) ≤ 63 := by exact_mod_cast Nat.lt_succ_iff.mp hj
  have hk' : (k : ℝ) ≤ 1023 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have W1 : (((k - 512) * (k - 512) + (512 - k) * (512 - k) : ℕ) : ℝ) / 2 ^ 18 = (((k : ℝ) - 512) / 512) ^ 2 := by rw [dsq']; push_cast; ring
  have W2 : (((k - 511) * (k - 511) + (511 - k) * (511 - k) : ℕ) : ℝ) / 2 ^ 18 = (((k : ℝ) - 511) / 512) ^ 2 := by rw [dsq']; push_cast; ring
  have U1 : (k - 512) * (k - 512) + (512 - k) * (512 - k) ≤ 262144 := by
    have : (((k - 512) * (k - 512) + (512 - k) * (512 - k) : ℕ) : ℝ) ≤ 262144 := by
      rw [dsq']; push_cast
      linarith [mul_nonneg k0 (by linarith : 0 ≤ 1024 - (k : ℝ))]
    exact_mod_cast this
  have U2 : (k - 511) * (k - 511) + (511 - k) * (511 - k) ≤ 262144 := by
    have : (((k - 511) * (k - 511) + (511 - k) * (511 - k) : ℕ) : ℝ) ≤ 262144 := by
      rw [dsq']; push_cast
      linarith [mul_nonneg (by linarith : 0 ≤ (k : ℝ) + 1) (by linarith : 0 ≤ 1023 - (k : ℝ))]
    exact_mod_cast this
  have z0 : 0 ≤ (j : ℝ) / 128 := by positivity
  rcases le_or_gt 512 k with c | c
  · have c' : (512 : ℝ) ≤ k := by exact_mod_cast c
    have s : 0 ≤ ((k : ℝ) - 512) / 512 := by linarith
    have r := LamR.rho_pos s w1 w2 z0 z1 z2
    have e1 : (RL : ℝ) / 2 ^ 16 = 1 + ((k : ℝ) - 512) / 512 * ((j : ℝ) / 128) := by
      rw [hRL, Nat.sub_eq_zero_of_le c, Nat.zero_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_sub c]; push_cast; ring
    have e2 : (RH : ℝ) / 2 ^ 16 = 1 + ((k : ℝ) - 511) / 512 * (((j : ℝ) + 1) / 128) := by
      rw [hRH, Nat.sub_eq_zero_of_le (by omega : 511 ≤ k), Nat.zero_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 511 ≤ k)]; push_cast; ring
    have p1 : 0 < RL := by rw [hRL, Nat.sub_eq_zero_of_le c, Nat.zero_mul]; omega
    have p2 : 0 < RH := by rw [hRH, Nat.sub_eq_zero_of_le (by omega : 511 ≤ k), Nat.zero_mul]; omega
    have M1 := lamK_ok p1 p2 U1 L1
    have M2 := lamK_ok p1 p2 U2 L2
    have H' : (RH : ℝ) * 1024 ≤ v13 := by exact_mod_cast H
    rw [W1, e1, e2] at M1
    rw [W2, e1, e2] at M2
    refine ⟨_, _, _, _, ?_, r.1, r.2, sq_nonneg _, pow_le_pow_left₀ s w1 2, pow_le_pow_left₀ (s.trans w1) w2 2, pow_le_one₀ (by linarith) (by linarith), M1.1, M2.1, M2.2, ?_⟩
    · have := mul_nonneg s z0; linarith
    · rw [← e2]; linarith
  · have c' : (k : ℝ) ≤ 511 := by exact_mod_cast Nat.lt_succ_iff.mp c
    have s : ((k : ℝ) - 511) / 512 ≤ 0 := by linarith
    have r := LamR.rho_neg s w1 w2 z0 z1 z2
    have b1 : (512 - k) * (j + 1) ≤ 512 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have b2 : (511 - k) * j ≤ 512 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have e1 : (RL : ℝ) / 2 ^ 16 = 1 + ((k : ℝ) - 512) / 512 * (((j : ℝ) + 1) / 128) := by
      rw [hRL, Nat.sub_eq_zero_of_le c.le, Nat.zero_mul, Nat.add_zero, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub c.le]; push_cast; ring
    have e2 : (RH : ℝ) / 2 ^ 16 = 1 + ((k : ℝ) - 511) / 512 * ((j : ℝ) / 128) := by
      rw [hRH, Nat.sub_eq_zero_of_le (by omega : k ≤ 511), Nat.zero_mul, Nat.add_zero, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega : k ≤ 511)]; push_cast; ring
    have p1 : 0 < RL := by rw [hRL, Nat.sub_eq_zero_of_le c.le, Nat.zero_mul]; omega
    have p2 : 0 < RH := by rw [hRH, Nat.sub_eq_zero_of_le (by omega : k ≤ 511), Nat.zero_mul]; omega
    have M1 := lamK_ok p1 p2 U1 L1
    have M2 := lamK_ok p1 p2 U2 L2
    have H' : (RH : ℝ) * 1024 ≤ v13 := by exact_mod_cast H
    have p1' : (0 : ℝ) < (RL : ℝ) / 2 ^ 16 := div_pos (Nat.cast_pos.mpr p1) (by norm_num)
    rw [e1] at p1'
    rw [W1, e1, e2] at M1
    rw [W2, e1, e2] at M2
    have t1 := pow_le_pow_left₀ (neg_nonneg.mpr s) (neg_le_neg w2) 2
    have t2 := pow_le_pow_left₀ (neg_nonneg.mpr (w2.trans s)) (neg_le_neg w1) 2
    have t3 := pow_le_one₀ (n := 2) (by linarith : 0 ≤ -(((k : ℝ) - 512) / 512)) (by linarith)
    rw [neg_sq] at t1 t2 t3
    rw [neg_sq] at t1 t2
    exact ⟨_, _, _, _, p1', r.1, r.2, sq_nonneg _, t1, t2, t3, M2.1, M1.1, M1.2, by rw [← e2]; linarith⟩

theorem force_ex {e : ℕ} {f : ℕ → Bool} (h : T21.Face.K.force e f = true) : ∃ x, x = e ∧ f x = true := ⟨e, rfl, h⟩

theorem mm (lo hi B : ℕ) : hi ≤ B + max (hi - B) (B - lo) ∧ B ≤ lo + max (hi - B) (B - lo) := by omega

theorem fac_of_celK {j k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : ℕ} (hj : j < 64) (hk : k < 1024) (h : celK j k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 = true)
    {w z : ℝ} (z1 : (j : ℝ) / 128 ≤ z) (z2 : z ≤ ((j : ℝ) + 1) / 128) (w1 : ((k : ℝ) - 512) / 512 ≤ w) (w2 : w ≤ ((k : ℝ) - 511) / 512) :
    Fac v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 w z := by
  unfold celK at h
  obtain ⟨lo, hlo, h⟩ := force_ex h
  obtain ⟨hi, hhi, h⟩ := force_ex h
  obtain ⟨l, hl, h⟩ := force_ex h
  obtain ⟨q, hq, h⟩ := force_ex h
  obtain ⟨l', hl', h⟩ := force_ex h
  obtain ⟨q', hq', h⟩ := force_ex h
  obtain ⟨rl, hrl, h⟩ := force_ex h
  obtain ⟨rh, hrh, h⟩ := force_ex h
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, mx_eq] at hlo hhi hl hq hl' hq' hrl hrh
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at h
  subst hq hq'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨A1, A2⟩, A3⟩, A4⟩, L1⟩, L2⟩, Q⟩, H⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hj' : (j : ℝ) ≤ 63 := by exact_mod_cast Nat.lt_succ_iff.mp hj
  have hk' : (k : ℝ) ≤ 1023 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have R := LamR.ray_range w1 w2 (by linarith) (by linarith) (div_nonneg j0 (by norm_num)) z1 z2 (by linarith)
  change _ ≤ ang w z ∧ ang w z ≤ _ at R
  have clo : (lo : ℝ) = 2 ^ 26 * (((k : ℝ) - 512) / 512 - ((j : ℝ) + 1) / 128 * (1 - (((k : ℝ) - 512) / 512) ^ 2) / 2) + 67108864 := by
    have : (j + 1) * (1024 - k) ≤ 64 * 1024 := Nat.mul_le_mul (by omega) (by omega)
    rw [hlo, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have chi : (hi : ℝ) = 2 ^ 26 * (((k : ℝ) - 511) / 512 - (j : ℝ) / 128 * (1 - (((k : ℝ) - 511) / 512) ^ 2) / 2) + 67108864 := by
    have : j * (1023 - k) ≤ 64 * 1024 := Nat.mul_le_mul (by omega) (by omega)
    rw [hhi, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have R1 : (lo : ℝ) ≤ 2 ^ 26 * ang w z + 67108864 := by rw [clo]; linarith [R.1]
  have R2 : 2 ^ 26 * ang w z + 67108864 ≤ (hi : ℝ) := by rw [chi]; linarith [R.2]
  have R3 : lo ≤ hi := by exact_mod_cast R1.trans R2
  have a1 : (l : ℝ) / 2 ^ 26 ≤ |ang w z| := by
    rw [hl]
    rw [div_le_iff₀ (by norm_num)]
    rcases le_total 67108864 lo with c | c
    · rw [Nat.sub_eq_zero_of_le (c.trans R3), Nat.add_zero, Nat.cast_sub c]
      have := le_abs_self (ang w z); push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le c, Nat.zero_add]
      rcases le_total hi 67108864 with d | d
      · rw [Nat.cast_sub d]; have := neg_abs_le (ang w z); push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le d]; have := abs_nonneg (ang w z); push_cast; linarith
  have a2 : |ang w z| ≤ (l' : ℝ) / 2 ^ 26 := by
    rw [hl']
    rw [le_div_iff₀ (by norm_num)]
    have m1 : (hi : ℝ) ≤ 67108864 + ((max (hi - 67108864) (67108864 - lo) : ℕ) : ℝ) := by exact_mod_cast (mm lo hi 67108864).1
    have m2 : (67108864 : ℝ) ≤ lo + ((max (hi - 67108864) (67108864 - lo) : ℕ) : ℝ) := by exact_mod_cast (mm lo hi 67108864).2
    rcases abs_cases (ang w z) with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> linarith
  have B1 := angK_ok A1
  have B3 := angK_ok A3
  have q1 : l * l ≤ 4503599627370496 := by simp only [angK, Bool.and_eq_true, Nat.ble_eq] at A1; exact A1.1.1.1.1.1
  have q3 : l' * l' ≤ 4503599627370496 := by simp only [angK, Bool.and_eq_true, Nat.ble_eq] at A3; exact A3.1.1.1.1.1
  have B2 := xyU_ok q1 A2
  have B4 := xyL_ok q3 A4
  push_cast at B2
  obtain ⟨u1, u2, rl, rh, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := cell_lam hrl hrh hj hk L1 L2 H z1 z2 w1 w2
  refine ⟨⟨(l : ℝ) / 2 ^ 26, be l, div_nonneg (Nat.cast_nonneg l) (by norm_num), Real.sqrt_nonneg _, B1.1.o, a1, B1.2.1, B1.2.2.1, B1.2.2.2.1, B1.2.2.2.2.1, B1.2.2.2.2.2, B2⟩,
    ⟨(l' : ℝ) / 2 ^ 26, be l', div_nonneg (Nat.cast_nonneg l') (by norm_num), Real.sqrt_nonneg _, B3.1.o, a2, B3.2.1, B3.2.2.1, B3.2.2.2.1, B3.2.2.2.2.1, B3.2.2.2.2.2, B4⟩, ?_, ?_, Q, ?_⟩
  · have := LamR.lam_cell k1 k2 k3 k4 k5 k6 k7 k8 k9
    linarith
  · have := LamR.kap_cell k1 k2 k6
    linarith
  · linarith
end T21.Ref.Lam
