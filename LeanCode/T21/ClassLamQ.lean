import T21.ClassLamS

/-! # The coefficients of the square in the class test -/
namespace T21.Ref.Lam

theorem dn (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
theorem cd_up {b : ℕ} (hb : 0 < b) (a : ℕ) : (a : ℝ) / b ≤ (cd a b : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ cd a b * b := by
    show a ≤ (a + (b - 1)) / b * b
    have h1 := Nat.div_add_mod (a + (b - 1)) b
    have h2 := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm] at h1; omega
  exact_mod_cast h
theorem cd_le {b M : ℕ} (hb : 0 < b) {a : ℕ} (h : a ≤ M * b) : cd a b ≤ M := by
  show (a + (b - 1)) / b ≤ M
  rw [Nat.div_le_iff_le_mul_add_pred hb, Nat.mul_comm]; omega

/-- a term of the positive part -/
theorem tp {l x : ℕ} {k r : ℝ} (hk : 0 ≤ k) (h : (l : ℝ) ≤ k / 2 ^ 26) (hx : (x : ℝ) ≤ 2 ^ 26 * r) : (l : ℝ) * x ≤ k * r := by
  calc (l : ℝ) * x ≤ k / 2 ^ 26 * (2 ^ 26 * r) := mul_le_mul h hx (Nat.cast_nonneg _) (by positivity)
    _ = k * r := by ring
/-- a term of the negative part -/
theorem tn {q x : ℕ} {k r : ℝ} (hk : 0 ≤ k) (h : k / 2 ^ 26 ≤ (q : ℝ)) (hx : 2 ^ 26 * r ≤ (x : ℝ) + 1) : k * r ≤ (q : ℝ) * (x + 1) := by
  calc k * r = k / 2 ^ 26 * (2 ^ 26 * r) := by ring
    _ ≤ k / 2 ^ 26 * (x + 1) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ (q : ℝ) * (x + 1) := mul_le_mul_of_nonneg_right h (by positivity)

/-- `cos 2φ = e / D`, `sin 2φ = T / D` -/
structure Rot (D e T : ℕ) : Prop where
  D0 : 0 < D
  id : D * D = e * e + T * T
  le : T ≤ e

theorem Rot.eD {D e T : ℕ} (R : Rot D e T) : e ≤ D := by
  have := R.id; by_contra h; push Not at h; nlinarith [Nat.mul_lt_mul_of_lt_of_lt h h]
theorem Rot.cs {D e T : ℕ} (R : Rot D e T) : ((e : ℝ) / D) ^ 2 + ((T : ℝ) / D) ^ 2 = 1 := by
  have h : (D : ℝ) ≠ 0 := by exact_mod_cast R.D0.ne'
  have i : (D : ℝ) * D = e * e + T * T := by exact_mod_cast R.id
  field_simp; linarith

set_option maxHeartbeats 1000000 in
/-- Lower side: `a h^2 - b ≥ 0`. -/
theorem low_sq {D e T a1 b2 x0 x1 x2 x3 : ℕ} (R : Rot D e T) {A B α β h : ℝ} (hA : (a1 : ℝ) ≤ 2 ^ 24 * A) (hB : 2 ^ 24 * B ≤ (b2 : ℝ)) (hαβ : α ^ 2 + β ^ 2 = 1)
    (y0 : (x0 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2)) (y0' : 2 ^ 26 * (2 * α ^ 2) ≤ (x0 : ℝ) + 1) (y1 : (x1 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2 - 1) ^ 2) (y2 : (x2 : ℝ) ≤ 2 ^ 26 * (2 * α * β))
    (y2' : 2 ^ 26 * (2 * α * β) ≤ (x2 : ℝ) + 1) (y3 : 2 ^ 26 * ((2 * α ^ 2 - 1) * (2 * α * β) + 1) ≤ (x3 : ℝ) + 1)
    (hh : 1 + (e : ℝ) / D * (2 * α ^ 2 - 1) - (T : ℝ) / D * (2 * α * β) ≤ 2 * h ^ 2)
    (hn : cd (a1 * T) D * x2 + (cd (a1 * T) D + cd (a1 * e * 67108864) D + (2 * b2 - a1) * 67108864) ≤ a1 * e / D * x0 + (a1 - 2 * b2) * 67108864) :
    ((4 * (a1 * a1) * (e * e - T * T) / (67108864 * (D * D)) * x1 + (8 * ((a1 - 2 * b2) * a1) * e / (67108864 * D) * x0 + (8 * ((2 * b2 - a1) * a1) * T / (67108864 * D) * x2 +
      (4 * ((a1 - 2 * b2) * (a1 - 2 * b2) + (2 * b2 - a1) * (2 * b2 - a1)) + 4 * (a1 * a1) * (T * T) / (D * D) + 8 * (a1 * a1) * (e * T) / (D * D) + 8 * ((2 * b2 - a1) * a1) * e / D))) : ℕ) : ℝ) -
    ((cd (8 * ((a1 - 2 * b2) * a1) * T) (67108864 * D) * x2 + (cd (8 * (a1 * a1) * (e * T)) (67108864 * (D * D)) * x3 + (cd (8 * ((2 * b2 - a1) * a1) * e) (67108864 * D) * x0 +
      (cd (8 * ((a1 - 2 * b2) * a1) * e) D + cd (8 * ((a1 - 2 * b2) * a1) * T) (67108864 * D) + cd (8 * (a1 * a1) * (e * T)) (67108864 * (D * D)) +
        cd (8 * ((2 * b2 - a1) * a1) * e) (67108864 * D)))) : ℕ) : ℝ) ≤ 2 ^ 52 * (A * h ^ 2 - B) ^ 2 := by
  have D0 := R.D0
  have Dr : (0 : ℝ) < D := by exact_mod_cast D0
  have hcs := R.cs
  have hte : T * T ≤ e * e := Nat.mul_le_mul R.le R.le
  have cc : ((a1 : ℝ) - 2 * b2) = ((a1 - 2 * b2 : ℕ) : ℝ) - ((2 * b2 - a1 : ℕ) : ℝ) := by
    rcases le_total (2 * b2) a1 with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  have cz : ((a1 - 2 * b2 : ℕ) : ℝ) * ((2 * b2 - a1 : ℕ) : ℝ) = 0 := by
    rcases le_total (2 * b2) a1 with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · rw [Nat.sub_eq_zero_of_le h]; simp
  generalize a1 - 2 * b2 = up at *
  generalize 2 * b2 - a1 = un at *
  have q1 := cd_up D0 (a1 * T)
  have q2 := cd_up D0 (a1 * e * 67108864)
  have q3 := dn (a1 * e) D
  have c1 := dn (4 * (a1 * a1) * (e * e - T * T)) (67108864 * (D * D))
  have c2 := dn (8 * (up * a1) * e) (67108864 * D)
  have c3 := dn (8 * (un * a1) * T) (67108864 * D)
  have c4 := dn (4 * (a1 * a1) * (T * T)) (D * D)
  have c5 := dn (8 * (a1 * a1) * (e * T)) (D * D)
  have c6 := dn (8 * (un * a1) * e) D
  have d1 := cd_up (show 0 < 67108864 * D by positivity) (8 * (up * a1) * T)
  have d2 := cd_up (show 0 < 67108864 * (D * D) by positivity) (8 * (a1 * a1) * (e * T))
  have d3 := cd_up (show 0 < 67108864 * D by positivity) (8 * (un * a1) * e)
  have d4 := cd_up D0 (8 * (up * a1) * e)
  have hn : (cd (a1 * T) D : ℝ) * x2 + ((cd (a1 * T) D : ℝ) + (cd (a1 * e * 67108864) D : ℝ) + (un : ℝ) * 67108864) ≤ ((a1 * e / D : ℕ) : ℝ) * x0 + (up : ℝ) * 67108864 := by
    exact_mod_cast hn
  push_cast [Nat.cast_sub hte] at q1 q2 q3 c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 ⊢
  have e0 : (e : ℝ) = (e : ℝ) / D * D := by field_simp
  have T0 : (T : ℝ) = (T : ℝ) / D * D := by field_simp
  have C0 : 0 ≤ (e : ℝ) / D := by positivity
  have S0 : 0 ≤ (T : ℝ) / D := by positivity
  have SC' : (T : ℝ) / D ≤ (e : ℝ) / D := div_le_div_of_nonneg_right (by exact_mod_cast R.le) Dr.le
  obtain ⟨C, hC⟩ : ∃ C, C = (e : ℝ) / D := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (T : ℝ) / D := ⟨_, rfl⟩
  rw [← hC] at e0 C0 SC' hcs hh
  rw [← hS] at T0 S0 SC' hcs hh
  rw [e0] at q2 q3 c1 c2 c5 c6 d2 d3 d4
  rw [T0] at q1 c1 c3 c4 c5 d1 d2
  have SC : S ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ S0 SC' 2
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * α ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * α * β := ⟨_, rfl⟩
  have XY : X ^ 2 + Y ^ 2 = 1 := by
    have : β ^ 2 = 1 - α ^ 2 := by linarith
    rw [hX, hY]; linear_combination (4 * α ^ 2) * this
  have h2 : 2 * α ^ 2 = X + 1 := by rw [hX]; ring
  rw [← hX, ← hY] at hh y3
  rw [← hX] at y1
  rw [← hY] at y2 y2'
  rw [h2] at y0 y0'
  have a0 : (0 : ℝ) ≤ a1 := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ up := Nat.cast_nonneg _
  have v0 : (0 : ℝ) ≤ un := Nat.cast_nonneg _
  have W0 : 0 ≤ (up : ℝ) - un + a1 * (C * X - S * Y) := by
    have r1 : (a1 : ℝ) * S * (2 ^ 26 * Y) ≤ (cd (a1 * T) D : ℝ) * (x2 + 1) :=
      le_trans (mul_le_mul_of_nonneg_left y2' (by positivity)) (mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by field_simp)) q1) (by positivity))
    have r2 : ((a1 * e / D : ℕ) : ℝ) * x0 ≤ (a1 : ℝ) * C * (2 ^ 26 * (X + 1)) :=
      mul_le_mul (q3.trans (le_of_eq (by field_simp))) y0 (Nat.cast_nonneg _) (by positivity)
    have r3 : (a1 : ℝ) * C * 67108864 ≤ (cd (a1 * e * 67108864) D : ℝ) := le_trans (le_of_eq (by field_simp)) q2
    nlinarith
  have W1 : (up : ℝ) - un + a1 * (C * X - S * Y) ≤ 2 ^ 25 * (A * h ^ 2 - B) := by
    have : (a1 : ℝ) * (1 + C * X - S * Y) ≤ 2 ^ 24 * A * (2 * h ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_left hh a0) (mul_le_mul_of_nonneg_right hA (by positivity))
    nlinarith
  have W2 : 4 * ((up : ℝ) - un + a1 * (C * X - S * Y)) ^ 2 ≤ 2 ^ 52 * (A * h ^ 2 - B) ^ 2 := by
    have := pow_le_pow_left₀ W0 W1 2
    linarith
  refine le_trans ?_ W2
  have p1 := tp (k := 4 * (a1 : ℝ) ^ 2 * (C ^ 2 - S ^ 2)) (mul_nonneg (by positivity) (by linarith)) (c1.trans (le_of_eq (by field_simp; norm_num))) y1
  have p2 := tp (k := 8 * (up * a1 : ℝ) * C) (by positivity) (c2.trans (le_of_eq (by field_simp; norm_num))) y0
  have p3 := tp (k := 8 * (un * a1 : ℝ) * S) (by positivity) (c3.trans (le_of_eq (by field_simp; norm_num))) y2
  have m1 := tn (k := 8 * (up * a1 : ℝ) * S) (by positivity) ((le_of_eq (by field_simp; norm_num)).trans d1) y2'
  have m2 := tn (k := 8 * (a1 : ℝ) ^ 2 * (C * S)) (by positivity) ((le_of_eq (by field_simp; norm_num)).trans d2) y3
  have m3 := tn (k := 8 * (un * a1 : ℝ) * C) (by positivity) ((le_of_eq (by field_simp; norm_num)).trans d3) y0'
  have e4 := c4.trans (le_of_eq (show _ = 4 * (a1 : ℝ) ^ 2 * S ^ 2 by field_simp))
  have e5 := c5.trans (le_of_eq (show _ = 8 * (a1 : ℝ) ^ 2 * (C * S) by field_simp))
  have e6 := c6.trans (le_of_eq (show _ = 8 * (un * a1 : ℝ) * C by field_simp))
  have e7 := (le_of_eq (show 8 * (up * a1 : ℝ) * C = _ by field_simp)).trans d4
  have key : 4 * ((up : ℝ) - un + a1 * (C * X - S * Y)) ^ 2 = 4 * (a1 : ℝ) ^ 2 * (C ^ 2 - S ^ 2) * X ^ 2 + 8 * (up * a1 : ℝ) * C * (X + 1) + 8 * (un * a1 : ℝ) * S * Y +
      (4 * ((up : ℝ) * up + un * un) + 4 * (a1 : ℝ) ^ 2 * S ^ 2 + 8 * (a1 : ℝ) ^ 2 * (C * S) + 8 * (un * a1 : ℝ) * C) -
      (8 * (up * a1 : ℝ) * S * Y + 8 * (a1 : ℝ) ^ 2 * (C * S) * (X * Y + 1) + 8 * (un * a1 : ℝ) * C * (X + 1) + 8 * (up * a1 : ℝ) * C) := by
    linear_combination (-8 : ℝ) * cz + 4 * (a1 : ℝ) ^ 2 * S ^ 2 * XY
  rw [key]
  linarith

set_option maxHeartbeats 1000000 in
/-- Upper side: `a h^2 - b ≤ 0`. -/
theorem up_sq {D e T a2 b1 x4 x5 x6 x7 : ℕ} (R : Rot D e T) {A B α β h : ℝ} (hA : 2 ^ 24 * A ≤ (a2 : ℝ)) (hB : (b1 : ℝ) ≤ 2 ^ 24 * B) (hαβ : α ^ 2 + β ^ 2 = 1)
    (y0 : (x4 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2)) (y0' : 2 ^ 26 * (2 * α ^ 2) ≤ (x4 : ℝ) + 1) (y1 : (x5 : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2 - 1) ^ 2) (y2 : (x6 : ℝ) ≤ 2 ^ 26 * (2 * α * β))
    (y2' : 2 ^ 26 * (2 * α * β) ≤ (x6 : ℝ) + 1) (y3 : (x7 : ℝ) ≤ 2 ^ 26 * ((2 * α ^ 2 - 1) * (2 * α * β) + 1))
    (hh : 2 * h ^ 2 ≤ 1 + (e : ℝ) / D * (2 * α ^ 2 - 1) + (T : ℝ) / D * (2 * α * β))
    (hn : cd (a2 * e) D * x4 + (cd (a2 * T) D * x6 + (cd (a2 * e) D + cd (a2 * T) D + (a2 - 2 * b1) * 67108864)) ≤ a2 * e * 67108864 / D + (2 * b1 - a2) * 67108864) :
    ((4 * (a2 * a2) * (e * e - T * T) / (67108864 * (D * D)) * x5 + (8 * ((a2 - 2 * b1) * a2) * e / (67108864 * D) * x4 + (8 * ((a2 - 2 * b1) * a2) * T / (67108864 * D) * x6 +
      (8 * (a2 * a2) * (e * T) / (67108864 * (D * D)) * x7 +
      (4 * ((a2 - 2 * b1) * (a2 - 2 * b1) + (2 * b1 - a2) * (2 * b1 - a2)) + 4 * (a2 * a2) * (T * T) / (D * D) + 8 * ((2 * b1 - a2) * a2) * e / D)))) : ℕ) : ℝ) -
    ((cd (8 * ((2 * b1 - a2) * a2) * e) (67108864 * D) * x4 + (cd (8 * ((2 * b1 - a2) * a2) * T) (67108864 * D) * x6 +
      (cd (8 * ((a2 - 2 * b1) * a2) * e) D + cd (8 * (a2 * a2) * (e * T)) (D * D) + cd (8 * ((2 * b1 - a2) * a2) * e) (67108864 * D) +
        cd (8 * ((2 * b1 - a2) * a2) * T) (67108864 * D))) : ℕ) : ℝ) ≤ 2 ^ 52 * (A * h ^ 2 - B) ^ 2 := by
  have D0 := R.D0
  have Dr : (0 : ℝ) < D := by exact_mod_cast D0
  have hcs := R.cs
  have hte : T * T ≤ e * e := Nat.mul_le_mul R.le R.le
  have cc : ((a2 : ℝ) - 2 * b1) = ((a2 - 2 * b1 : ℕ) : ℝ) - ((2 * b1 - a2 : ℕ) : ℝ) := by
    rcases le_total (2 * b1) a2 with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  have cz : ((a2 - 2 * b1 : ℕ) : ℝ) * ((2 * b1 - a2 : ℕ) : ℝ) = 0 := by
    rcases le_total (2 * b1) a2 with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · rw [Nat.sub_eq_zero_of_le h]; simp
  generalize a2 - 2 * b1 = vp at *
  generalize 2 * b1 - a2 = vn at *
  have q1 := cd_up D0 (a2 * T)
  have q2 := cd_up D0 (a2 * e)
  have q3 := dn (a2 * e * 67108864) D
  have c1 := dn (4 * (a2 * a2) * (e * e - T * T)) (67108864 * (D * D))
  have c2 := dn (8 * (vp * a2) * e) (67108864 * D)
  have c3 := dn (8 * (vp * a2) * T) (67108864 * D)
  have c4 := dn (4 * (a2 * a2) * (T * T)) (D * D)
  have c5 := dn (8 * (a2 * a2) * (e * T)) (67108864 * (D * D))
  have c6 := dn (8 * (vn * a2) * e) D
  have d1 := cd_up (show 0 < 67108864 * D by positivity) (8 * (vn * a2) * T)
  have d2 := cd_up (show 0 < D * D by positivity) (8 * (a2 * a2) * (e * T))
  have d3 := cd_up (show 0 < 67108864 * D by positivity) (8 * (vn * a2) * e)
  have d4 := cd_up D0 (8 * (vp * a2) * e)
  have hn : (cd (a2 * e) D : ℝ) * x4 + ((cd (a2 * T) D : ℝ) * x6 + ((cd (a2 * e) D : ℝ) + (cd (a2 * T) D : ℝ) + (vp : ℝ) * 67108864)) ≤
      ((a2 * e * 67108864 / D : ℕ) : ℝ) + (vn : ℝ) * 67108864 := by exact_mod_cast hn
  push_cast [Nat.cast_sub hte] at q1 q2 q3 c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 ⊢
  have e0 : (e : ℝ) = (e : ℝ) / D * D := by field_simp
  have T0 : (T : ℝ) = (T : ℝ) / D * D := by field_simp
  have C0 : 0 ≤ (e : ℝ) / D := by positivity
  have S0 : 0 ≤ (T : ℝ) / D := by positivity
  have SC' : (T : ℝ) / D ≤ (e : ℝ) / D := div_le_div_of_nonneg_right (by exact_mod_cast R.le) Dr.le
  obtain ⟨C, hC⟩ : ∃ C, C = (e : ℝ) / D := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (T : ℝ) / D := ⟨_, rfl⟩
  rw [← hC] at e0 C0 SC' hcs hh
  rw [← hS] at T0 S0 SC' hcs hh
  rw [e0] at q2 q3 c1 c2 c5 c6 d2 d3 d4
  rw [T0] at q1 c1 c3 c4 c5 d1 d2
  have SC : S ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ S0 SC' 2
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * α ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * α * β := ⟨_, rfl⟩
  have XY : X ^ 2 + Y ^ 2 = 1 := by
    have : β ^ 2 = 1 - α ^ 2 := by linarith
    rw [hX, hY]; linear_combination (4 * α ^ 2) * this
  have h2 : 2 * α ^ 2 = X + 1 := by rw [hX]; ring
  rw [← hX, ← hY] at hh y3
  rw [← hX] at y1
  rw [← hY] at y2 y2'
  rw [h2] at y0 y0'
  have a0 : (0 : ℝ) ≤ a2 := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ vp := Nat.cast_nonneg _
  have v0 : (0 : ℝ) ≤ vn := Nat.cast_nonneg _
  have W0 : 0 ≤ (vn : ℝ) - vp - a2 * (C * X + S * Y) := by
    have r1 : (a2 : ℝ) * S * (2 ^ 26 * Y) ≤ (cd (a2 * T) D : ℝ) * (x6 + 1) :=
      le_trans (mul_le_mul_of_nonneg_left y2' (by positivity)) (mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by field_simp)) q1) (by positivity))
    have r2 : (a2 : ℝ) * C * (2 ^ 26 * (X + 1)) ≤ (cd (a2 * e) D : ℝ) * (x4 + 1) :=
      le_trans (mul_le_mul_of_nonneg_left y0' (by positivity)) (mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by field_simp)) q2) (by positivity))
    have r3 : ((a2 * e * 67108864 / D : ℕ) : ℝ) ≤ (a2 : ℝ) * C * 67108864 := q3.trans (le_of_eq (by field_simp))
    nlinarith
  have W1 : (vn : ℝ) - vp - a2 * (C * X + S * Y) ≤ 2 ^ 25 * (B - A * h ^ 2) := by
    have : 2 ^ 24 * A * (2 * h ^ 2) ≤ (a2 : ℝ) * (1 + C * X + S * Y) :=
      le_trans (mul_le_mul_of_nonneg_right hA (by positivity)) (mul_le_mul_of_nonneg_left hh a0)
    nlinarith
  have W2 : 4 * ((vn : ℝ) - vp - a2 * (C * X + S * Y)) ^ 2 ≤ 2 ^ 52 * (A * h ^ 2 - B) ^ 2 := by
    have := pow_le_pow_left₀ W0 W1 2
    linarith
  refine le_trans ?_ W2
  have p1 := tp (k := 4 * (a2 : ℝ) ^ 2 * (C ^ 2 - S ^ 2)) (mul_nonneg (by positivity) (by linarith)) (c1.trans (le_of_eq (by field_simp; norm_num))) y1
  have p2 := tp (k := 8 * (vp * a2 : ℝ) * C) (by positivity) (c2.trans (le_of_eq (by field_simp; norm_num))) y0
  have p3 := tp (k := 8 * (vp * a2 : ℝ) * S) (by positivity) (c3.trans (le_of_eq (by field_simp; norm_num))) y2
  have p4 := tp (k := 8 * (a2 : ℝ) ^ 2 * (C * S)) (by positivity) (c5.trans (le_of_eq (by field_simp; norm_num))) y3
  have m1 := tn (k := 8 * (vn * a2 : ℝ) * S) (by positivity) ((le_of_eq (by field_simp; norm_num)).trans d1) y2'
  have m3 := tn (k := 8 * (vn * a2 : ℝ) * C) (by positivity) ((le_of_eq (by field_simp; norm_num)).trans d3) y0'
  have e4 := c4.trans (le_of_eq (show _ = 4 * (a2 : ℝ) ^ 2 * S ^ 2 by field_simp))
  have e5 := (le_of_eq (show 8 * (a2 : ℝ) ^ 2 * (C * S) = _ by field_simp)).trans d2
  have e6 := c6.trans (le_of_eq (show _ = 8 * (vn * a2 : ℝ) * C by field_simp))
  have e7 := (le_of_eq (show 8 * (vp * a2 : ℝ) * C = _ by field_simp)).trans d4
  have key : 4 * ((vn : ℝ) - vp - a2 * (C * X + S * Y)) ^ 2 = 4 * (a2 : ℝ) ^ 2 * (C ^ 2 - S ^ 2) * X ^ 2 + 8 * (vp * a2 : ℝ) * C * (X + 1) + 8 * (vp * a2 : ℝ) * S * Y +
      8 * (a2 : ℝ) ^ 2 * (C * S) * (X * Y + 1) + (4 * ((vp : ℝ) * vp + vn * vn) + 4 * (a2 : ℝ) ^ 2 * S ^ 2 + 8 * (vn * a2 : ℝ) * C) -
      (8 * (vn * a2 : ℝ) * C * (X + 1) + 8 * (vn * a2 : ℝ) * S * Y + 8 * (vp * a2 : ℝ) * C + 8 * (a2 : ℝ) ^ 2 * (C * S)) := by
    linear_combination (-8 : ℝ) * cz + 4 * (a2 : ℝ) ^ 2 * S ^ 2 * XY
  rw [key]
  linarith
end T21.Ref.Lam
