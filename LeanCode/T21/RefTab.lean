import T21.RefTabK
import T21.RefCertP2

/-! The table of a certificate as a configuration of unit vectors: closeness to the integer coordinates, the intervals of the chords and
the second moments. -/

namespace T21.Ref.Cert
open Finset
open scoped RealInnerProductSpace

/-- The integer vector of the point `i`. -/
noncomputable def rawV (D : Dat) (i : ℕ) : V := !₂[((xP D i).x : ℝ), ((xP D i).y : ℝ), ((xP D i).z : ℝ)]

/-- The points of the table, divided by their lengths. -/
noncomputable def tabC (D : Dat) (i : Fin 21) : V := ‖rawV D i‖⁻¹ • rawV D i

theorem sq3_cast (x : V3 ℤ) : ((sq3 intAr x : ℤ) : ℝ) = (x.x : ℝ) ^ 2 + (x.y : ℝ) ^ 2 + (x.z : ℝ) ^ 2 := by
  have : sq3 intAr x = x.x ^ 2 + x.y ^ 2 + x.z ^ 2 := by rw [sq, sq, sq]; rfl
  rw [this]; push_cast; rfl

theorem rawV_norm (D : Dat) (i : ℕ) : ‖rawV D i‖ ^ 2 = ((sq3 intAr (xP D i) : ℤ) : ℝ) := by
  rw [norm_xyz, sq3_cast]; simp [rawV]

variable {D : Dat}

theorem rawV_near {i : ℕ} (h : unitOk D i = true) : |2 ^ 34 - ‖rawV D i‖| ≤ 1 := by
  unfold unitOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have n := rawV_norm D i
  generalize sq3 intAr (xP D i) = N at h n
  obtain ⟨h1, h2⟩ := h
  have h1 : (295147905144993087489 : ℤ) ≤ N := h1
  have h2 : N ≤ (295147905213712564225 : ℤ) := h2
  have h1 : ((295147905144993087489 : ℤ) : ℝ) ≤ N := by exact_mod_cast h1
  have h2 : (N : ℝ) ≤ ((295147905213712564225 : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h1 h2
  rw [← n] at h1 h2
  have p := norm_nonneg (rawV D i)
  rw [abs_le]
  constructor
  · have : ‖rawV D i‖ ≤ 2 ^ 34 + 1 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      norm_num at h2 ⊢; exact h2
    linarith
  · have : (2 ^ 34 - 1 : ℝ) ≤ ‖rawV D i‖ := by
      refine le_of_sq_le_sq ?_ p
      norm_num at h1 ⊢; exact h1
    linarith

theorem rawV_pos {i : ℕ} (h : unitOk D i = true) : 0 < ‖rawV D i‖ := by
  have := abs_le.mp (rawV_near h)
  linarith [this.2]

theorem tab_unit {i : Fin 21} (h : unitOk D i = true) : ‖tabC D i‖ = 1 := by
  rw [tabC, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (rawV_pos h).ne']

theorem tab_close {i : Fin 21} (h : unitOk D i = true) : Close (xP D i) (tabC D i) := by
  have p := rawV_pos h
  have key : ∀ k, |2 ^ 34 * tabC D i k - rawV D i k| ≤ 1 := by
    intro k
    have e : 2 ^ 34 * tabC D i k - rawV D i k = tabC D i k * (2 ^ 34 - ‖rawV D i‖) := by
      simp only [tabC, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [e, abs_mul]
    exact mul_le_one₀ (abs_unit (tab_unit h) k) (abs_nonneg _) (rawV_near h)
  exact ⟨key 0, key 1, key 2⟩

private theorem sq_near {x y u v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |2 ^ 34 * x - u| ≤ 1) (hv : |2 ^ 34 * y - v| ≤ 1) :
    |2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2| ≤ 2 ^ 38 := by
  have a : |2 ^ 34 * (x - y) - (u - v)| ≤ 2 := by
    rw [show 2 ^ 34 * (x - y) - (u - v) = (2 ^ 34 * x - u) - (2 ^ 34 * y - v) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have b : |2 ^ 34 * (x - y) + (u - v)| ≤ 2 ^ 36 + 2 := by
    rw [show 2 ^ 34 * (x - y) + (u - v) = 2 ^ 35 * x + -(2 ^ 35 * y) + -(2 ^ 34 * (x - y) - (u - v)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 35)]
    linarith
  rw [show 2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2 = (2 ^ 34 * (x - y) - (u - v)) * (2 ^ 34 * (x - y) + (u - v)) by ring, abs_mul]
  calc _ ≤ 2 * (2 ^ 36 + 2 : ℝ) := mul_le_mul a b (abs_nonneg _) (by norm_num)
    _ ≤ 2 ^ 38 := by norm_num

/-- The interval of a chord. -/
theorem chord_in {i j : Fin 21} (hi : unitOk D i = true) (hj : unitOk D j = true) (c : chordOk D i j = true) :
    (sN D (cls D i j) : ℝ) < 2 ^ 20 * chord (tabC D) i j ∧ 2 ^ 20 * chord (tabC D) i j < sN D (cls D i j) + 2 := by
  unfold chordOk at c
  rw [frcN_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
  generalize sN D (cls D i j) = S at c ⊢
  obtain ⟨c1, c2⟩ := c
  have e : ((sqd D i j : ℤ) : ℝ) = ((xP D i).x - (xP D j).x : ℝ) ^ 2 + ((xP D i).y - (xP D j).y) ^ 2 + ((xP D i).z - (xP D j).z) ^ 2 := by
    rw [sqd, sq3_cast]
    have s : ∀ a b : ℤ, intAr.sub a b = a - b := fun _ _ => rfl
    simp only [sub3, s]
    push_cast; rfl
  have c1' : (S : ℝ) ^ 2 * 2 ^ 28 + 2 ^ 40 ≤ sqd D i j := by
    have : (((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) ≤ sqd D i j := c1
    have : ((((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) : ℝ) ≤ sqd D i j := by exact_mod_cast this
    push_cast at this; linarith
  have c2' : (sqd D i j : ℝ) + 2 ^ 40 ≤ (S + 2 : ℝ) ^ 2 * 2 ^ 28 := by
    have : (sqd D i j + 1099511627776 : ℤ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := c2
    have : ((sqd D i j + 1099511627776 : ℤ) : ℝ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨i0, i1, i2⟩ := tab_close hi
  obtain ⟨j0, j1, j2⟩ := tab_close hj
  have ai := abs_unit (tab_unit hi)
  have aj := abs_unit (tab_unit hj)
  have n := norm_xyz (tabC D i - tabC D j)
  simp only [PiLp.sub_apply] at n
  have s0 := abs_le.mp (sq_near (ai 0) (aj 0) i0 j0)
  have s1 := abs_le.mp (sq_near (ai 1) (aj 1) i1 j1)
  have s2 := abs_le.mp (sq_near (ai 2) (aj 2) i2 j2)
  have q : 2 ^ 68 * chord (tabC D) i j ^ 2 = 2 ^ 68 * ((tabC D i 0 - tabC D j 0) ^ 2 + (tabC D i 1 - tabC D j 1) ^ 2 +
    (tabC D i 2 - tabC D j 2) ^ 2) := by rw [← n]; rfl
  have nn : 0 ≤ chord (tabC D) i j := norm_nonneg _
  rw [e] at c1' c2'
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith

/-! ### The second moments -/

private theorem prod_near {x y u v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |2 ^ 34 * x - u| ≤ 1) (hv : |2 ^ 34 * y - v| ≤ 1) :
    |2 ^ 68 * (x * y) - u * v| ≤ 2 ^ 36 := by
  have hu' : |u| ≤ 2 ^ 34 + 1 := by
    have := abs_sub_abs_le_abs_sub u (2 ^ 34 * x)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34)] at this
    linarith
  rw [show 2 ^ 68 * (x * y) - u * v = (2 ^ 34 * x - u) * (2 ^ 34 * y) + u * (2 ^ 34 * y - v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34)]
  have a := mul_le_mul hu (mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 ^ 34)) (by positivity) zero_le_one
  have b := mul_le_mul hu' hv (abs_nonneg _) (by positivity)
  norm_num at a b ⊢
  linarith

theorem mom_cast (f g : V3 ℤ → ℤ) : ((mom D f g : ℤ) : ℝ) = ∑ i : Fin 21, (f (xP D i) : ℝ) * g (xP D i) := by
  rw [mom, intAr_eq, sumN_eq, ← Fin.sum_univ_eq_sum_range (fun i => Int.mul (f (xP D i)) (g (xP D i)))]
  push_cast
  exact sum_congr rfl fun i _ => Int.cast_mul _ _

theorem mom_near {X : Config} (hX : ∀ i, ‖X i‖ = 1) {f g : V3 ℤ → ℤ} {k l : Fin 3}
    (hf : ∀ i : Fin 21, |2 ^ 34 * X i k - f (xP D i)| ≤ 1) (hg : ∀ i : Fin 21, |2 ^ 34 * X i l - g (xP D i)| ≤ 1) :
    |2 ^ 68 * ∑ i, X i k * X i l - mom D f g| ≤ 21 * 2 ^ 36 := by
  rw [mom_cast, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => prod_near (abs_unit (hX i) k) (abs_unit (hX i) l) (hf i) (hg i)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem az_cast (z : ℤ) : ((az z : ℤ) : ℝ) = |(z : ℝ)| := by
  rw [show az z = |z| from Int.natCast_natAbs z, Int.cast_abs]

/-- The frame bound of the table. -/
theorem tab_frame {m : ℕ} (hu : ∀ i : Fin 21, unitOk D i = true) (h : momOk D m = true) : Frame (m / 1000) (tabC D) := by
  have hX : ∀ i, ‖tabC D i‖ = 1 := fun i => tab_unit (hu i)
  have cx := fun i => (tab_close (hu i)).1
  have cy := fun i => (tab_close (hu i)).2.1
  have cz := fun i => (tab_close (hu i)).2.2
  have xx := (abs_le.mp (mom_near hX (f := V3.x) (g := V3.x) (k := 0) (l := 0) cx cx)).1
  have yy := (abs_le.mp (mom_near hX (f := V3.y) (g := V3.y) (k := 1) (l := 1) cy cy)).1
  have zz := (abs_le.mp (mom_near hX (f := V3.z) (g := V3.z) (k := 2) (l := 2) cz cz)).1
  have xy := mom_near hX (f := V3.x) (g := V3.y) (k := 0) (l := 1) cx cy
  have xz := mom_near hX (f := V3.x) (g := V3.z) (k := 0) (l := 2) cx cz
  have yz := mom_near hX (f := V3.y) (g := V3.z) (k := 1) (l := 2) cy cz
  unfold momOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have cast : ∀ a b c : ℤ, Int.add (Int.ofNat (Nat.add (Nat.mul m 295147905179352825856) 72057594037927936))
      (Int.mul 1000 (Int.add (az a) (az b))) ≤ Int.mul 1000 c → (m : ℝ) * 2 ^ 68 + 2 ^ 56 + 1000 * (|(a : ℝ)| + |(b : ℝ)|) ≤ 1000 * c := by
    intro a b c h
    have h : ((m * 295147905179352825856 + 72057594037927936 : ℕ) : ℤ) + 1000 * (az a + az b) ≤ 1000 * c := h
    have h : ((((m * 295147905179352825856 + 72057594037927936 : ℕ) : ℤ) + 1000 * (az a + az b) : ℤ) : ℝ) ≤ ((1000 * c : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h
    rw [az_cast, az_cast] at h
    norm_num at h ⊢
    exact h
  have h1 := cast _ _ _ h1
  have h2 := cast _ _ _ h2
  have h3 := cast _ _ _ h3
  have ab : ∀ {x y : ℝ}, |2 ^ 68 * x - y| ≤ 21 * 2 ^ 36 → 2 ^ 68 * |x| ≤ |y| + 21 * 2 ^ 36 := by
    intro x y h
    have := abs_sub_abs_le_abs_sub (2 ^ 68 * x) y
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 68)] at this
    linarith
  have xy := ab xy
  have xz := ab xz
  have yz := ab yz
  intro v
  have e : ∑ i, ⟪tabC D i, v⟫ ^ 2 = (∑ i, tabC D i 0 * tabC D i 0) * v 0 ^ 2 + (∑ i, tabC D i 1 * tabC D i 1) * v 1 ^ 2 +
      (∑ i, tabC D i 2 * tabC D i 2) * v 2 ^ 2 + 2 * ((∑ i, tabC D i 0 * tabC D i 1) * (v 0 * v 1) +
      (∑ i, tabC D i 0 * tabC D i 2) * (v 0 * v 2) + (∑ i, tabC D i 1 * tabC D i 2) * (v 1 * v 2)) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [inner_xyz]; ring
  rw [e, norm_xyz]
  generalize (∑ i, tabC D i 0 * tabC D i 0) = X0 at *
  generalize (∑ i, tabC D i 1 * tabC D i 1) = X1 at *
  generalize (∑ i, tabC D i 2 * tabC D i 2) = X2 at *
  generalize (∑ i, tabC D i 0 * tabC D i 1) = Y0 at *
  generalize (∑ i, tabC D i 0 * tabC D i 2) = Y1 at *
  generalize (∑ i, tabC D i 1 * tabC D i 2) = Y2 at *
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 2 = c at *
  have t : ∀ Y s t : ℝ, -(|Y| * (s ^ 2 + t ^ 2)) ≤ 2 * (Y * (s * t)) := by
    intro Y s t
    have a1 : |2 * (Y * (s * t))| ≤ |Y| * (s ^ 2 + t ^ 2) := by
      rw [show 2 * (Y * (s * t)) = Y * (2 * (s * t)) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg (s - t)]
    exact (abs_le.mp a1).1
  have t1 := t Y0 a b
  have t2 := t Y1 a c
  have t3 := t Y2 b c
  have d1 : (m : ℝ) / 1000 + |Y0| + |Y1| ≤ X0 := by norm_num at *; linarith
  have d2 : (m : ℝ) / 1000 + |Y0| + |Y2| ≤ X1 := by norm_num at *; linarith
  have d3 : (m : ℝ) / 1000 + |Y1| + |Y2| ≤ X2 := by norm_num at *; linarith
  have m1 := mul_le_mul_of_nonneg_right d1 (sq_nonneg a)
  have m2 := mul_le_mul_of_nonneg_right d2 (sq_nonneg b)
  have m3 := mul_le_mul_of_nonneg_right d3 (sq_nonneg c)
  linarith

end T21.Ref.Cert
