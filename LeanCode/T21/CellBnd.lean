import T21.CellStep

/-! **The entries of the matrix of a centre** are at most `2 ^ 82`. -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd
open scoped RealInnerProductSpace

variable {C : ℕ}

theorem zz_le {i : ℕ} (h : nodeOk C i) {a : ℕ} (ha : a < 3) : |(zz C i a : ℝ)| ≤ 2 ^ 20 := by
  have e : (0 : ℝ) ≤ ee C i := by exact_mod_cast h.2.1
  unfold ee at e
  push_cast at e
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  interval_cases a <;> nlinarith [sq_nonneg (zz C i 0 : ℝ), sq_nonneg (zz C i 1 : ℝ), sq_nonneg (zz C i 2 : ℝ)]

/-- The sizes of the coefficients of a pair. -/
theorem coef_le {i j : ℕ} (t : tst C i j) {s : ℝ} (h0 : 3 / 5 ≤ s) (hN : ((nn C i j : ℕ) : ℝ) = 2 ^ 40 * s ^ 2) :
    (uu C i j : ℝ) ≤ 5 / 3 * 2 ^ 50 ∧ (∀ a < 3, |(dz C i j a : ℝ)| ≤ 2 ^ 20 * s) ∧ (aa3 C i j : ℝ) * s ≤ 25 / 9 * 2 ^ 52 ∧ (aa3 C i j : ℝ) ≤ 125 / 27 * 2 ^ 52 ∧
      (bb3 C i j : ℝ) * s ≤ 25 / 9 * 2 ^ 26 ∧ (aa5 C i j : ℝ) * s ^ 2 ≤ 125 / 27 * 2 ^ 26 := by
  have s0 : 0 < s := by linarith
  have t1 : (1393796574908084934183468428242578257575936 : ℝ) ≤ (uu C i j * uu C i j : ℝ) * nn C i j := by exact_mod_cast t.1
  have t2 : (uu C i j * uu C i j : ℝ) * nn C i j ≤ 1393796574908163946345982392040522594123776 := by exact_mod_cast t.2
  obtain ⟨⟨r1, -⟩, ⟨r3, -⟩, ⟨rb, -⟩, r5⟩ := recip h0 hN t1 t2 (shr _ _) (shr _ _) (shr _ _) (a3 := aa3 C i j) (b3 := bb3 C i j) (a5 := aa5 C i j)
  have b1 : 1 / s ≤ 5 / 3 := by rw [div_le_iff₀ s0]; linarith
  have b0 : 0 < 1 / s := by positivity
  have e3 : 1 / s ^ 3 * s = (1 / s) ^ 2 := by field_simp
  have e5 : 1 / s ^ 5 * s ^ 2 = (1 / s) ^ 3 := by field_simp
  have e3' : 1 / s ^ 3 = (1 / s) ^ 3 := by field_simp
  have q2 : (1 / s) ^ 2 ≤ 25 / 9 := by calc _ ≤ (5 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ b0.le b1 2
                                       _ = _ := by norm_num
  have q3 : (1 / s) ^ 3 ≤ 125 / 27 := by calc _ ≤ (5 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ b0.le b1 3
                                         _ = _ := by norm_num
  refine ⟨?_, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · have : (uu C i j : ℝ) / 2 ^ 50 ≤ 5 / 3 := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  · have h : ((nn C i j : ℤ) : ℝ) = _ := congrArg (fun z : ℤ => (z : ℝ)) (nn_eq C i j)
    rw [Int.cast_natCast, hN] at h
    push_cast at h
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    unfold dz
    push_cast
    interval_cases a <;> nlinarith [sq_nonneg ((zz C i 0 : ℝ) - zz C j 0), sq_nonneg ((zz C i 1 : ℝ) - zz C j 1), sq_nonneg ((zz C i 2 : ℝ) - zz C j 2)]
  · have : (aa3 C i j : ℝ) / 2 ^ 52 * s ≤ 25 / 9 := (mul_le_mul_of_nonneg_right (sub_nonneg.mp r3) s0.le).trans (e3 ▸ q2)
    have e : (aa3 C i j : ℝ) * s = aa3 C i j / 2 ^ 52 * s * 2 ^ 52 := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right this (by positivity)
  · have : (aa3 C i j : ℝ) / 2 ^ 52 ≤ 125 / 27 := (sub_nonneg.mp r3).trans (e3' ▸ q3)
    rwa [div_le_iff₀ (by positivity)] at this
  · have : (bb3 C i j : ℝ) / 2 ^ 26 * s ≤ 25 / 9 := (mul_le_mul_of_nonneg_right (sub_nonneg.mp rb) s0.le).trans (e3 ▸ q2)
    have e : (bb3 C i j : ℝ) * s = bb3 C i j / 2 ^ 26 * s * 2 ^ 26 := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right this (by positivity)
  · have : (aa5 C i j : ℝ) / 2 ^ 26 * s ^ 2 ≤ 125 / 27 := (mul_le_mul_of_nonneg_right r5 (by positivity)).trans (e5 ▸ q3)
    have e : (aa5 C i j : ℝ) * s ^ 2 = aa5 C i j / 2 ^ 26 * s ^ 2 * 2 ^ 26 := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right this (by positivity)

attribute [local irreducible] uu aa3 bb3 aa5

theorem abs3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

section
variable {i j : ℕ} (ni : nodeOk C i) (nj : nodeOk C j) (t : tst C i j) {s : ℝ} (h0 : 3 / 5 ≤ s) (hN : ((nn C i j : ℕ) : ℝ) = 2 ^ 40 * s ^ 2)
include ni nj t h0 hN

/-- One block. -/
theorem blk_le {a b : ℕ} (ha : a < 3) (hb : b < 3) : |(tp C i j a b : ℝ)| ≤ 2 ^ 72 ∧ |(tq C i j a b : ℝ)| ≤ 2 ^ 72 ∧ |(tc C i j a b : ℝ)| ≤ 2 ^ 72 := by
  obtain ⟨u, d, a3, a3', b3, a5⟩ := coef_le t h0 hN
  have s0 : 0 < s := by linarith
  have A5 : (0 : ℝ) ≤ aa5 C i j := Nat.cast_nonneg _
  have B3 : (0 : ℝ) ≤ bb3 C i j := Nat.cast_nonneg _
  have A3 : (0 : ℝ) ≤ aa3 C i j := Nat.cast_nonneg _
  have U0 : (0 : ℝ) ≤ uu C i j := Nat.cast_nonneg _
  have x : |(6 * aa5 C i j : ℝ) * ((dz C i j a : ℝ) * dz C i j b)| ≤ 6 * (125 / 27) * 2 ^ 66 := by
    rw [abs_mul, abs_mul (dz C i j a : ℝ), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * aa5 C i j)]
    calc _ ≤ 6 * aa5 C i j * ((2 ^ 20 * s) * (2 ^ 20 * s)) := mul_le_mul_of_nonneg_left (mul_le_mul (d a ha) (d b hb) (abs_nonneg _) (by positivity)) (by positivity)
      _ = 6 * 2 ^ 40 * (aa5 C i j * s ^ 2) := by ring
      _ ≤ 6 * 2 ^ 40 * (125 / 27 * 2 ^ 26) := mul_le_mul_of_nonneg_left a5 (by positivity)
      _ = _ := by ring
  have y : ∀ k, nodeOk C k → ∀ p q, p < 3 → q < 3 → |bb3 C i j * ((zz C k p : ℝ) * dz C i j q)| ≤ 25 / 9 * 2 ^ 66 := by
    intro k hk p q hp hq
    rw [abs_mul, abs_mul, abs_of_nonneg B3]
    calc _ ≤ bb3 C i j * ((2 ^ 20) * (2 ^ 20 * s)) := mul_le_mul_of_nonneg_left (mul_le_mul (zz_le hk hp) (d q hq) (abs_nonneg _) (by positivity)) B3
      _ = 2 ^ 40 * (bb3 C i j * s) := by ring
      _ ≤ 2 ^ 40 * (25 / 9 * 2 ^ 26) := mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = _ := by ring
  have id : |(id3 a b : ℝ)| ≤ 1 := by unfold id3; split_ifs <;> simp
  have w1 : |(uu C i j : ℝ) * 2 ^ 16 * id3 a b| ≤ 5 / 3 * 2 ^ 66 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (5 / 3 * 2 ^ 50 * 2 ^ 16) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right ‹_› (by positivity)) id (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have w2 : |(aa3 C i j : ℝ) * 2 ^ 15 * id3 a b| ≤ 125 / 27 * 2 ^ 67 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (125 / 27 * 2 ^ 52 * 2 ^ 15) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right ‹_› (by positivity)) id (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have x := abs_le.mp x
  have y1 := abs_le.mp (y i ni a b ha hb); have y2 := abs_le.mp (y i ni b a hb ha)
  have z1 := abs_le.mp (y j nj a b ha hb); have z2 := abs_le.mp (y j nj b a hb ha)
  have w1 := abs_le.mp w1
  have w2 := abs_le.mp w2
  unfold tp tq tc
  push_cast
  norm_num at x y1 y2 z1 z2 w1 w2 ⊢
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith only [x, y1, y2, z1, z2, w1, w2]

theorem lin_le {a : ℕ} (ha : a < 3) : |(lp C i j a : ℝ)| ≤ 29 * 2 ^ 72 ∧ |(lq C i j a : ℝ)| ≤ 29 * 2 ^ 72 := by
  obtain ⟨u, d, a3, a3', b3, a5⟩ := coef_le t h0 hN
  have s0 : 0 < s := by linarith
  have U0 : (0 : ℝ) ≤ uu C i j := Nat.cast_nonneg _
  have A8 : (0 : ℝ) ≤ aa8 C i j := Nat.cast_nonneg _
  have le : (aa8 C i j : ℝ) ≤ 8 * aa3 C i j := by
    have : aa8 C i j ≤ 8 * aa3 C i j := Nat.sub_le _ _
    exact_mod_cast this
  have x : |(aa8 C i j : ℝ) * dz C i j a| ≤ 200 / 9 * 2 ^ 72 := by
    rw [abs_mul, abs_of_nonneg A8]
    calc _ ≤ 8 * aa3 C i j * (2 ^ 20 * s) := mul_le_mul le (d a ha) (abs_nonneg _) (by positivity)
      _ = 8 * 2 ^ 20 * (aa3 C i j * s) := by ring
      _ ≤ 8 * 2 ^ 20 * (25 / 9 * 2 ^ 52) := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = _ := by ring
  have y : ∀ k, nodeOk C k → |(uu C i j : ℝ) * 2 ^ 4 * zz C k a| ≤ 20 / 3 * 2 ^ 72 := by
    intro k hk
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 5 / 3 * 2 ^ 50 * 2 ^ 4 * 2 ^ 20 := mul_le_mul (mul_le_mul_of_nonneg_right u (by positivity)) (zz_le hk ha) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have x := abs_le.mp x
  have y1 := abs_le.mp (y i ni)
  have y2 := abs_le.mp (y j nj)
  unfold lp lq
  push_cast
  norm_num at x y1 y2 ⊢
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- The matrix of a pair is in the rows of the two points. -/
theorem mpr_le (r s' : ℕ) : |(mpr C i j r s' : ℝ)| ≤ 31 * 2 ^ 72 * ((if r / 3 = i then 1 else 0) + if r / 3 = j then 1 else 0) := by
  have m := Nat.mod_lt r (by norm_num : 0 < 3)
  have m' := Nat.mod_lt s' (by norm_num : 0 < 3)
  have b := blk_le ni nj t h0 hN m m'
  have l := lin_le ni nj t h0 hN m
  have bk : ∀ (i' j' : ℕ) (T : ℕ → ℕ → ℤ), |(T (r % 3) (s' % 3) : ℝ)| ≤ 2 ^ 72 → |(bk1 i' j' T r s' : ℝ)| ≤ 2 ^ 72 * if r / 3 = i' then 1 else 0 := by
    intro i' j' T h
    unfold bk1
    by_cases q : r / 3 = i'
    · rw [if_pos q, mul_one]; split_ifs
      · exact h
      · simp
    · rw [if_neg q, if_neg fun h => q h.1]; simp
  have br : ∀ (i' : ℕ) (T : ℕ → ℤ), |(T (r % 3) : ℝ)| ≤ 29 * 2 ^ 72 → |(bor i' T r s' : ℝ)| ≤ 29 * 2 ^ 72 * if r / 3 = i' then 1 else 0 := by
    intro i' T h
    unfold bor
    by_cases q : r / 3 = i'
    · rw [if_pos q, mul_one]; split_ifs
      · exact h
      · simp
    · rw [if_neg q, if_neg fun h => q h.1]; simp
  have a1 := bk j i _ b.2.2
  have a2 := bk j j _ b.2.1
  have a3 := br j _ l.2
  have a4 := bk i i _ b.1
  have a5 := br i _ l.1
  unfold mpr
  push_cast
  refine (abs_add_le _ _).trans ((add_le_add (abs3 _ _ _) (abs_add_le _ _)).trans ?_)
  have p : (0 : ℝ) ≤ if r / 3 = i then 1 else 0 := by split_ifs <;> norm_num
  generalize (if r / 3 = i then (1 : ℝ) else 0) = x at *
  generalize (if r / 3 = j then (1 : ℝ) else 0) = y at *
  linarith
end

theorem mct_le {m : ℕ} (hm : m ≤ 2 ^ 36) (hn : ∀ i < 21, nodeOk C i) (ht : ∀ i < 21, ∀ j < i, tst C i j)
    (hs : ∀ i < 21, ∀ j < i, ∃ s : ℝ, 3 / 5 ≤ s ∧ ((nn C i j : ℕ) : ℝ) = 2 ^ 40 * s ^ 2) (r s : ℕ) : |(mct C m r s : ℝ)| ≤ 636 * 2 ^ 72 := by
  unfold mct
  push_cast
  set g : ℕ → ℝ := fun i => if r / 3 = i then 1 else 0 with hg
  have g0 : ∀ i, 0 ≤ g i := fun i => by simp only [hg]; split_ifs <;> norm_num
  have tr : ∀ i ∈ range 21, |(bk1 i i (tr2 C m i) r s : ℝ)| ≤ 16 * 2 ^ 72 * g i := by
    intro i hi
    have a := zz_le (hn i (mem_range.mp hi)) (Nat.mod_lt r (by norm_num : 0 < 3))
    have b := zz_le (hn i (mem_range.mp hi)) (Nat.mod_lt s (by norm_num : 0 < 3))
    have hm : (m : ℝ) ≤ 2 ^ 36 := by exact_mod_cast hm
    unfold bk1
    by_cases q : r / 3 = i
    · simp only [hg]
      rw [if_pos q, mul_one]; split_ifs
      · unfold tr2; push_cast
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        calc _ ≤ (2 : ℝ) ^ 36 * (2 ^ 20 * 2 ^ 20) := mul_le_mul hm (mul_le_mul a b (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = _ := by ring
      · simp
    · rw [if_neg fun h => q h.1]; simpa using g0 i
  have pr : ∀ i ∈ range 21, ∀ j ∈ range i, |(mpr C i j r s : ℝ)| ≤ 31 * 2 ^ 72 * (g i + g j) := by
    intro i hi j hj
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    obtain ⟨σ, s1, s2⟩ := hs i hi j hj
    exact mpr_le (hn i hi) (hn j (hj.trans hi)) (ht i hi j hj) s1 s2 r s
  have one : ∀ i ∈ range 21, |∑ j ∈ range i, (mpr C i j r s : ℝ) + bk1 i i (tr2 C m i) r s| ≤ 31 * 2 ^ 72 * ∑ j ∈ range i, (g i + g j) + 16 * 2 ^ 72 * g i := by
    intro i hi
    refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) (tr i hi))
    rw [mul_sum]; exact sum_le_sum (pr i hi)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have c1 : ∑ i ∈ range 21, ∑ j ∈ range i, (g i + g j) = 20 * ∑ i ∈ range 21, g i := by
    simp only [sum_range_succ, sum_range_zero]; ring
  have c2 : ∑ i ∈ range 21, g i ≤ 1 := by
    simp only [hg, sum_ite_eq]; split_ifs <;> norm_num
  rw [c1]
  nlinarith
end T21.Ref.Cell
