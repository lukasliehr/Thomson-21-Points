import T21.TwoSide
import T21.TwoNode
import T21.TwoS07

/-! Soundness of `sideOK`. -/
noncomputable section
namespace T21.Two
open Finset Zonal

theorem iwp_eq (l k : ℕ) : (iwp (l : ℤ) k : ℝ) = ∏ j ∈ range k, μ l j := by
  induction k with
  | zero => simp [iwp]
  | succ k ih => rw [iwp, prod_range_succ, Int.cast_mul, ih, μ, Int.ofNat_eq_natCast]; push_cast; ring

theorem iw_eq (l k : ℕ) : (iw (l : ℤ) k : ℝ) = 2 / wt l k := by
  unfold iw wt
  split_ifs with h
  · simp
  · rw [iwp_eq, coef, prod_inv_distrib, div_mul_eq_div_div, div_self two_ne_zero, one_div, inv_inv]

theorem rowC_eq (k l : ℕ) (g W : List ℤ) (n : ℕ) (h : W.length ≤ n) :
    (rowC k l g W : ℝ) = ∑ i ∈ range n, (W.getD i 0 : ℝ) * (g.getD i 0 : ℝ)^2 * (2 / wt (l + i) k) := by
  induction g generalizing l W n with
  | nil => simp [rowC]
  | cons a g ih =>
    cases W with
    | nil => simp [rowC]
    | cons w W =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [rowC, sum_range_succ', Int.cast_add, ih (l+1) W m (by simpa using h), Int.ofNat_eq_natCast, Int.cast_mul, iw_eq]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      push_cast
      rw [add_comm]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (by ring)
      rw [show l + 1 + i = l + (i + 1) by ring]

theorem costP_eq (W : List ℤ) {x y : ℝ} (hx : x = 1 - y / 2) (G : List (List ℤ)) (t : List ℕ) (k : ℕ) (a b : Poly)
    (ha : ev a y = 2 * Az k 0 x) (hb : ev b y = 2 * Az (k+1) 0 x) :
    ev (costP W k G t a b) y = ∑ j ∈ range G.length, (rowC (k+j) 0 (G.getD j []) W : ℝ) * (1 + 2 * Az (k+j) 0 x) +
      2^122 * ∑ j ∈ range G.length, (t.getD j 0 : ℝ) * (1 + 2 * Az (k+j) 0 x) := by
  induction G generalizing k a b t with
  | nil => simp [costP]
  | cons g G ih =>
    have q : (headL t : ℝ) = (t.getD 0 0 : ℝ) ∧ ∀ j, (tailL t).getD j 0 = t.getD (j+1) 0 := by cases t <;> simp [headL, tailL]
    rw [costP, ev_add, ev_smul, ev_add, ha, List.length_cons, sum_range_succ', sum_range_succ', ih (tailL t) (k+1) b _ hb ?_]
    · simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, ev_cons, ev_nil, Int.ofNat_eq_natCast, q.2]
      push_cast
      rw [q.1]
      simp only [show ∀ i, k + 1 + i = k + (i + 1) from fun i => by ring]
      ring
    · rw [ev_sub, ev_mul, ha, hb, show k + 1 + 1 = k + 2 by ring, Az, hx]
      simp only [ev_cons, ev_nil]; push_cast; ring

theorem ev_odd
 (p : Poly) (v : ℝ) : ev (odd p) v = v * ev p (v^2) := by
  induction p with
  | nil => simp [odd]
  | cons a p ih => simp only [odd, ev_cons, ih]; push_cast; ring

/-- The cost weights. -/
def wv' (l : ℕ) : ℝ := (wS.getD l 0 : ℝ) / 2^40

theorem gN_zero {D : Node} (h : colsOK D = true) {l : ℕ} (hl : D.L < l ∨ l = 8 ∨ l = 9) (k : ℕ) : gN D l k = 0 := by
  simp only [colsOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  rw [gN]
  suffices (D.G.getD k []).getD l 0 = 0 by rw [this]; simp
  rw [List.getD_eq_getElem?_getD (l := D.G)]
  rcases lt_or_ge k D.G.length with hk | hk
  · rw [List.getElem?_eq_getElem hk, Option.getD_some]
    obtain ⟨h1, h2, h3⟩ := h.2 _ (List.getElem_mem hk)
    rcases hl with hl | rfl | rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · exact h2
    · exact h3
  · rw [List.getElem?_eq_none hk]; simp

theorem Sg_zero {N L : ℕ} (hN : L ≤ N) {g : ℕ → ℕ → ℝ} (h : ∀ l, L < l → ∀ k, g l k = 0) (z X : ℝ) : Sg N g z X = Sg L g z X := by
  symm
  refine sum_subset (Icc_subset_Icc_right hN) fun l hl hl' => sum_eq_zero fun k _ => ?_
  rw [h l (by simp only [mem_Icc] at hl hl'; omega) k, zero_mul]

theorem FreeOk.mono {L N : ℕ} (hN : L ≤ N) {g : ℕ → ℕ → ℝ} (h : ∀ l, L < l → ∀ k, g l k = 0) {lam H s m q Z ρ : ℝ}
    (f : FreeOk L g lam H s m q Z ρ) : FreeOk N g lam H s m q Z ρ := fun z X r a b c d => by
  rw [Sg_zero hN h]; exact f z X r a b c d

theorem wv_ok {Da Db : Node} (ha : colsOK Da = true) (hb : colsOK Db = true) :
    ∀ l ∈ Icc 1 15, 0 ≤ pser l ∧ 0 ≤ wv' l ∧ (1 ≤ pser l * wv' l ∨ ∀ k, gN Da l k = 0 ∧ gN Db l k = 0) := by
  have q : ∀ l < 16, l ≠ 0 → 0 ≤ serP.getD l 0 ∧ 0 ≤ wS.getD l 0 ∧ (l = 8 ∨ l = 9 ∨ l = 14 ∨ l = 15 ∨ serS * 2^40 ≤ serP.getD l 0 * wS.getD l 0) := by
    decide +kernel
  intro l hl
  obtain ⟨h1, h2⟩ := mem_Icc.mp hl
  obtain ⟨q1, q2, q3⟩ := q l (by omega) (by omega)
  have S0 : (0 : ℝ) < serS := by norm_num [serS]
  refine ⟨div_nonneg (Int.cast_nonneg q1) S0.le, div_nonneg (Int.cast_nonneg q2) (by positivity), ?_⟩
  have L14 : ∀ {D : Node}, colsOK D = true → D.L < 14 := fun h => by
    simp only [colsOK, Bool.and_eq_true, Nat.blt_eq] at h; exact h.1.1
  rcases q3 with rfl | rfl | rfl | rfl | q3
  · right; exact fun k => ⟨gN_zero ha (by simp) k, gN_zero hb (by simp) k⟩
  · right; exact fun k => ⟨gN_zero ha (by simp) k, gN_zero hb (by simp) k⟩
  · right; exact fun k => ⟨gN_zero ha (.inl (L14 ha)) k, gN_zero hb (.inl (L14 hb)) k⟩
  · right; exact fun k => ⟨gN_zero ha (.inl ((L14 ha).trans (by norm_num))) k, gN_zero hb (.inl ((L14 hb).trans (by norm_num))) k⟩
  · left
    have q3' : (serS : ℝ) * 2^40 ≤ serP.getD l 0 * wS.getD l 0 := by exact_mod_cast q3
    rw [pser, coefs, wv', div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith

/-- The multipliers of `0 ≤ 3 + 2 ∑ cos (k Δφ)`. -/
def tv (t : List ℕ) (k : ℕ) : ℝ := (t.getD k 0 : ℝ) / 2^40

theorem tv_nonneg (t : List ℕ) (k : ℕ) : 0 ≤ tv t k := by unfold tv; positivity

theorem cost_eq {D : Node} {t : List ℕ} (ht : t.length ≤ D.G.length) (h : colsOK D = true) (g0 : (D.G.getD 0 []).getD 0 0 = 0) (x : ℝ) :
    ∑ l ∈ Icc 1 15, wv' l * ∑ k ∈ range (l+1), gN D l k^2 / wt l k * (1 + 2 * Az k 0 x) +
      2 * ∑ k ∈ range (15+1), tv t k * (1 + 2 * Az k 0 x) = ev (costP wS 0 D.G t [2] [2, -1]) (2 - 2 * x) / 2^161 := by
  have hL : D.L < 16 := by simp only [colsOK, Bool.and_eq_true, Nat.blt_eq] at h; exact h.1.1.trans (by norm_num)
  have hG : D.G.length ≤ 16 := by simp only [colsOK, Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.2
  have hT : 2 * ∑ k ∈ range (15+1), tv t k * (1 + 2 * Az k 0 x) =
      2^122 * (∑ j ∈ range D.G.length, (t.getD j 0 : ℝ) * (1 + 2 * Az (0+j) 0 x)) / 2^161 := by
    rw [← sum_subset (range_subset_range.mpr hG) (fun k _ hk => by
      rw [tv, List.getD_eq_getElem?_getD, List.getElem?_eq_none (ht.trans (by simpa using hk))]; simp), mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [tv, zero_add]; ring
  rw [costP_eq wS (x := x) (by ring) D.G t 0 [2] [2, -1] (by simp [Az]) (by simp [Az]), add_div, hT]
  congr 1
  rw [sum_div]

  set M := max 16 D.G.length
  have a : ∀ l ∈ Icc 1 15, ∑ k ∈ range (l+1), gN D l k^2 / wt l k * (1 + 2 * Az k 0 x) =
      ∑ k ∈ range M, gN D l k^2 / wt l k * (1 + 2 * Az k 0 x) := fun l hl => by
    refine sum_subset (range_subset_range.mpr (by have := mem_Icc.mp hl; omega)) fun k _ hk => ?_
    have : coef l k = 0 := prod_eq_zero (mem_range.mpr (by simp at hk; omega) : l ∈ range k) (by simp [μ])
    have k0 : k ≠ 0 := by rintro rfl; simp at hk
    rw [wt, this, if_neg k0]; simp
  have b : ∀ f : ℕ → ℝ, ∑ l ∈ range 16, f l = (∑ l ∈ Icc 1 15, f l) + f 0 := fun f => by
    rw [sum_range_succ', range_eq_Ico, sum_Ico_add' (c := 1) (f := f)]; rfl
  rw [sum_congr rfl fun l hl => by rw [a l hl, mul_sum], sum_comm]
  symm
  refine (sum_subset (range_subset_range.mpr (le_max_right _ _)) fun j _ hj => ?_).trans (sum_congr rfl fun j _ => ?_)
  · rw [List.getD_eq_getElem?_getD (l := D.G), List.getElem?_eq_none (by simpa using hj), rowC_eq _ _ _ _ 16 (by decide)]; simp
  · rw [rowC_eq _ _ _ _ 16 (by decide), b]
    have : ((wS.getD 0 0 : ℤ) : ℝ) = 0 := by norm_num [wS]
    rw [this]
    simp only [zero_add, zero_mul, add_zero, sum_mul, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [wv', gN]; ring

theorem side_sound {D : Node} {t : List ℕ} {E d a : ℤ} {l : List ℤ} (g0 : (D.G.getD 0 []).getD 0 0 = 0)
    (h : sideOK serS (serP.headD 0) (sumI serP) D t E d a l = true) (a0 : 0 < a) {Xm : ℝ} (hX : ((a : ℝ) / d)^2 ≤ 2 - 2 * Xm) :
    PairOk 15 pser (gN D) wv' (tv t) (D.lam / 2^60) (D.h / D.N) (D.σ / D.N) (D.m / 2^60) Xm (E / 2^20) := by
  simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨c, ht, s0, N0, d0, hl, pos⟩ := h
  intro x x0 x1
  have N0' : (0 : ℝ) < D.N := by exact_mod_cast N0
  have s0' : (0 : ℝ) < D.σ := by exact_mod_cast s0
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  have a0' : (0 : ℝ) < a := by exact_mod_cast a0
  have S0 : (0 : ℝ) < serS := by norm_num [serS]
  set v := √(2 - 2*x) with hv
  have r0 : 0 ≤ 2 - 2*x := (sq_nonneg _).trans (hX.trans (by linarith))
  have v2 : v^2 = 2 - 2*x := Real.sq_sqrt r0
  have va : (a : ℝ) / d ≤ v := Real.le_sqrt_of_sq_le (hX.trans (by linarith))
  have vu : v ≤ 2 := by rw [hv, Real.sqrt_le_left (by norm_num)]; linarith
  have vp : 0 < v := lt_of_lt_of_le (by positivity) va
  have p := posCuts_sound _ d0 a l pos (x := v) (by rwa [div_le_iff₀' d0'] at va) (by
    have : (2 * d : ℝ) ≤ last a l := by exact_mod_cast hl
    nlinarith)
  have ce := cost_eq ht c g0 x
  rw [← v2] at ce
  have s1 : ∑ l ∈ range (15+1), pser l = (sumI serP : ℝ) / serS := by
    rw [sumI_eq, sum_div]; rfl
  have p0 : pser 0 = (serP.headD 0 : ℤ) / serS := rfl
  rw [s1, p0]
  have hU := U_le6
  generalize U = u at hU ⊢
  simp only [sideP, ev_add, ev_odd, ev_smul, ev_cons, ev_nil] at p
  push_cast at p
  set C := ev (costP wS 0 D.G t [2] [2, -1]) (v^2) with hC
  have q : ∀ A B X Y Z e : ℝ, X + 2 * Y = Z → e ≤ A + B - 1/2 * Z → e + Y ≤ A + B - 1/2 * X := fun _ _ _ _ _ _ h h' => by linarith
  refine q _ _ _ _ _ _ ce ?_
  have w : ∀ a b c d : ℝ, (a - 167641623 / 1000000 + b) / 3 + c - d ≤ (a - u + b) / 3 + c - d := fun _ _ _ _ => by linarith
  refine le_trans ?_ (w _ _ _ _)
  have k : 0 < (3 * serS * 1000000 * D.σ * 2^162 * v : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ k
  rw [← sub_nonneg]
  refine le_of_lt (lt_of_lt_of_eq p ?_)
  field_simp
  ring

end T21.Two
