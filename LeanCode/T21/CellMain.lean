import T21.CellAsm
import T21.CellApx
import T21.CellLoss

/-! **The inequality of a centre**: the integer matrix of a centre is, for a stationary configuration below the ceiling, at most the sum of
the squares of the region. -/

namespace T21.Ref.Cell
open Finset T21.Pd
open scoped RealInnerProductSpace

/-- The coordinates with natural indices. -/
noncomputable def co (d : Config) (i a : ℕ) : ℝ := d (Fin.ofNat 21 i) (Fin.ofNat 3 a)
/-- The centre in real numbers. -/
noncomputable def rc (C : ℕ) : Config := fun i => !₂[(zz C i 0 : ℝ) / 2 ^ 20, (zz C i 1 : ℝ) / 2 ^ 20, (zz C i 2 : ℝ) / 2 ^ 20]

theorem sum21 (f : ℕ → ℝ) : ∑ i : Fin 21, f i = ∑ i ∈ range 21, f i := Fin.sum_univ_eq_sum_range f 21
theorem in3 (x y : V) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
theorem nq3 (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [← real_inner_self_eq_norm_sq, in3]; ring
theorem rc0 (C : ℕ) (i : Fin 21) : rc C i 0 = (zz C i 0 : ℝ) / 2 ^ 20 := rfl
theorem rc1 (C : ℕ) (i : Fin 21) : rc C i 1 = (zz C i 1 : ℝ) / 2 ^ 20 := rfl
theorem rc2 (C : ℕ) (i : Fin 21) : rc C i 2 = (zz C i 2 : ℝ) / 2 ^ 20 := rfl
theorem co_fin (d : Config) (i : Fin 21) (a : Fin 3) : co d i a = d i a := by
  unfold co
  rw [show Fin.ofNat 21 (i : ℕ) = i from Fin.ofNat_val_eq_self i, show Fin.ofNat 3 (a : ℕ) = a from Fin.ofNat_val_eq_self a]
theorem cof0 (d : Config) (i : Fin 21) : co d i 0 = d i 0 := co_fin d i 0
theorem cof1 (d : Config) (i : Fin 21) : co d i 1 = d i 1 := co_fin d i 1
theorem cof2 (d : Config) (i : Fin 21) : co d i 2 = d i 2 := co_fin d i 2

theorem pairSum_range (f : Fin 21 → Fin 21 → ℝ) (g : ℕ → ℕ → ℝ) (h : ∀ i j : Fin 21, j < i → f j i = g i j) :
    pairSum f = ∑ i ∈ range 21, ∑ j ∈ range i, g i j := by
  unfold pairSum
  rw [sum_comm, ← sum21 fun i => ∑ j ∈ range i, g i j]
  refine sum_congr rfl fun i _ => ?_
  have e : range (i : ℕ) = (range 21).filter (· < (i : ℕ)) := by
    ext k; simp only [mem_range, mem_filter]; have := i.isLt; omega
  rw [e, sum_filter, ← Fin.sum_univ_eq_sum_range (fun j => if j < (i : ℕ) then g i j else 0) 21]
  refine sum_congr rfl fun j _ => ?_
  by_cases q : j < i
  · rw [if_pos q, if_pos (Fin.lt_def.mp q), h i j q]
  · rw [if_neg q, if_neg (mt Fin.lt_def.mpr q)]

section
variable (C : ℕ)

theorem U_mpr {i j : ℕ} (hj : j < i) (hi : i < 21) (D : ℕ → ℕ → ℝ) (k : ℝ) : U (mpr C i j) (vec D k) =
    6 * aa5 C i j * ((dz C i j 0 : ℝ) * (D i 0 - D j 0) + dz C i j 1 * (D i 1 - D j 1) + dz C i j 2 * (D i 2 - D j 2)) ^ 2 -
    2 * bb3 C i j * ((zz C i 0 : ℝ) * D i 0 + zz C i 1 * D i 1 + zz C i 2 * D i 2 + (zz C j 0 * D j 0 + zz C j 1 * D j 1 + zz C j 2 * D j 2)) *
      ((dz C i j 0 : ℝ) * (D i 0 - D j 0) + dz C i j 1 * (D i 1 - D j 1) + dz C i j 2 * (D i 2 - D j 2)) +
    uu C i j * 2 ^ 16 * ((D i 0 ^ 2 + D i 1 ^ 2 + D i 2 ^ 2) + (D j 0 ^ 2 + D j 1 ^ 2 + D j 2 ^ 2)) -
    aa3 C i j * 2 ^ 15 * ((D i 0 - D j 0) ^ 2 + (D i 1 - D j 1) ^ 2 + (D i 2 - D j 2) ^ 2) +
    2 * k * (-(aa8 C i j * ((dz C i j 0 : ℝ) * (D i 0 - D j 0) + dz C i j 1 * (D i 1 - D j 1) + dz C i j 2 * (D i 2 - D j 2))) +
      uu C i j * 2 ^ 4 * ((zz C i 0 : ℝ) * D i 0 + zz C i 1 * D i 1 + zz C i 2 * D i 2 + (zz C j 0 * D j 0 + zz C j 1 * D j 1 + zz C j 2 * D j 2))) := by
  have hj' := hj.trans hi
  have s : ∀ a b, id3 a b = id3 b a := fun a b => by unfold id3; simp only [eq_comm]
  have e : mpr C i j = fun r s => bk1 j i (tc C i j) r s + bk1 j j (tq C i j) r s + bor j (lq C i j) r s + (bk1 i i (tp C i j) r s + bor i (lp C i j) r s) := rfl
  rw [e, U_add, U_add, U_add, U_add, U_bk1_lt hj hi, U_bk1_eq hj' _ (fun a b => by unfold tq; rw [s a b]; ring), U_bor hj',
    U_bk1_eq hi _ (fun a b => by unfold tp; rw [s a b]; ring), U_bor hi]
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  simp only [qf3, sum_range_succ, sum_range_zero, zero_add, tc, tq, tp, lq, lp, id3, if_neg h01, if_neg h02, if_neg h12, if_neg h01.symm, if_neg h02.symm,
    if_neg h12.symm, if_true]
  push_cast
  ring

theorem U_tr2 {i : ℕ} (hi : i < 21) (m : ℕ) (D : ℕ → ℕ → ℝ) (k : ℝ) : U (bk1 i i (tr2 C m i)) (vec D k) =
    m * ((zz C i 0 : ℝ) * D i 0 + zz C i 1 * D i 1 + zz C i 2 * D i 2) ^ 2 := by
  rw [U_bk1_eq hi _ (fun a b => by unfold tr2; ring)]
  simp only [qf3, sum_range_succ, sum_range_zero, zero_add, tr2]
  push_cast
  ring

variable {C}

theorem ep_rc (i : Fin 21) : ep (rc C) i = (ee C i : ℝ) / 2 ^ 40 := by
  rw [ep, nq3, rc0, rc1, rc2, ee]; push_cast; ring

theorem ep_bd {i : Fin 21} (h : nodeOk C i) : 0 ≤ ep (rc C) i ∧ ep (rc C) i ≤ 1 / 2 ^ 24 := by
  have a : (0 : ℝ) ≤ ee C i := by exact_mod_cast h.2.1
  have b : (ee C i : ℝ) ≤ 65536 := by exact_mod_cast h.2.2
  rw [ep_rc]
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at b ⊢; linarith⟩

theorem shr (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

theorem ss8_apx {i j : Fin 21} (hi : nodeOk C i) (hj : nodeOk C j) :
    |(aa8 C i j : ℝ) / 2 ^ 52 - (8 - 2 * (ep (rc C) j + ep (rc C) i)) * ((aa3 C i j : ℝ) / 2 ^ 52)| ≤ 1 / 2 ^ 50 := by
  have ei : ((pt C i).e : ℝ) = 2 ^ 40 * ep (rc C) i := by
    rw [ep_rc]; have : ((pt C i).e : ℝ) = ee C i := by exact_mod_cast hi.1
    rw [this]; field_simp
  have ej : ((pt C j).e : ℝ) = 2 ^ 40 * ep (rc C) j := by
    rw [ep_rc]; have : ((pt C j).e : ℝ) = ee C j := by exact_mod_cast hj.1
    rw [this]; field_simp
  have bi := ep_bd hi
  have bj := ep_bd hj
  have e : ss8 C i j = ((pt C i).e + (pt C j).e) * aa3 C i j / 2 ^ 39 := shr _ _
  have p : (0 : ℝ) < 2 ^ 39 := by positivity
  have l1 : (ss8 C i j : ℝ) * 2 ^ 39 ≤ ((pt C i).e + (pt C j).e) * aa3 C i j := by rw [e]; exact_mod_cast Nat.div_mul_le_self _ _
  have l2 : (((pt C i).e : ℝ) + (pt C j).e) * aa3 C i j < (ss8 C i j + 1) * 2 ^ 39 := by
    rw [e]
    have := Nat.lt_div_mul_add (a := ((pt C i).e + (pt C j).e) * aa3 C i j) (Nat.two_pow_pos 39)
    have : ((pt C i).e + (pt C j).e) * aa3 C i j < (((pt C i).e + (pt C j).e) * aa3 C i j / 2 ^ 39 + 1) * 2 ^ 39 := by
      generalize ((pt C i).e + (pt C j).e) * aa3 C i j = x at this ⊢
      rw [Nat.add_mul, Nat.one_mul]; exact this
    exact_mod_cast this
  rw [ei, ej] at l1 l2
  have a0 : (0 : ℝ) ≤ aa3 C i j := Nat.cast_nonneg _
  have le : ss8 C i j ≤ 8 * aa3 C i j := by
    have : (ss8 C i j : ℝ) ≤ 8 * aa3 C i j := by
      have : (2 ^ 40 * ep (rc C) i + 2 ^ 40 * ep (rc C) j) * aa3 C i j ≤ 2 ^ 17 * aa3 C i j :=
        mul_le_mul_of_nonneg_right (by have b1 := bi.2; have b2 := bj.2; norm_num at b1 b2 ⊢; linarith) a0
      norm_num at this l1 ⊢; linarith
    exact_mod_cast this
  have e8 : (aa8 C i j : ℝ) = 8 * aa3 C i j - ss8 C i j := by unfold aa8; rw [Nat.cast_sub le]; push_cast; ring
  rw [e8, abs_le]
  norm_num at l1 l2 ⊢
  constructor <;> nlinarith

/-- **One pair of a centre.** -/
theorem pair_main {i j : Fin 21} (hij : j < i) (ni : nodeOk C i) (nj : nodeOk C j) (t : tst C i j) (hs : 3 / 5 ≤ ‖rc C j - rc C i‖)
    (d : Config) {r : ℝ} (hr : 3 / 5 ≤ r) :
    12 * ((uu C i j : ℝ) / 2 ^ 50) - 3 * (ep (rc C) j + ep (rc C) i) * ((uu C i j : ℝ) / 2 ^ 50) + U (mpr C i j) (vec (co d) (1 / 2 ^ 7)) / 2 ^ 66 ≤
      pf ‖rc C j - rc C i‖ ⟪rc C j - rc C i, d j - d i⟫ (‖d j - d i‖ ^ 2) (⟪rc C j, d j⟫ + ⟪rc C i, d i⟫) (‖d j‖ ^ 2 + ‖d i‖ ^ 2) (ep (rc C) j + ep (rc C) i) -
        (ep (rc C) j + ep (rc C) i) * (‖d j - d i‖ ^ 2 / (‖rc C j - rc C i‖ ^ 2 * r)) + (1 / 2 ^ 36 + 1 / 2 ^ 18 * (‖d j‖ ^ 2 + ‖d i‖ ^ 2)) := by
  have bi := ep_bd ni
  have bj := ep_bd nj
  have n1 : ∀ {k : Fin 21}, nodeOk C k → ‖rc C k‖ ≤ 1 := fun {k} h => by
    have := (ep_bd h).1; unfold ep at this
    exact abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  set s := ‖rc C j - rc C i‖ with hs'
  have hs2 : s ≤ 2 := (norm_sub_le _ _).trans (by linarith [n1 ni, n1 nj])
  have hN : ((nn C i j : ℕ) : ℝ) = 2 ^ 40 * s ^ 2 := by
    have h : ((nn C i j : ℤ) : ℝ) = _ := congrArg (fun z : ℤ => (z : ℝ)) (nn_eq C i j)
    rw [Int.cast_natCast] at h
    rw [h, hs', nq3]
    simp only [PiLp.sub_apply, rc0, rc1, rc2]
    push_cast; ring
  have t1 : (1393796574908084934183468428242578257575936 : ℝ) ≤ (uu C i j * uu C i j : ℝ) * nn C i j := by exact_mod_cast t.1
  have t2 : (uu C i j * uu C i j : ℝ) * nn C i j ≤ 1393796574908163946345982392040522594123776 := by exact_mod_cast t.2
  have R := recip hs hN t1 t2 (shr _ _) (shr _ _) (shr _ _) (a3 := aa3 C i j) (b3 := bb3 C i j) (a5 := aa5 C i j)
  have cs : ⟪rc C j - rc C i, d j - d i⟫ ^ 2 ≤ s ^ 2 * ‖d j - d i‖ ^ 2 := by
    rw [← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ s * ‖d j - d i‖)]; exact abs_real_inner_le_norm _ _
  have q2 : ‖d j - d i‖ ^ 2 ≤ 2 * (‖d j‖ ^ 2 + ‖d i‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ (d j) (d i)
    nlinarith [mul_self_nonneg ‖d j + d i‖]
  have m2 : (⟪rc C j, d j⟫ + ⟪rc C i, d i⟫) ^ 2 ≤ 2 * (‖d j‖ ^ 2 + ‖d i‖ ^ 2) := by
    have o : ∀ {k : Fin 21}, nodeOk C k → ⟪rc C k, d k⟫ ^ 2 ≤ ‖d k‖ ^ 2 := fun {k} h => by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg (d k))]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (n1 h))
    have := o ni; have := o nj
    nlinarith [sq_nonneg (⟪rc C j, d j⟫ - ⟪rc C i, d i⟫)]
  have main := pair_apx hs hs2 hr (sq_nonneg _) q2 cs m2 (add_nonneg bj.1 bi.1) (by have b1 := bi.2; have b2 := bj.2; norm_num at b1 b2 ⊢; linarith) R.1 R.2.1 R.2.2.1 R.2.2.2
    (ss8_apx ni nj)
  refine le_trans (le_of_eq ?_) main
  rw [U_mpr C (Fin.lt_def.mp hij) i.isLt, in3, in3 (rc C j), in3 (rc C i), nq3 (d j - d i), nq3 (d j), nq3 (d i)]
  simp only [PiLp.sub_apply, rc0, rc1, rc2, cof0, cof1, cof2, dz]
  push_cast
  ring

/-- The matrix of a centre with the constant and the rounding. -/
def cM (m16 : ℕ) (K : ℤ) (r s : ℕ) : ℤ := mct C (2 ^ 26 * m16) r s + (∑ i ∈ range 21, bk1 i i (fun a b => -(20 * 2 ^ 48) * id3 a b) r s + cor K r s)

variable (C) in
def Cu : ℕ := ∑ i ∈ range 21, ∑ j ∈ range i, uu C i j
variable (C) in
def Ce : ℕ := ∑ i ∈ range 21, ∑ j ∈ range i, uu C i j * ((pt C i).e + (pt C j).e)

theorem pairSum_3 (F G : Fin 21 → Fin 21 → ℝ) (a b : ℝ) : pairSum (fun i j => F i j + (a + b * G i j)) = pairSum F + (pairSum (fun _ _ => a) + b * pairSum G) := by
  rw [pairSum_add, pairSum_add, pairSum_mul]

theorem U_dgl (t : ℤ) (D : ℕ → ℕ → ℝ) (k : ℝ) : U (fun r s => ∑ i ∈ range 21, bk1 i i (fun a b => t * id3 a b) r s) (vec D k) =
    t * ∑ i ∈ range 21, (D i 0 ^ 2 + D i 1 ^ 2 + D i 2 ^ 2) := by
  rw [U_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [U_bk1_eq (mem_range.mp hi) _ fun a b => by unfold id3; simp only [eq_comm]]
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  simp only [qf3, sum_range_succ, sum_range_zero, zero_add, id3, if_neg h01, if_neg h02, if_neg h12, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm, if_true]
  push_cast
  ring

/-- **The inequality of a centre.** -/
theorem center_main {m16 : ℕ} {K : ℤ} (hn : ∀ i < 21, nodeOk C i) (ht : ∀ i < 21, ∀ j < i, tst C i j) (R : RegR) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1)
    (sy : stationary Y) {E : ℝ} (hE : energy Y ≤ E) (hr : ∀ i j, i < j → 3 / 5 ≤ ‖Y i - Y j‖) (hc : ∀ i j, i < j → 3 / 5 ≤ ‖rc C i - rc C j‖)
    (H : ∀ i j, i < j → R.Pair (rc C) Y i j) (hν : ∀ i, (∑ j, if i < j then R.τ i j else if j < i then R.τ j i else 0) + R.μ ≤ R.ν i ^ 2)
    (hμ : 16 * R.μ = m16) (hK : (K : ℝ) ≤ 12 * Cu C * 2 ^ 30 - 3 * Ce C / 2 ^ 10 - 12 * E * 2 ^ 80 - 210 * 2 ^ 44 - 21 * 2 ^ 30 * m16) :
    U (cM (C := C) m16 K) (vec (co (Y - rc C)) (1 / 2 ^ 7)) ≤ 2 ^ 68 * R.sq (Y - rc C) := by
  set d := Y - rc C with hd
  have μ0 : 0 ≤ R.μ := by have : (0 : ℝ) ≤ m16 := Nat.cast_nonneg _; linarith
  have low := center_lower R hY sy H hν μ0 fun i => (ep_bd (hn i i.isLt)).1
  rw [← hd] at low
  have e1 : U (cM (C := C) m16 K) (vec (co d) (1 / 2 ^ 7)) = (∑ i ∈ range 21, ∑ j ∈ range i, U (mpr C i j) (vec (co d) (1 / 2 ^ 7))) +
      2 ^ 26 * m16 * ∑ i ∈ range 21, ((zz C i 0 : ℝ) * co d i 0 + zz C i 1 * co d i 1 + zz C i 2 * co d i 2) ^ 2 -
      20 * 2 ^ 48 * ∑ i ∈ range 21, (co d i 0 ^ 2 + co d i 1 ^ 2 + co d i 2 ^ 2) + K / 2 ^ 14 := by
    have a : cM (C := C) m16 K = fun r s => mct C (2 ^ 26 * m16) r s + (∑ i ∈ range 21, bk1 i i (fun a b => -(20 * 2 ^ 48) * id3 a b) r s + cor K r s) := rfl
    have b : mct C (2 ^ 26 * m16) = fun r s => ∑ i ∈ range 21, (∑ j ∈ range i, mpr C i j r s + bk1 i i (tr2 C (2 ^ 26 * m16) i) r s) := rfl
    rw [a, U_add, U_add, U_dgl, U_cor, b, U_sum]
    have c : ∀ i ∈ range 21, U (fun r s => ∑ j ∈ range i, mpr C i j r s + bk1 i i (tr2 C (2 ^ 26 * m16) i) r s) (vec (co d) (1 / 2 ^ 7)) =
        ∑ j ∈ range i, U (mpr C i j) (vec (co d) (1 / 2 ^ 7)) + 2 ^ 26 * m16 * ((zz C i 0 : ℝ) * co d i 0 + zz C i 1 * co d i 1 + zz C i 2 * co d i 2) ^ 2 := by
      intro i hi
      rw [U_add, U_sum, U_tr2 C (mem_range.mp hi)]
      push_cast; ring
    rw [sum_congr rfl c, sum_add_distrib, ← mul_sum]
    push_cast; ring
  have nd : ∑ i, ‖d i‖ ^ 2 = ∑ i ∈ range 21, (co d i 0 ^ 2 + co d i 1 ^ 2 + co d i 2 ^ 2) := by
    rw [← sum21 fun i => co d i 0 ^ 2 + co d i 1 ^ 2 + co d i 2 ^ 2]
    exact sum_congr rfl fun i _ => by rw [nq3, cof0, cof1, cof2]
  have rd : 2 ^ 40 * ∑ i, ⟪rc C i, d i⟫ ^ 2 = ∑ i ∈ range 21, ((zz C i 0 : ℝ) * co d i 0 + zz C i 1 * co d i 1 + zz C i 2 * co d i 2) ^ 2 := by
    rw [← sum21 fun i => ((zz C i 0 : ℝ) * co d i 0 + zz C i 1 * co d i 1 + zz C i 2 * co d i 2) ^ 2, mul_sum]
    exact sum_congr rfl fun i _ => by rw [in3, rc0, rc1, rc2, cof0, cof1, cof2]; ring
  -- the pairs
  have key := pairSum_le (f := fun j i => 12 * ((uu C i j : ℝ) / 2 ^ 50) - 3 * (ep (rc C) j + ep (rc C) i) * ((uu C i j : ℝ) / 2 ^ 50) +
      U (mpr C i j) (vec (co d) (1 / 2 ^ 7)) / 2 ^ 66) fun j i hij => pair_main hij (hn i i.isLt) (hn j j.isLt) (ht i i.isLt j (Fin.lt_def.mp hij)) (hc j i hij) d (hr j i hij)
  rw [pairSum_3] at key
  have s1 : pairSum (fun _ _ => (1 : ℝ) / 2 ^ 36) = 210 / 2 ^ 36 := by
    rw [pairSum_range _ (fun _ _ => 1 / 2 ^ 36) fun _ _ _ => rfl]
    simp only [sum_const, card_range, nsmul_eq_mul, sum_range_succ, sum_range_zero]
    norm_num
  have s2 : pairSum (fun i j => ‖d i‖ ^ 2 + ‖d j‖ ^ 2) = 20 * ∑ i, ‖d i‖ ^ 2 := by
    have := pairSum_nodes (fun _ _ => 1) fun i => ‖d i‖ ^ 2
    simp only [one_mul] at this
    rw [this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    have : ∀ j : Fin 21, (if i < j then (1 : ℝ) else if j < i then 1 else 0) = 1 - if i = j then 1 else 0 := by
      intro j; rcases lt_trichotomy i j with h | h | h
      · rw [if_pos h, if_neg h.ne, sub_zero]
      · subst h; simp
      · rw [if_neg h.not_gt, if_pos h, if_neg h.ne', sub_zero]
    rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_ite_eq]
    simp; norm_num
  have ec : ∀ i < 21, ((pt C i).e : ℝ) = 2 ^ 40 * ep (rc C) (Fin.ofNat 21 i) := fun i hi => by
    have a : ((pt C i).e : ℝ) = ee C i := by exact_mod_cast (hn i hi).1
    have b : ((Fin.ofNat 21 i : Fin 21) : ℕ) = i := Nat.mod_eq_of_lt hi
    rw [a, ep_rc, b]; field_simp
  have s3 : pairSum (fun j i => 12 * ((uu C i j : ℝ) / 2 ^ 50) - 3 * (ep (rc C) j + ep (rc C) i) * ((uu C i j : ℝ) / 2 ^ 50) +
      U (mpr C i j) (vec (co d) (1 / 2 ^ 7)) / 2 ^ 66) = 12 * Cu C / 2 ^ 50 - 3 * Ce C / 2 ^ 90 +
      (∑ i ∈ range 21, ∑ j ∈ range i, U (mpr C i j) (vec (co d) (1 / 2 ^ 7))) / 2 ^ 66 := by
    rw [pairSum_range _ (fun i j => 12 / 2 ^ 50 * (uu C i j : ℝ) - 3 / 2 ^ 90 * (uu C i j * ((pt C i).e + (pt C j).e)) +
      1 / 2 ^ 66 * U (mpr C i j) (vec (co d) (1 / 2 ^ 7))) fun i j _ => ?_]
    · simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, Cu, Ce]
      push_cast; ring
    · have bi : (Fin.ofNat 21 (i : ℕ)) = i := Fin.ofNat_val_eq_self i
      have bj : (Fin.ofNat 21 (j : ℕ)) = j := Fin.ofNat_val_eq_self j
      rw [ec i i.isLt, ec j j.isLt, bi, bj]; ring
  rw [s1, s2, s3] at key
  have ep2 : ∑ i, ep (rc C) i ^ 2 ≤ 21 / 2 ^ 48 := by
    have : ∑ i, ep (rc C) i ^ 2 ≤ ∑ _i : Fin 21, (1 : ℝ) / 2 ^ 48 := sum_le_sum fun i _ => by
      have b := ep_bd (hn i i.isLt)
      calc _ ≤ (1 / 2 ^ 24 : ℝ) ^ 2 := pow_le_pow_left₀ b.1 b.2 2
        _ = _ := by norm_num
    refine this.trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have e2 := mul_le_mul_of_nonneg_left ep2 (by linarith : 0 ≤ 4 * R.μ)
  rw [e1, ← nd, ← rd]
  have key := key.trans (add_le_add_left low _ |> fun h => by linarith : _ ≤ 12 * energy Y + 4 * R.sq d - 16 * R.μ * ∑ i, ⟪rc C i, d i⟫ ^ 2 + 4 * R.μ * ∑ i, ep (rc C) i ^ 2 +
    (210 / 2 ^ 36 + 1 / 2 ^ 18 * (20 * ∑ i, ‖d i‖ ^ 2)))
  have m16' : (m16 : ℝ) = 16 * R.μ := hμ.symm
  rw [m16'] at hK ⊢
  generalize ∑ i ∈ range 21, ∑ j ∈ range i, U (mpr C i j) (vec (co d) (1 / 2 ^ 7)) = Q at *
  generalize ∑ i, ⟪rc C i, d i⟫ ^ 2 = N at *
  generalize ∑ i, ‖d i‖ ^ 2 = A at *
  generalize R.μ = μ at *
  generalize ∑ i, ep (rc C) i ^ 2 = B at *
  have key := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 ^ 66)
  have hK := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 14)
  have hE := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 12 * 2 ^ 66)
  have e2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 ^ 66)
  generalize μ * N = μN at *
  ring_nf at key hK hE e2 ⊢
  linarith
end
end T21.Ref.Cell
