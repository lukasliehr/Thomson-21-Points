import T21.OneNB

/-! # Soundness of the kernel test for the pieces near the optimum -/
noncomputable section
namespace T21.One
open Finset T21.Face T21.Face.K T21.One.K CaseGeometry

/-! ### The changed series -/
/-- the change of a series at the product `x`, unit `2^-26` -/
def pv (P : Pa) (x : ℝ) : ℝ := ((P.a0 : ℝ) - P.b0) + ((P.a1 : ℝ) - P.b1) * x + ((P.a2 : ℝ) - P.b2) * ((3 * x ^ 2 - 1) / 2)
theorem pv_zero (x : ℝ) : pv p00 x = 0 := by simp [pv, p00]
theorem sub_two' (f a c b : ℕ) : ((Nat.sub (Nat.add f a) (Nat.add c b) : ℕ) : ℝ) - ((Nat.sub (Nat.add c b) (Nat.add f a) : ℕ) : ℝ) = f + a - c - b := by
  rw [sub_two]; simp only [Nat.add_eq]; push_cast; ring
theorem ser_na (r j : ℕ) (P : Pa) (x : ℝ) : ser leg2 (hl (na r j P) (nb r j P)) x * 2 ^ 26 = ser leg2 (hl (la r j) (lb r j)) x * 2 ^ 26 + pv P x := by
  rw [ser_hl (na_len ..) (nb_len ..), ser_hl (la_len ..) (lb_len ..)]
  have q0 : Zonal.P 0 x = 1 := P_zero x
  have q1 := P1 x
  have q2 := P2 x
  unfold na nb la lb lst pv
  generalize 2147483648 = C
  simp only [rd]
  rw [q0, q1, q2]
  have s0 := sub_two' (fld r (Nat.add (Nat.mul 8 j) 0)) P.a0 C P.b0
  have s1 := sub_two' (fld r (Nat.add (Nat.mul 8 j) 1)) P.a1 C P.b1
  have s2 := sub_two' (fld r (Nat.add (Nat.mul 8 j) 2)) P.a2 C P.b2
  have t0 := sub_two (fld r (Nat.add (Nat.mul 8 j) 0)) C
  have t1 := sub_two (fld r (Nat.add (Nat.mul 8 j) 1)) C
  have t2 := sub_two (fld r (Nat.add (Nat.mul 8 j) 2)) C
  linear_combination s0 - t0 + x * (s1 - t1) + ((3 * x ^ 2 - 1) / 2) * (s2 - t2)

theorem fnd_cons (i j : ℕ) (P : Pa) (L : List Pa) : fnd i j (P :: L) = if P.i = i ∧ P.j = j then P else fnd i j L := by
  rw [fnd]
  by_cases h : P.i = i ∧ P.j = j
  · rw [if_pos h, h.1, h.2]; simp
  · rw [if_neg h]
    have : (Nat.beq P.i i && Nat.beq P.j j) = false := Bool.eq_false_iff.mpr fun q => by
      rw [Bool.and_eq_true] at q
      exact h ⟨Nat.eq_of_beq_eq_true q.1, Nat.eq_of_beq_eq_true q.2⟩
    rw [this]; rfl
theorem pairs_single (a b : Label) (h : a < b) (v : ℝ) : pairs (fun i j => if i = a ∧ j = b then v else 0) = v := by
  unfold pairs
  rw [sum_eq_single a, sum_eq_single b]
  · simp [h]
  · intro j _ hj; simp [hj]
  · simp
  · intro i _ hi; exact sum_eq_zero fun j _ => by simp [hi]
  · simp
/-- The sum of the changes over all pairs. -/
theorem pairs_fnd (x : Label → Label → ℝ) : ∀ {ps : List Pa}, (∀ q ∈ ps, q.i < 21 ∧ q.j < q.i) → ndp ps = true →
    pairs (fun i j => pv (fnd (max i j).val (min i j).val ps) (x i j)) = (ps.map fun q => pv q (x (lb27 q.j) (lb27 q.i))).sum
  | [], _, _ => by
    have : pairs (fun i j => pv (fnd (max i j).val (min i j).val []) (x i j)) = pairs fun _ _ => 0 := pairs_congr fun i j _ => pv_zero _
    rw [this]; simp [pairs]
  | P :: L, V, N => by
    rw [ndp, Bool.and_eq_true] at N
    have ih := pairs_fnd x (fun q hq => V q (List.mem_cons_of_mem _ hq)) N.2
    obtain ⟨v1, v2⟩ := V P (List.mem_cons_self ..)
    have vi := val_lb27 v1
    have vj := val_lb27 (v2.trans v1)
    rw [List.map_cons, List.sum_cons, ← ih, ← pairs_single (lb27 P.j) (lb27 P.i) (Fin.lt_def.mpr (by rw [vi, vj]; exact v2)) (pv P (x (lb27 P.j) (lb27 P.i))), ← pairs_add]
    refine pairs_congr fun i j ij => ?_
    rw [max_eq_right ij.le, min_eq_left ij.le, fnd_cons]
    by_cases h : P.i = j.val ∧ P.j = i.val
    · have e1 : lb27 P.i = j := by rw [h.1]; exact lb27_val j
      have e2 : lb27 P.j = i := by rw [h.2]; exact lb27_val i
      have z : fnd j.val i.val L = p00 := by
        rcases fnd_cases j.val i.val L with e | ⟨m, a, b⟩
        · exact e
        · have := List.all_eq_true.mp N.1 _ m
          rw [a, b, h.1, h.2] at this
          simp at this
      rw [if_pos h, if_pos ⟨e2.symm, e1.symm⟩, z, pv_zero, add_zero, e1, e2]
    · rw [if_neg h, if_neg, zero_add]
      rintro ⟨rfl, rfl⟩
      exact h ⟨vi.symm, vj.symm⟩

/-! ### The value -/
theorem nval_real {m e d g g' K D : ℕ} (hD : (∑ i ∈ range 21, fld d i) = D) (h : nval m e d g g' K = true) :
    (10000000000 : ℝ) * (80128 * 2 ^ 54 + (16 * K + 2 * g')) + (62831853072 * 2 ^ 34 * (21 * m + D) + 3352832448000 * 2 ^ 54) ≤
      10000000000 * (e + 16 * (38 * 2 ^ 63) + 2 * g) := by
  have h := Nat.le_of_ble_eq_true h
  rw [sumN_eq, hD] at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have h : ((10000000000 * (80128 * 18014398509481984 + (16 * K + 2 * g')) + (62831853072 * 17179869184 * (21 * m + D) + 3352832448000 * 18014398509481984) : ℕ) : ℝ) ≤
      ((10000000000 * (e + 16 * (38 * 9223372036854775808) + 2 * g) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h
  norm_num at h ⊢
  linarith
theorem nfinal_real {g g' e W K S F E p : ℝ} (hW : 0 ≤ W) (hp : p < 3.1415926536)
    (hv : (10000000000 : ℝ) * (80128 * 2 ^ 54 + (16 * K + 2 * g')) + (62831853072 * 2 ^ 34 * W + 3352832448000 * 2 ^ 54) ≤
      10000000000 * (e + 16 * (38 * 2 ^ 63) + 2 * g))
    (hF : F = (38 * 2 ^ 63 - K) / 2 ^ 50 - 14592)
    (hB : e / 2 ^ 54 - 2 ^ 16 + 2 * S / 2 ^ 26 + F - 2 * p * (W / 2 ^ 20) ≤ 2 * E) (hE : E < 167.6416224) : S * 2 ^ 28 < g - g' := by
  have hpw : 2 * p * (W / 2 ^ 20) ≤ 6.2831853072 * (W / 2 ^ 20) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  subst hF
  norm_num at *
  linarith

/-! ### The theorem -/
/-- What a piece proves: for a minimizer with the hull `R` and with its edges in the intervals of the piece, every condition is false. -/
def NearP (R : RW) (P : NP) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Cells R P.st Y σ →
  ∀ c ∈ P.cs, (c.ps.map fun q => pv q (product Y (σ (lb27 q.j)) (σ (lb27 q.i)))).sum * 2 ^ 28 < (c.g : ℝ) - c.g'

/-- **The pieces of a list that passes the kernel test.** -/
theorem near_sound (kn : Known) {R : RW} {F : FR} {L : List NP} (hR : rowK R = true) (hF : frK R F = true) (hL : npsK mX0 bX0 R F L = true) :
    ∀ P ∈ L, NearP R P := by
  intro P hP Y hY A σ fit cl c hc
  obtain ⟨h07, h11, h15, h16, h19, h23, h24a, h24c⟩ := kn
  have rf := rowK_sound hR
  obtain ⟨w, X, hw, H⟩ := near_facts rf.l1 rf.l2 hF hL P hP
  obtain ⟨⟨val, nd, rg⟩, pf⟩ := H c hc
  obtain ⟨-, -, ⟨con, len, deg⟩, -⟩ := frK_split hF
  have cx := mkNCtx (D := dt F P w X c) hw rf pf fit cl
  generalize eD : dt F P w X c = D at cx
  have inj : Set.InjOn (Tt R σ.symm) (range 38 : Set ℕ) := fun i hi j hj h => cx.Tt_inj (by simpa using hi) (by simpa using hj) h
  obtain ⟨f, hf⟩ : ∃ f : Finset Label → ℝ, ∀ i < 38, f (Tt R σ.symm i) = bd (D.k i) :=
    ⟨fun s => bd (D.k (Function.invFunOn (Tt R σ.symm) (range 38 : Set ℕ) s)), fun i hi => congrArg (fun k => bd (D.k k)) (inj.leftInvOn_invFunOn (by simpa using hi))⟩
  have ok := cx.ok h07 h15 h16 h19 hY hf
  have un := hY.1.2
  have E := e0_sound (Y := fun i => Y (σ i)) (fun i => un _) deg len con
  -- the series of the condition
  have ch : ∀ i j : Label, ser leg2 (D.H i j) (product Y (σ i) (σ j)) =
      ser leg2 (Hs F.h i j) (product Y (σ i) (σ j)) + pv (fnd (max i j).val (min i j).val c.ps) (product Y (σ i) (σ j)) / 2 ^ 26 := fun i j => by
    have := ser_na (F.h.getD (max i j).val 0) (min i j).val (fnd (max i j).val (min i j).val c.ps) (product Y (σ i) (σ j))
    rw [← eD]
    show ser leg2 (hl (na _ _ _) (nb _ _ _)) _ = ser leg2 (hl (la _ _) (lb _ _)) _ + _
    rw [← mul_left_inj' (show (2 : ℝ) ^ 26 ≠ 0 by norm_num), add_mul, div_mul_cancel₀ _ (by norm_num)]; exact this
  have E' : (F.e : ℝ) / 2 ^ 54 - 2 ^ 16 + 2 * (c.ps.map fun q => pv q (product Y (σ (lb27 q.j)) (σ (lb27 q.i)))).sum / 2 ^ 26 ≤
      ∑ i, ∑ j, if i ≠ j then ser leg2 (D.H i j) (product Y (σ i) (σ j)) else 0 := by
    have e : (∑ i, ∑ j, if i ≠ j then ser leg2 (D.H i j) (product Y (σ i) (σ j)) else 0) =
        (∑ i, ∑ j, if i ≠ j then ser leg2 (Hs F.h i j) (product Y (σ i) (σ j)) else 0) +
          (∑ i : Label, ∑ j : Label, if i ≠ j then pv (fnd (max i j).val (min i j).val c.ps) (product Y (σ i) (σ j)) else 0) / 2 ^ 26 := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i ≠ j
      · rw [if_pos h, if_pos h, if_pos h, ch]
      · rw [if_neg h, if_neg h, if_neg h]; simp
    rw [e, offdiag (fun i j => pv (fnd (max i j).val (min i j).val c.ps) (product Y (σ i) (σ j))) fun i j => by rw [max_comm, min_comm, prod_symm Y (σ i)],
      pairs_fnd (fun i j => product Y (σ i) (σ j)) rg nd]
    have E : (F.e : ℝ) / 2 ^ 54 - 2 ^ 16 ≤ ∑ i, ∑ j, if i ≠ j then ser leg2 (Hs F.h i j) (product Y (σ i) (σ j)) else 0 := by
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero] at E; exact E
    linarith
  have re : (∑ i, ∑ j, if i ≠ j then ser leg2 (D.H i j) (product Y (σ i) (σ j)) else 0) =
      ∑ i, ∑ j, if i ≠ j then ser leg2 ((mkN R D σ.symm f).H i j) (product Y i j) else 0 := by
    symm
    refine (Equiv.sum_comp σ _).symm.trans (sum_congr rfl fun i _ => (Equiv.sum_comp σ _).symm.trans (sum_congr rfl fun j _ => ?_))
    show (if σ i ≠ σ j then ser leg2 (D.H (σ.symm (σ i)) (σ.symm (σ j))) (product Y (σ i) (σ j)) else 0) =
      if i ≠ j then ser leg2 (D.H i j) (product Y (σ i) (σ j)) else 0
    rw [σ.symm_apply_apply, σ.symm_apply_apply]
    by_cases h : i = j
    · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr (congrArg σ h))]
    · rw [if_pos h, if_pos fun g => h (σ.injective g)]
  rw [re] at E'
  have HB := hull_bound_opp tabs h07 h15 h19 hY A ok h11 h23 h24a h24c E'
  -- faces
  have Fs : ∑ s ∈ A.tiles, (mkN R D σ.symm f).f s = (38 * 2 ^ 63 - (∑ i ∈ range 38, D.k i : ℕ)) / 2 ^ 50 - 14592 := by
    have : ∑ i ∈ range 38, bd (D.k i) = ∑ s ∈ A.tiles, (mkN R D σ.symm f).f s :=
      sum_bij (fun i _ => Tt R σ.symm i) (fun i hi => cx.tile h15 hY (mem_range.mp hi)) (fun i hi j hj h => cx.Tt_inj (mem_range.mp hi) (mem_range.mp hj) h)
        (fun s hs => by obtain ⟨i, hi, h⟩ := cx.cover hs; exact ⟨i, mem_range.mpr hi, h⟩) (fun i hi => (hf i (mem_range.mp hi)).symm)
    rw [← this]
    unfold bd
    rw [sum_sub_distrib, ← sum_div, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    norm_num
  -- angles
  have An : ∑ v, (mkN R D σ.symm f).w v = (21 * D.m + (∑ i ∈ range 21, fld D.d i : ℕ)) / 2 ^ 20 := by
    have s : ∑ v : Label, (fld D.d v.val : ℝ) = ∑ i ∈ range 21, (fld D.d i : ℝ) := Fin.sum_univ_eq_sum_range (fun i => (fld D.d i : ℝ)) 21
    show ∑ v : Label, ((D.m : ℝ) / 2 ^ 20 + (fld D.d (σ.symm v).val : ℝ) / 2 ^ 20) = _
    rw [sum_add_distrib, Equiv.sum_comp σ.symm fun v : Label => (fld D.d v.val : ℝ) / 2 ^ 20, ← sum_div, ← sum_div, s]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Fs, An] at HB
  have W0 : (0 : ℝ) ≤ 21 * D.m + (∑ i ∈ range 21, fld D.d i : ℕ) := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have V := nval_real rfl val
  rw [← eD] at HB W0
  exact nfinal_real W0 (lt_trans Real.pi_lt_d20 (by norm_num)) V rfl HB (h07 Y hY).1
end T21.One
#print axioms T21.One.near_sound
