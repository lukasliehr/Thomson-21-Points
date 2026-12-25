import T21.CellBnd

/-! **Soundness of the steps of a leaf** (`T21/CellStepK.lean`), given the inequality of the table and the squares of the regions. -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd
open scoped RealInnerProductSpace

/-! ### The metric of a region -/

def mrow (M r : ℕ) : ℕ := Nat.land (Nat.shiftRight M (36 * (63 * r - r * (r - 1) / 2))) (mask (36 * (63 - r)))
/-- The metric of a region as a matrix. -/
def mzM (M r s : ℕ) : ℤ := if r ≤ s ∧ s < 63 then (slot 36 (mrow M r) (s - r) : ℤ) - 34359738368 else 0

theorem mzM_le (M r s : ℕ) : |mzM M r s| ≤ 34359738368 := by
  unfold mzM; split_ifs
  · have h : (slot 36 (mrow M r) (s - r) : ℤ) < 68719476736 := by exact_mod_cast slot_lt 36 _ _
    have h0 : (0 : ℤ) ≤ slot 36 (mrow M r) (s - r) := Int.natCast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · norm_num

theorem met_z (M : ℕ) : ev (mzM M) = metP M - metN := by
  have p : (metP M : ℤ) = ∑ r ∈ range 63, (∑ s ∈ range (63 - r), (slot 36 (mrow M r) s : ℤ) * pB s) * pB (65 * r) := by
    unfold metP
    rw [sm_eq]; push_cast
    refine sum_congr rfl fun r _ => ?_
    rw [frcN_eq, sl, sm_eq, show 2 ^ (Nat.mul 6110 r) = pB (65 * r) from pB_of (by change 6110 * r = _; ring)]
    push_cast
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [sl, show 2 ^ (Nat.mul 94 s) = pB s from pB_of rfl]; push_cast; rfl
  have n : (metN : ℤ) = ∑ r ∈ range 63, (∑ s ∈ range (63 - r), (34359738368 : ℤ) * pB s) * pB (65 * r) := by
    unfold metN
    rw [sm_eq]; push_cast
    refine sum_congr rfl fun r _ => ?_
    have o : ((ones 94 (63 - r) : ℕ) : ℤ) = ∑ s ∈ range (63 - r), (pB s : ℤ) := by
      rw [ones_eq _ _ (by norm_num), packSum]; push_cast
      exact sum_congr rfl fun s _ => by rw [one_mul, pB_z]
    rw [sl, nm, show 2 ^ (Nat.mul 6110 r) = pB (65 * r) from pB_of (by change 6110 * r = _; ring), ← mul_sum, ← o]
    push_cast; rfl
  rw [p, n, ← sum_sub_distrib]
  unfold ev
  rw [r64, sum_range_succ, sum_eq_zero (s := range (63 + 1)) (f := fun s => mzM M 63 s * _) fun s _ => by
    rw [mzM, if_neg (by omega), zero_mul], add_zero]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  rw [← sub_mul, ← sum_sub_distrib, sum_mul, sum_range_succ, show mzM M r 63 = 0 by rw [mzM, if_neg (by omega)], zero_mul, add_zero]
  have e : range 63 = range (r + (63 - r)) := by rw [Nat.add_sub_cancel' hr.le]
  rw [e, sum_range_add, sum_eq_zero fun s hs => by have := mem_range.mp hs; rw [mzM, if_neg (by omega), zero_mul], zero_add]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.mp hs
  rw [mzM, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, ← sub_mul, mul_assoc, ← Nat.cast_mul, ← pB_add, pB_z]
  exact congrArg (fun n => ((slot 36 (mrow M r) s : ℤ) - 34359738368) * 2 ^ n) (by ring)

/-! ### The hypotheses on the configuration and on a region -/

/-- What is known of every minimizer. -/
structure Stat (Y : Config) : Prop where
  n : ∀ i, ‖Y i‖ = 1
  s : stationary Y
  e : energy Y ≤ 1676416224 / 10 ^ 7
  c : ∀ i j, i < j → 63 / 100 ≤ ‖Y i - Y j‖

/-- **A region is sound**: at every admitted centre the remainder is below the metric. -/
def RegSound (R : Rg) : Prop := R.m ≤ 1024 ∧ ∀ (c q : ℕ) (Y : Config), Stat Y → InB c q Y → adm R c q = true → (∀ i < 21, nodeOk c i) →
  ∃ S : RegR, (∀ i j, i < j → S.Pair (rc c) Y i j) ∧ (∀ i, (∑ j, if i < j then S.τ i j else if j < i then S.τ j i else 0) + S.μ ≤ S.ν i ^ 2) ∧
    16 * S.μ = R.m ∧ (∀ i j, i < j → 3 / 5 ≤ ‖rc c i - rc c j‖) ∧ 2 ^ 68 * S.sq (Y - rc c) ≤ 16 * q * U (mzM R.M) (vv c Y)

theorem ev_congr {M N : ℕ → ℕ → ℤ} (h : ∀ r < 64, ∀ s < 64, M r s = N r s) : ev M = ev N :=
  sum_congr rfl fun r hr => sum_congr rfl fun s hs => by rw [h r (mem_range.mp hr) s (mem_range.mp hs)]

theorem diag_dgm (t : ℤ) (r s : ℕ) : ∑ i ∈ range 21, bk1 i i (fun a b => t * id3 a b) r s = dgm t r s := by
  unfold bk1 dgm id3
  by_cases h : r = s
  · subst h
    simp only [and_self, if_true, mul_one, true_and]
    rw [sum_ite_eq]
    by_cases q : r < 63
    · rw [if_pos (mem_range.mpr (by omega)), if_pos q]
    · rw [if_neg (by rw [mem_range]; omega), if_neg q]
  · rw [if_neg fun q => h q.1]
    refine sum_eq_zero fun i _ => ?_
    by_cases a : r / 3 = i ∧ s / 3 = i
    · rw [if_pos a]; dsimp only; rw [if_neg (by omega), mul_zero]
    · rw [if_neg a]

theorem nn_norm (c : ℕ) (i j : Fin 21) : ((nn c i j : ℕ) : ℝ) = 2 ^ 40 * ‖rc c j - rc c i‖ ^ 2 := by
  have h : ((nn c i j : ℤ) : ℝ) = _ := congrArg (fun z : ℤ => (z : ℝ)) (nn_eq c i j)
  rw [Int.cast_natCast] at h
  rw [h, nq3]
  simp only [PiLp.sub_apply, rc0, rc1, rc2]
  push_cast; ring

theorem smul_mz {t : ℤ} (h : 0 ≤ t) (M r s : ℕ) : |-t * mzM M r s| ≤ t * 34359738368 := by
  rw [abs_mul, abs_neg, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (mzM_le _ _ _) h

theorem four_le {x y z w a b c d : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c) (hw : |w| ≤ d) : |x + (y + z) + w| ≤ a + b + c + d := by
  have := (abs_add_le (x + (y + z)) w).trans (add_le_add_left ((abs_add_le x (y + z)).trans (add_le_add_right (abs_add_le y z) _)) _)
  linarith

theorem main_fac {R : Rg} {c q : ℕ} {Y : Config} (S : Stat Y) (hB : InB c q Y) (ha : adm R c q = true) (hR : RegSound R)
    {F : ℕ → ℕ → ℕ → ℕ → Bool} (h : asm (67108864 * R.m) c F = true) : ∃ cu ce tp tn, F cu ce tp tn = true ∧
      ∀ kp kn : ℕ, kp = 12884901888 * cu → kn = 3 * ce / 1024 + 1 + (2431995429141048490534724016 + 22548578304 * R.m) →
        kp ≤ kn + 1208925819614629174706176 → kn ≤ kp + 1208925819614629174706176 →
        Fac (vv c Y) (tp + kp * pB 4095 + 16 * q * metN) (tn + kn * pB 4095 + (5629499534213120 * gN + 16 * q * metP R.M))
          (4835703278458516698824704 + 16 * q * 34359738368) := by
  obtain ⟨cu, ce, tp, tn, h1, h2, h3, h4, h5, h6⟩ := asm_sound c h
  refine ⟨cu, ce, tp, tn, h1, fun kp kn ep en l1 l2 => ?_⟩
  obtain ⟨m0, hR⟩ := hR
  obtain ⟨T, a1, a2, a3, a4, a5⟩ := hR c q Y S hB ha h2
  have hK : (((kp : ℤ) - kn : ℤ) : ℝ) ≤ 12 * Cu c * 2 ^ 30 - 3 * Ce c / 2 ^ 10 - 12 * (1676416224 / 10 ^ 7) * 2 ^ 80 - 210 * 2 ^ 44 - 21 * 2 ^ 30 * R.m := by
    have cu' : (cu : ℝ) = Cu c := by rw [h4]; rfl
    have ce' : (ce : ℝ) = Ce c := by rw [h5]; rfl
    have d : 3 * ce ≤ (3 * ce / 1024 + 1) * 1024 := by omega
    rw [← cu', ← ce', ep, en]
    generalize 3 * ce / 1024 = x at d ⊢
    have d : (3 : ℝ) * ce ≤ ((x : ℝ) + 1) * 1024 := by exact_mod_cast d
    push_cast
    norm_num
    linarith
  have h3' : ∀ i < 21, ∀ j < i, tst c i j := h3
  have main := center_main h2 h3 T S.n S.s S.e (fun i j h => le_trans (by norm_num) (S.c i j h)) a4 a1 a2 a3 hK
  refine ⟨fun r s => cM (C := c) R.m ((kp : ℤ) - kn) r s + -(16 * q : ℤ) * mzM R.M r s, ?_, fun r _ s _ => ?_, ?_⟩
  · rw [ev_add, ev_smul, met_z]
    have e : ev (cM (C := c) R.m ((kp : ℤ) - kn)) = ev (mct c (2 ^ 26 * R.m)) + (-(20 * 2 ^ 48) * gN + ((kp : ℤ) - kn) * pB 4095) := by
      rw [show cM (C := c) R.m ((kp : ℤ) - kn) = fun r s => mct c (2 ^ 26 * R.m) r s +
        (∑ i ∈ range 21, bk1 i i (fun a b => -(20 * 2 ^ 48) * id3 a b) r s + cor ((kp : ℤ) - kn) r s) from rfl, ev_add, ev_add, ev_cor',
        ev_congr fun r _ s _ => diag_dgm (-(20 * 2 ^ 48)) r s, ev_dgm, ← gN_z]
    rw [e, show 2 ^ 26 * R.m = 67108864 * R.m by norm_num, ← h6]
    push_cast; ring
  · have b1 : |mct c (2 ^ 26 * R.m) r s| ≤ 636 * 2 ^ 72 := by
      have m1 : 2 ^ 26 * R.m ≤ 2 ^ 36 := by omega
      have hs : ∀ i < 21, ∀ j < i, ∃ s : ℝ, 3 / 5 ≤ s ∧ ((nn c i j : ℕ) : ℝ) = 2 ^ 40 * s ^ 2 := fun i hi j hj =>
        ⟨_, a4 ⟨j, hj.trans hi⟩ ⟨i, hi⟩ (Fin.lt_def.mpr hj), nn_norm c ⟨i, hi⟩ ⟨j, hj.trans hi⟩⟩
      have this := mct_le (C := c) m1 h2 h3' hs r s
      exact_mod_cast this
    have b2 := dgm_le (-(20 * 2 ^ 48)) r s
    have b3 := cor_abs ((kp : ℤ) - kn) r s
    have b4 : |(kp : ℤ) - kn| ≤ 1208925819614629174706176 := by rw [abs_le]; constructor <;> omega
    have q0 : (0 : ℤ) ≤ 16 * (q : ℤ) := mul_nonneg (by norm_num) (Int.natCast_nonneg _)
    have b5 := smul_mz q0 R.M r s
    unfold cM
    dsimp only
    rw [diag_dgm]
    refine (four_le b1 b2 (b3.trans b4) b5).trans ?_
    rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 20 * 2 ^ 48)]
    push_cast
    refine add_le_add_left ?_ _
    norm_num
  · rw [U_add, U_smul]
    have : U (cM (C := c) R.m ((kp : ℤ) - kn)) (vv c Y) ≤ 2 ^ 68 * T.sq (Y - rc c) := main
    push_cast
    linarith

/-! ### The table -/

/-- The sum of the squares of functionals. -/
noncomputable def sqR (l : List ℕ) (f : ℕ → ℝ) : ℝ := (l.map fun s => (∑ r ∈ range 63, (kz s r : ℝ) * f r) ^ 2).sum
def sqM (l : List ℕ) (r t : ℕ) : ℤ := (l.map fun s => opr (kz s) r t).sum

/-- The inequality of the table. -/
def TabIn (T : Tbl) (l : List ℕ) (Y : Config) : Prop :=
  (T.lam : ℝ) / 2 ^ 20 * ∑ r ∈ range 63, (yc Y r - kz T.c r / 2 ^ 20) ^ 2 + ∑ r ∈ range 63, kz T.f r / 2 ^ 20 * (yc Y r - kz T.c r / 2 ^ 20) ≤
    T.pen / 2 ^ 60 * sqR (l.take 3) (fun r => yc Y r - kz T.c r / 2 ^ 20) + ((T.K : ℝ) - T.k) / 2 ^ 40
theorem sq_eq (f : Sl → ℕ) : ∀ (n : ℕ) (l : List ℕ), sq f n (l.map slOf) = ((l.take n).map fun s => f (slOf s)).sum
  | 0, l => by simp only [List.take_zero, List.map_nil, List.sum_nil]; rfl
  | n + 1, [] => rfl
  | n + 1, s :: l => by
    have e : sq f (n + 1) ((s :: l).map slOf) = f (slOf s) + sq f n (l.map slOf) := rfl
    rw [e, sq_eq f n l]; simp

theorem ev_sqM : ∀ l : List ℕ, ev (sqM l) = ((l.map fun s => (slOf s).p).sum : ℕ) - ((l.map fun s => (slOf s).n).sum : ℕ)
  | [] => by simp [sqM, ev]
  | s :: l => by
    have e : sqM (s :: l) = fun r t => opr (kz s) r t + sqM l r t := by funext r t; simp [sqM]
    rw [e, ev_add, sl_opr, ev_sqM l]; simp only [List.map_cons, List.sum_cons]; push_cast; ring
theorem U_sqM (v : ℕ → ℝ) : ∀ l : List ℕ, U (sqM l) v = sqR l v
  | [] => by simp [sqM, U, sqR]
  | s :: l => by
    have e : sqM (s :: l) = fun r t => opr (kz s) r t + sqM l r t := by funext r t; simp [sqM]
    rw [e, U_add, U_opr, U_sqM v l]; simp [sqR]
theorem sqM_le (r t : ℕ) : ∀ l : List ℕ, |sqM l r t| ≤ l.length * 4398046511104
  | [] => by simp [sqM]
  | s :: l => by
    have e : sqM (s :: l) r t = opr (kz s) r t + sqM l r t := by simp [sqM]
    rw [e, List.length_cons]
    have := opr_le (a := kz s) (b := 2097152) (by norm_num) (kz_le s) r t
    refine (abs_add_le _ _).trans ?_
    have := sqM_le r t l
    push_cast; linarith

theorem col_smul (z : ℤ) (C : ℕ) : ∑ r ∈ range 63, z * kz C r * (pB (64 * r) : ℤ) = z * (colN C - 2097152 * colN (ones 22 63)) := by
  rw [← col_k, mul_sum]; exact sum_congr rfl fun r _ => by ring

theorem tab_fac {T : Tbl} {l : List ℕ} {Y : Config} (h : TabIn T l Y) (h1 : T.lam ≤ 1048576) (h2 : T.pen ≤ 1048576) (h3 : T.K ≤ 1099511627776)
    (h4 : T.k ≤ 1099511627776) :
    Fac (vv T.c Y) (T.lam * 1099511627776 * gN + T.pen * sq Sl.n 3 (l.map slOf) + (T.k * (17179869184 * pB 4095) + colN T.f * (70368744177664 * pB 63)))
      (T.K * (17179869184 * pB 4095) + T.pen * sq Sl.p 3 (l.map slOf) + 147573952589676412928 * cN1) 37778931862957161709568 := by
  refine ⟨fun r s => dgm (T.lam * 1099511627776) r s + (-(T.pen : ℤ) * sqM (l.take 3) r s + (brd (fun r => 70368744177664 * kz T.f r) r s +
    cor (((T.k : ℤ) - T.K) * 17179869184) r s)), ?_, fun r _ s _ => ?_, ?_⟩
  · rw [ev_add, ev_add, ev_add, ev_smul, ev_dgm, ev_cor', ev_brd, col_smul, ev_sqM, ← gN_z, sq_eq, sq_eq, cN1]; push_cast; ring
  · have h1 : (T.lam : ℤ) ≤ 1048576 := by exact_mod_cast h1
    have h2 : (T.pen : ℤ) ≤ 1048576 := by exact_mod_cast h2
    have h3 : (T.K : ℤ) ≤ 1099511627776 := by exact_mod_cast h3
    have h4 : (T.k : ℤ) ≤ 1099511627776 := by exact_mod_cast h4
    have h3' : (0 : ℤ) ≤ T.K := Int.natCast_nonneg _
    have h4' : (0 : ℤ) ≤ T.k := Int.natCast_nonneg _
    have a := dgm_le (T.lam * 1099511627776) r s
    have b := sqM_le r s (l.take 3)
    have b' : ((l.take 3).length : ℤ) ≤ 3 := by exact_mod_cast List.length_take_le 3 l
    have c := cor_abs (((T.k : ℤ) - T.K) * 17179869184) r s
    have f := brd_le (l := fun r => 70368744177664 * kz T.f r) (b := 70368744177664 * 2097152) (by norm_num) (fun r => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (kz_le T.f r) (by norm_num)) r s
    have a' : |(T.lam : ℤ) * 1099511627776| ≤ 1048576 * 1099511627776 := by
      rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (by norm_num))]; exact mul_le_mul_of_nonneg_right h1 (by norm_num)
    have c' : |((T.k : ℤ) - T.K) * 17179869184| ≤ 1099511627776 * 17179869184 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
    have d : |-(T.pen : ℤ) * sqM (l.take 3) r s| ≤ 1048576 * (3 * 4398046511104) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul h2 (b.trans (mul_le_mul_of_nonneg_right b' (by norm_num))) (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add_right ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _).trans ?_)
    push_cast; linarith
  · rw [U_add, U_add, U_add, U_smul, U_dgm, U_sqM, U_cor2, U_brd, vv63, sum_vv fun _ x => x ^ 2,
      sum_vv fun r x => ((70368744177664 * kz T.f r : ℤ) : ℝ) * x]
    have e : sqR (l.take 3) (vv T.c Y) = sqR (l.take 3) fun r => yc Y r - kz T.c r / 2 ^ 20 := by
      unfold sqR; exact congrArg List.sum (List.map_congr_left fun s _ => by rw [sum_vv fun r x => (kz s r : ℝ) * x])
    have m : ∑ r ∈ range 63, ((70368744177664 * kz T.f r : ℤ) : ℝ) * (yc Y r - kz T.c r / 2 ^ 20) =
        73786976294838206464 * ∑ r ∈ range 63, kz T.f r / 2 ^ 20 * (yc Y r - kz T.c r / 2 ^ 20) := by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by push_cast; ring
    rw [e, m]
    unfold TabIn at h
    generalize ∑ r ∈ range 63, (yc Y r - (kz T.c r : ℝ) / 2 ^ 20) ^ 2 = x at *
    generalize ∑ r ∈ range 63, (kz T.f r : ℝ) / 2 ^ 20 * (yc Y r - kz T.c r / 2 ^ 20) = z at *
    generalize sqR (l.take 3) (fun r => yc Y r - (kz T.c r : ℝ) / 2 ^ 20) = y at *
    have h := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    have e1 : (2 : ℝ) ^ 60 * (T.lam / 2 ^ 20 * x + z) = T.lam * 1099511627776 * x + 1152921504606846976 * z := by ring
    have e2 : (2 : ℝ) ^ 60 * (T.pen / 2 ^ 60 * y + ((T.K : ℝ) - T.k) / 2 ^ 40) = T.pen * y + (T.K - T.k) * 1048576 := by ring
    rw [e1, e2] at h
    push_cast
    have e3 : ((T.k : ℝ) - T.K) * 17179869184 * (1 / 2 ^ 7) ^ 2 = -((T.K - T.k) * 1048576) := by ring
    have e4 : 2 * (1 / 2 ^ 7 : ℝ) * (73786976294838206464 * z) = 1152921504606846976 * z := by ring
    rw [e3, e4]
    linarith
end T21.Ref.Cell
