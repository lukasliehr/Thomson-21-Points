import T21.CellRegSK
import T21.CellStep2

/-! **A region is sound** if its scalar part passes the test (`T21/CellRegSK.lean`) and its squares are below the metric. -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd
open scoped RealInnerProductSpace

/-! ### Coordinates -/

theorem sum3n (f : ℕ → ℝ) (n : ℕ) : ∑ r ∈ range (3 * n), f r = ∑ i ∈ range n, (f (3 * i) + f (3 * i + 1) + f (3 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

theorem ball_norm (c : ℕ) (Y : Config) : ∑ r ∈ range 63, (yc Y r - kz c r / 2 ^ 20) ^ 2 = ∑ i, ‖(Y - rc c) i‖ ^ 2 := by
  rw [← sum_vv (c := c) (Y := Y) fun _ x => x ^ 2, show (63 : ℕ) = 3 * 21 from rfl, sum3n, ← sum21]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have a := vec_dm (d := co (Y - rc c)) (k := 1 / 2 ^ 7) hi (show 0 < 3 by norm_num)
  have b := vec_dm (d := co (Y - rc c)) (k := 1 / 2 ^ 7) hi (show 1 < 3 by norm_num)
  have d := vec_dm (d := co (Y - rc c)) (k := 1 / 2 ^ 7) hi (show 2 < 3 by norm_num)
  rw [add_zero] at a
  unfold vv
  rw [a, b, d, nq3, cof0, cof1, cof2]

/-- A difference of two sums of products is the square of a distance. -/
theorem sub_eq_int {p n : ℕ} {z : ℤ} (h : (p : ℤ) - n = z) (hz : 0 ≤ z) : ((p - n : ℕ) : ℤ) = z := by omega

theorem df_eq (a b : ℕ) : (df a b : ℤ) = ((a : ℤ) - b) ^ 2 := by
  have h : ((a - b + (b - a) : ℕ) : ℤ) = |(a : ℤ) - b| := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  unfold df
  rw [frcN_eq, na, ns, ns, nm, Nat.cast_mul, h, ← pow_two, sq_abs]

theorem gg_eq (g i j : ℕ) : (gg g i j : ℤ) = (zz g i 0 - zz g j 0) ^ 2 + (zz g i 1 - zz g j 1) ^ 2 + (zz g i 2 - zz g j 2) ^ 2 := by
  unfold gg zz kk
  simp only [na, nm, add_zero]
  push_cast
  rw [df_eq, df_eq, df_eq]; ring

theorem gg_norm (g : ℕ) (i j : Fin 21) : (gg g i j : ℝ) = 2 ^ 40 * ‖rc g j - rc g i‖ ^ 2 := by
  have h : ((gg g i j : ℤ) : ℝ) = _ := congrArg (fun z : ℤ => (z : ℝ)) (gg_eq g i j)
  rw [Int.cast_natCast] at h
  rw [h, nq3]
  simp only [PiLp.sub_apply, rc0, rc1, rc2]
  push_cast; ring

/-- The admission of a pair. -/
theorem adm1_sound {R : Rg} {c : ℕ} {i j : Fin 21} (h : adm1 R c i j = true) :
    ∃ I : ℕ, (I : ℝ) = 2 ^ 40 * ⟪rc R.g j - rc R.g i, rc c j - rc c i⟫ ∧ slot 44 R.s1 ((i : ℕ) * (i - 1) / 2 + j) ≤ gg c i j ∧
      gg c i j ≤ slot 44 R.s2 ((i : ℕ) * (i - 1) / 2 + j) ∧ slot 44 R.kg ((i : ℕ) * (i - 1) / 2 + j) * gg c i j ≤ I * I := by
  unfold adm1 at h
  simp only [frcN_eq] at h
  have h1 := bt h
  have h2 := bt h1.1
  have h3 := bt h1.2
  have a1 := Nat.le_of_ble_eq_true h2.1
  have a2 := Nat.le_of_ble_eq_true h2.2
  have a3 := Nat.le_of_ble_eq_true h3.1
  have a4 := Nat.le_of_ble_eq_true h3.2
  simp only [na, nm, ns] at a1 a2 a3 a4
  set x := slot 22 c (3 * i)
  set y := slot 22 c (3 * i + 1)
  set z := slot 22 c (3 * i + 2)
  set x' := slot 22 c (3 * j)
  set y' := slot 22 c (3 * j + 1)
  set z' := slot 22 c (3 * j + 2)
  set u := slot 22 R.g (3 * i)
  set v := slot 22 R.g (3 * i + 1)
  set w := slot 22 R.g (3 * i + 2)
  set u' := slot 22 R.g (3 * j)
  set v' := slot 22 R.g (3 * j + 1)
  set w' := slot 22 R.g (3 * j + 2)
  have e : x * x + x' * x' + (y * y + y' * y' + (z * z + z' * z')) - 2 * (x * x' + (y * y' + z * z')) = gg c i j := by
    have a : ((x * x + x' * x' + (y * y + y' * y' + (z * z + z' * z')) - 2 * (x * x' + (y * y' + z * z')) : ℕ) : ℤ) =
        ((x : ℤ) - x') ^ 2 + ((y : ℤ) - y') ^ 2 + ((z : ℤ) - z') ^ 2 := sub_eq_int (by push_cast; ring) (by positivity)
    have b := gg_eq c i j
    have e0 : zz c i 0 - zz c j 0 = (x : ℤ) - x' := by unfold zz kk; rw [add_zero, add_zero]; ring
    have e1 : zz c i 1 - zz c j 1 = (y : ℤ) - y' := by unfold zz kk; ring
    have e2 : zz c i 2 - zz c j 2 = (z : ℤ) - z' := by unfold zz kk; ring
    rw [e0, e1, e2, ← a] at b
    exact_mod_cast b.symm
  rw [e] at a1 a2 a4
  refine ⟨_, ?_, a1, a2, a4⟩
  rw [Nat.cast_sub a3, in3]
  simp only [PiLp.sub_apply, rc0, rc1, rc2]
  unfold zz kk
  rw [add_zero, add_zero]
  push_cast
  ring

/-! ### The region -/

/-- The region in real numbers. -/
noncomputable def rgR (R : Rg) (l a b nu : ℕ) (C : Cs) : RegR where
  g := rc R.g
  c0 := fun i j => (slot 40 C.c (ix i j) : ℝ) / 2 ^ 32
  s1 := fun i j => (slot 40 C.s1 (ix i j) : ℝ) / 2 ^ 32
  s2 := fun i j => (slot 40 C.s2 (ix i j) : ℝ) / 2 ^ 32
  E := (C.E : ℝ) / 2 ^ 32
  A := fun i j => (slot 40 a (ix i j) : ℝ) / 2 ^ 32
  B := fun i j => (slot 40 b (ix i j) : ℝ) / 2 ^ 32
  l := fun i j => (slot 48 l (ix i j) : ℝ) / 2 ^ 40
  τ := fun i j => (slot 40 C.t (ix i j) : ℝ) / 2 ^ 32
  μ := (R.m : ℝ) / 16
  ν := fun i => (slot 40 nu i : ℝ) / 2 ^ 32

/-- The test of a class. -/
def ClsOk (K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Prop := ∀ c s1 s2 E t a b : ℕ, K c s1 s2 E t a b = true →
  ClassLam ((c : ℝ) / 2 ^ 32) ((s1 : ℝ) / 2 ^ 32) ((s2 : ℝ) / 2 ^ 32) ((E : ℝ) / 2 ^ 32) ((t : ℝ) / 2 ^ 32) ((a : ℝ) / 2 ^ 112) ((b : ℝ) / 2 ^ 112)

/-- The squares of a region are below its metric. -/
def SqOk (R : Rg) (l a b nu : ℕ) (C : Cs) : Prop := ∀ (d : Config) (k : ℝ),
  2 ^ 68 * (rgR R l a b nu C).sq d ≤ 16 * (2 ^ 40 * ∑ i, ‖d i‖ ^ 2) * U (mzM R.M) (vec (co d) k)

theorem le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

variable {K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {R : Rg} {l a b nu : ℕ} {C : Cs}

theorem pr_sound (hK : ClsOk K) {c q : ℕ} {Y : Config} (S : Stat Y) (hB : InB c q Y) (hq : q ≤ R.q) (hE : R.q * 2 ^ 25 ≤ C.E * C.E)
    {i j : Fin 21} (hij : i < j) (ha : adm1 R c j i = true) (h : prK K R l a b C j i = true) :
    (rgR R l a b nu C).Pair (rc c) Y i j ∧ 3 / 5 ≤ ‖rc c i - rc c j‖ := by
  obtain ⟨I, eI, b1, b2, b3⟩ := adm1_sound ha
  unfold prK at h
  simp only [frcN_eq] at h
  have h1 := bt h
  have h2 := bt h1.1
  have h3 := bt h2.1
  have h4 := bt h2.2
  have h5 := bt h4.1
  have t1 := Nat.le_of_ble_eq_true h3.1
  have t2 := Nat.le_of_ble_eq_true h3.2
  have t3 := Nat.le_of_ble_eq_true h5.1
  have t4 := Nat.le_of_ble_eq_true h5.2
  have t5 := Nat.le_of_ble_eq_true h4.2
  have cl := hK _ _ _ _ _ _ _ h1.2
  simp only [na, nm, sl] at t1 t3 t4 t5 cl
  have t1 : 395824186000 ≤ slot 44 R.s1 ((j : ℕ) * (j - 1) / 2 + i) := t1
  have t3 : slot 40 C.s1 (ix i j) * slot 40 C.s1 (ix i j) ≤ slot 44 R.s1 ((j : ℕ) * (j - 1) / 2 + i) * 2 ^ 24 := t3
  have t4 : slot 44 R.s2 ((j : ℕ) * (j - 1) / 2 + i) * 2 ^ 24 ≤ slot 40 C.s2 (ix i j) * slot 40 C.s2 (ix i j) := t4
  have t5 : slot 40 C.c (ix i j) * slot 40 C.c (ix i j) * gg R.g j i ≤ slot 44 R.kg ((j : ℕ) * (j - 1) / 2 + i) * 2 ^ 64 := t5
  have eG := gg_norm R.g j i
  have eN := gg_norm c j i
  generalize slot 44 R.s1 ((j : ℕ) * (j - 1) / 2 + i) = S1 at *
  generalize slot 44 R.s2 ((j : ℕ) * (j - 1) / 2 + i) = S2 at *
  generalize slot 44 R.kg ((j : ℕ) * (j - 1) / 2 + i) = kg at *
  have eG' := eG
  generalize gg R.g j i = G at *
  generalize gg c j i = N at *
  have n0 : 0 ≤ ‖rc c i - rc c j‖ := norm_nonneg _
  have g0 : 0 ≤ ‖rc R.g i - rc R.g j‖ := norm_nonneg _
  have r1 : (395824186000 : ℝ) ≤ S1 := by exact_mod_cast t1
  have r2 : (1 : ℝ) ≤ G := by exact_mod_cast t2
  have r3 : (S1 : ℝ) ≤ N := by exact_mod_cast b1
  have r4 : (N : ℝ) ≤ S2 := by exact_mod_cast b2
  have x35 : 3 / 5 ≤ ‖rc c i - rc c j‖ := le_of_sq n0 (by linarith)
  have x0 : 0 < ‖rc c i - rc c j‖ := by linarith
  have gp : 0 < ‖rc R.g i - rc R.g j‖ := by
    rcases g0.lt_or_eq with h | h
    · exact h
    · have : (G : ℝ) = 0 := by rw [eG, ← h]; ring
      linarith
  refine ⟨⟨?_, norm_pos_iff.mp gp, norm_pos_iff.mp x0, fun z => ?_, ?_, ?_, ?_, ?_, S.c i j hij, ?_⟩, x35⟩
  · have e1 : (rgR R l a b nu C).l i j * ‖(rgR R l a b nu C).g i - (rgR R l a b nu C).g j‖ ^ 2 * (rgR R l a b nu C).A i j =
        ((slot 48 l (ix i j) * G * slot 40 a (ix i j) : ℕ) : ℝ) / 2 ^ 112 := by
      simp only [rgR]; push_cast; rw [eG]; ring
    have e2 : (rgR R l a b nu C).l i j * ‖(rgR R l a b nu C).g i - (rgR R l a b nu C).g j‖ ^ 2 * (rgR R l a b nu C).B i j =
        ((slot 48 l (ix i j) * G * slot 40 b (ix i j) : ℕ) : ℝ) / 2 ^ 112 := by
      simp only [rgR]; push_cast; rw [eG]; ring
    rw [e1, e2]
    exact cl
  · have := S.c i j hij
    rw [z, norm_zero] at this; norm_num at this
  · have hI : ⟪rc R.g i - rc R.g j, rc c i - rc c j⟫ = (I : ℝ) / 2 ^ 40 := by rw [eI]; ring
    change (slot 40 C.c (ix i j) : ℝ) / 2 ^ 32 * (‖rc R.g i - rc R.g j‖ * ‖rc c i - rc c j‖) ≤ ⟪rc R.g i - rc R.g j, rc c i - rc c j⟫
    rw [hI]
    refine le_of_sq (by positivity) ?_
    have t5 : (slot 40 C.c (ix i j) : ℝ) * slot 40 C.c (ix i j) * G ≤ kg * 2 ^ 64 := by exact_mod_cast t5
    have b3 : (kg : ℝ) * N ≤ I * I := by exact_mod_cast b3
    generalize (slot 40 C.c (ix i j) : ℝ) = c0 at *
    have e : (c0 / 2 ^ 32 * (‖rc R.g i - rc R.g j‖ * ‖rc c i - rc c j‖)) ^ 2 = c0 * c0 * G * N / 2 ^ 144 := by rw [eG, eN]; ring
    rw [e]
    have m := mul_le_mul_of_nonneg_right t5 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have m2 : c0 * c0 * G * N / 2 ^ 144 ≤ 2 ^ 64 * (I * I) / 2 ^ 144 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine m2.trans (le_of_eq ?_)
    ring
  · refine le_of_sq n0 ?_
    have t3 : (slot 40 C.s1 (ix i j) : ℝ) * slot 40 C.s1 (ix i j) ≤ S1 * 2 ^ 24 := by exact_mod_cast t3
    change ((slot 40 C.s1 (ix i j) : ℝ) / 2 ^ 32) ^ 2 ≤ _
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  · refine le_of_sq (div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_
    have t4 : (S2 : ℝ) * 2 ^ 24 ≤ slot 40 C.s2 (ix i j) * slot 40 C.s2 (ix i j) := by exact_mod_cast t4
    change _ ≤ ((slot 40 C.s2 (ix i j) : ℝ) / 2 ^ 32) ^ 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  · refine le_of_sq (div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_
    have hE : (R.q : ℝ) * 2 ^ 25 ≤ C.E * C.E := by exact_mod_cast hE
    have hq : (q : ℝ) ≤ R.q := by exact_mod_cast hq
    unfold InB at hB
    rw [ball_norm, le_div_iff₀ (by positivity)] at hB
    have s2 : ‖(Y - rc c) i‖ ^ 2 + ‖(Y - rc c) j‖ ^ 2 ≤ ∑ i, ‖(Y - rc c) i‖ ^ 2 :=
      add_le_sum (f := fun i => ‖(Y - rc c) i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i) (mem_univ j) hij.ne
    have p := parallelogram_law_with_norm ℝ ((Y - rc c) i) ((Y - rc c) j)
    have p' := mul_self_nonneg ‖(Y - rc c) i + (Y - rc c) j‖
    change _ ≤ ((C.E : ℝ) / 2 ^ 32) ^ 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  · exact div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem sum_nat21 (f : ℕ → ℕ) : ((sm f 21 : ℕ) : ℝ) = ∑ j : Fin 21, (f j : ℝ) := by
  rw [sm_eq, Fin.sum_univ_eq_sum_range (fun j => (f j : ℝ)) 21]; push_cast; rfl

/-- The charge of the point `i` from `j`. -/
noncomputable def chg (C : Cs) (i j : ℕ) : ℕ := cond (Nat.ble i j) (cond (Nat.ble j i) 0 (slot 40 C.t (ix i j))) (slot 40 C.t (ix j i))

theorem nd_sound {i : Fin 21} (h : ndK R nu C i = true) :
    (∑ j, if i < j then (rgR R l a b nu C).τ i j else if j < i then (rgR R l a b nu C).τ j i else 0) + (rgR R l a b nu C).μ ≤ (rgR R l a b nu C).ν i ^ 2 := by
  have h := Nat.le_of_ble_eq_true h
  rw [na, nm, sl, sl] at h
  have h : sm (chg C i) 21 * 2 ^ 32 + R.m * 2 ^ 60 ≤ slot 40 nu i * slot 40 nu i := h
  have h : ((sm (chg C i) 21 : ℕ) : ℝ) * 2 ^ 32 + R.m * 2 ^ 60 ≤ slot 40 nu i * slot 40 nu i := by exact_mod_cast h
  rw [sum_nat21] at h
  have e : (∑ j, if i < j then (rgR R l a b nu C).τ i j else if j < i then (rgR R l a b nu C).τ j i else 0) =
      (∑ j : Fin 21, (chg C i j : ℝ)) / 2 ^ 32 := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold chg
    rcases lt_trichotomy i j with q | q | q
    · have q' := Fin.lt_def.mp q
      have x : Nat.ble i j = true := Nat.ble_eq_true_of_le q'.le
      have y : Nat.ble j i = false := by rw [← Bool.not_eq_true]; exact fun z => absurd (Nat.le_of_ble_eq_true z) (by omega)
      rw [if_pos q, x, y]; rfl
    · subst q
      rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), Nat.ble_eq_true_of_le le_rfl]; simp
    · have q' := Fin.lt_def.mp q
      have y : Nat.ble i j = false := by rw [← Bool.not_eq_true]; exact fun z => absurd (Nat.le_of_ble_eq_true z) (by omega)
      rw [if_neg q.not_gt, if_pos q, y]; rfl
  rw [e]
  change _ + (R.m : ℝ) / 16 ≤ ((slot 40 nu i : ℝ) / 2 ^ 32) ^ 2
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e2 : ∀ x : ℝ, (x / 2 ^ 32 + (R.m : ℝ) / 16) * (2 ^ 32) ^ 2 = x * 2 ^ 32 + R.m * 2 ^ 60 := fun x => by ring
  rw [e2, pow_two]
  exact h

/-- **A region is sound.** -/
theorem reg_sound (hK : ClsOk K) (hQ : SqOk R l a b nu C) (h : rgK K R l a b nu C = true) : RegSound R := by
  have h1 := bt h
  have h2 := bt h1.1
  have h3 := bt h1.2
  have hE := Nat.le_of_ble_eq_true h2.2
  rw [nm, sl] at hE
  refine ⟨Nat.le_of_ble_eq_true h2.1, fun c q Y S hB ha _ => ⟨rgR R l a b nu C, fun i j hij => ?_, fun i => ?_, ?_, fun i j hij => ?_, ?_⟩⟩
  · have ha := bt ha
    exact (pr_sound hK S hB (Nat.le_of_ble_eq_true ha.1) hE hij (al_sound (al_sound ha.2 j.isLt) (Fin.lt_def.mp hij))
      (al_sound (al_sound h3.2 j.isLt) (Fin.lt_def.mp hij))).1
  · exact nd_sound (al_sound h3.1 i.isLt)
  · change 16 * ((R.m : ℝ) / 16) = R.m; ring
  · have ha := bt ha
    exact (pr_sound (nu := nu) hK S hB (Nat.le_of_ble_eq_true ha.1) hE hij (al_sound (al_sound ha.2 j.isLt) (Fin.lt_def.mp hij))
      (al_sound (al_sound h3.2 j.isLt) (Fin.lt_def.mp hij))).2
  · have t := hQ (Y - rc c) (1 / 2 ^ 7)
    change _ ≤ 16 * (q : ℝ) * U (mzM R.M) (vec (co (Y - rc c)) (1 / 2 ^ 7))
    have s0 : 0 ≤ (rgR R l a b nu C).sq (Y - rc c) := by unfold RegR.sq pairSum; positivity
    unfold InB at hB
    rw [ball_norm, le_div_iff₀ (by positivity)] at hB
    have n0 : 0 ≤ ∑ i, ‖(Y - rc c) i‖ ^ 2 := by positivity
    rcases n0.lt_or_eq with p | p
    · generalize U (mzM R.M) (vec (co (Y - rc c)) (1 / 2 ^ 7)) = u at *
      generalize ∑ i, ‖(Y - rc c) i‖ ^ 2 = n at *
      generalize (rgR R l a b nu C).sq (Y - rc c) = s at *
      have u0 : 0 ≤ u := by
        by_contra w
        have : 16 * (2 ^ 40 * n) * u < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp w)
        have : 0 ≤ 2 ^ 68 * s := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right hB u0
      linarith
    · have z : Y - rc c = 0 := by
        funext i
        have := (sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp p.symm i (mem_univ i)
        exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
      rw [z] at t ⊢
      have u0 : U (mzM R.M) (vec (co 0) (1 / 2 ^ 7)) = 0 := by
        refine sum_eq_zero fun r _ => sum_eq_zero fun s _ => ?_
        by_cases hr : r < 63
        · rw [show vec (co 0) (1 / 2 ^ 7) r = 0 by rw [vec, if_pos hr]; rfl]; ring
        · rw [mzM, if_neg (by omega)]; push_cast; ring
      rw [u0] at t ⊢
      linarith

theorem ball_zero {c : ℕ} {Y : Config} (hB : InB c 0 Y) (i : Fin 21) : Y i = rc c i := by
  unfold InB at hB
  rw [ball_norm, Nat.cast_zero, zero_div] at hB
  have h : ‖(Y - rc c) i‖ ^ 2 ≤ ∑ i, ‖(Y - rc c) i‖ ^ 2 := single_le_sum (f := fun i => ‖(Y - rc c) i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)
  have h0 : ‖(Y - rc c) i‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (h.trans hB) (by positivity))
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem slot_zero (x k : ℕ) : slot x 0 k = 0 := by simp [slot_eq]

theorem reg_zero : RegSound ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨Nat.zero_le _, fun c q Y S hB ha _ => ?_⟩
  exfalso
  have ha := bt ha
  have q0 : q = 0 := Nat.le_zero.mp (Nat.le_of_ble_eq_true ha.1)
  subst q0
  have h01 : (0 : Fin 21) < 1 := by decide
  obtain ⟨I, -, -, b, -⟩ := adm1_sound (i := 1) (j := 0) (al_sound (al_sound ha.2 (1 : Fin 21).isLt) (Fin.lt_def.mp h01))
  rw [slot_zero] at b
  have n := gg_norm c 1 0
  rw [Nat.le_zero.mp b, Nat.cast_zero] at n
  have s := S.c 0 1 h01
  rw [ball_zero hB, ball_zero hB] at s
  nlinarith

theorem rgs_sound : ∀ l : List (ℕ × Rg), (∀ p ∈ l, RegSound p.2) → ∀ r, RegSound (rgs l r)
  | [], _, _ => reg_zero
  | p :: l, h, r => by
    have e : rgs (p :: l) r = cond (Nat.beq r p.1) p.2 (rgs l r) := rfl
    rw [e]
    cases Nat.beq r p.1
    · exact rgs_sound l (fun p hp => h p (List.mem_cons_of_mem _ hp)) r
    · exact h p List.mem_cons_self
end T21.Ref.Cell
