import T21.CellStepK
import T21.CellMain

/-! **Soundness of a step** (`T21/CellStepK.lean`). -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd
open scoped RealInnerProductSpace

theorem sm_eq (f : ℕ → ℕ) (n : ℕ) : sm f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem al_sound {f : ℕ → Bool} {n : ℕ} (h : al f n = true) {k : ℕ} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : (f n && al f n) = true := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with q | q
    · exact ih (bt h).2 q
    · exact q ▸ (bt h).1

/-! ### Matrices by their flat index -/

def dgm (t : ℤ) (r s : ℕ) : ℤ := if r = s ∧ r < 63 then t else 0
def brd (l : ℕ → ℤ) (r s : ℕ) : ℤ := if r < 63 ∧ s = 63 then l r else 0
def opr (a : ℕ → ℤ) (r s : ℕ) : ℤ := if r < 63 ∧ s < 63 then a r * a s else 0

theorem r64 : range 64 = range (63 + 1) := rfl

theorem ev_dgm (t : ℤ) : ev (dgm t) = t * ∑ r ∈ range 63, (pB (65 * r) : ℤ) := by
  unfold ev
  rw [r64, sum_range_succ, sum_eq_zero (s := range (63 + 1)) (f := fun s => dgm t 63 s * _) fun s _ => by simp [dgm], add_zero, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  rw [sum_eq_single_of_mem r (mem_range.mpr (by omega)) fun s _ hs => by rw [dgm, if_neg fun h => hs h.1.symm, zero_mul], dgm, if_pos ⟨rfl, hr⟩, pB_z]
  exact congrArg (fun n => t * 2 ^ n) (by ring)

theorem ev_brd (l : ℕ → ℤ) : ev (brd l) = (∑ r ∈ range 63, l r * pB (64 * r)) * pB 63 := by
  unfold ev
  rw [r64, sum_range_succ, sum_eq_zero (s := range (63 + 1)) (f := fun s => brd l 63 s * _) fun s _ => by simp [brd], add_zero, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  rw [sum_eq_single_of_mem 63 (mem_range.mpr (by omega)) fun s _ hs => by rw [brd, if_neg fun h => hs h.2, zero_mul], brd, if_pos ⟨hr, rfl⟩, mul_assoc,
    ← Nat.cast_mul, ← pB_add, pB_z]

theorem ev_opr (a : ℕ → ℤ) : ev (opr a) = (∑ r ∈ range 63, a r * pB (64 * r)) * ∑ s ∈ range 63, a s * pB s := by
  unfold ev
  rw [r64, sum_range_succ, sum_eq_zero (s := range (63 + 1)) (f := fun s => opr a 63 s * _) fun s _ => by simp [opr], add_zero, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  rw [sum_range_succ, show opr a r 63 = 0 by simp [opr], zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [opr, if_pos ⟨hr, mem_range.mp hs⟩, show a r * (pB (64 * r) : ℤ) * (a s * pB s) = a r * a s * ((pB (64 * r) * pB s : ℕ) : ℤ) by push_cast; ring, ← pB_add, pB_z]

theorem ev_cor' (k : ℤ) : ev (cor k) = k * pB 4095 := by rw [ev_cor, pB_z]

theorem U_cor2 (k : ℤ) (v : ℕ → ℝ) : U (cor k) v = k * v 63 ^ 2 := by
  unfold U
  rw [sum_eq_single_of_mem 63 (by simp) fun r hr hr' => sum_eq_zero fun s hs => by
      rw [cor, if_neg fun h => ?_]; · simp
      have := mem_range.mp hr; have := mem_range.mp hs; omega,
    sum_eq_single_of_mem 63 (by simp) fun s hs hs' => by
      rw [cor, if_neg fun h => ?_]; · simp
      have := mem_range.mp hs; omega]
  simp [cor]; ring

theorem U_dgm (t : ℤ) (v : ℕ → ℝ) : U (dgm t) v = t * ∑ r ∈ range 63, v r ^ 2 := by
  unfold U
  have z : ∀ r s, r ≠ s → (dgm t (min r s) (max r s) : ℝ) * v r * v s = 0 := fun r s h => by
    rw [dgm, if_neg fun q => h ?_]; · simp
    have := q.1; omega
  rw [r64, sum_range_succ, sum_eq_zero (s := range (63 + 1)) (f := fun s => (dgm t (min 63 s) (max 63 s) : ℝ) * v 63 * v s) fun s hs => ?_, add_zero, mul_sum]
  · refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    rw [sum_eq_single_of_mem r (mem_range.mpr (by omega)) fun s _ hs => z r s hs.symm, min_self, max_self, dgm, if_pos ⟨rfl, hr⟩]
    ring
  · by_cases h : 63 = s
    · subst h; simp [dgm]
    · exact z 63 s h

theorem U_brd (l : ℕ → ℤ) (v : ℕ → ℝ) : U (brd l) v = 2 * v 63 * ∑ r ∈ range 63, (l r : ℝ) * v r := by
  unfold U
  rw [r64, sum_range_succ]
  have a : ∀ r ∈ range 63, ∑ s ∈ range (63 + 1), (brd l (min r s) (max r s) : ℝ) * v r * v s = v 63 * ((l r : ℝ) * v r) := fun r hr => by
    have hr := mem_range.mp hr
    rw [sum_eq_single_of_mem 63 (mem_range.mpr (by omega)) fun s hs hs' => by
      have := mem_range.mp hs
      rw [brd, if_neg fun q => by omega]; simp, min_eq_left hr.le, max_eq_right hr.le, brd, if_pos ⟨hr, rfl⟩]
    ring
  have b : ∑ s ∈ range (63 + 1), (brd l (min 63 s) (max 63 s) : ℝ) * v 63 * v s = v 63 * ∑ r ∈ range 63, (l r : ℝ) * v r := by
    rw [sum_range_succ, show brd l (min 63 63) (max 63 63) = 0 by simp [brd], mul_sum]
    simp only [Int.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun s hs => ?_
    have hs := mem_range.mp hs
    rw [min_eq_right hs.le, max_eq_left hs.le, brd, if_pos ⟨hs, rfl⟩]
    ring
  rw [sum_congr rfl a, b, ← mul_sum]
  ring

theorem U_opr (a : ℕ → ℤ) (v : ℕ → ℝ) : U (opr a) v = (∑ r ∈ range 63, (a r : ℝ) * v r) ^ 2 := by
  unfold U
  have e : ∀ r s, opr a (min r s) (max r s) = opr a r s := fun r s => by
    rcases le_total r s with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; unfold opr; simp only [and_comm, mul_comm]
  simp only [e]
  rw [r64, sum_range_succ, sum_eq_zero (s := range (63 + 1)) (f := fun s => (opr a 63 s : ℝ) * v 63 * v s) fun s _ => by simp [opr], add_zero, pow_two, sum_mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  rw [sum_range_succ, show opr a r 63 = 0 by simp [opr], Int.cast_zero, zero_mul, zero_mul, add_zero]
  refine sum_congr rfl fun s hs => ?_
  rw [opr, if_pos ⟨hr, mem_range.mp hs⟩]
  push_cast; ring

/-! ### Inequalities -/

/-- An inequality: the matrix `P - N` with entries below `B` is not positive at `v`. -/
def Fac (v : ℕ → ℝ) (P N B : ℕ) : Prop := ∃ M : ℕ → ℕ → ℤ, (P : ℤ) - N = ev M ∧ (∀ r < 64, ∀ s < 64, |M r s| ≤ B) ∧ U M v ≤ 0

variable {v : ℕ → ℝ}
theorem Fac.zero : Fac v 0 0 0 := ⟨fun _ _ => 0, by simp [ev], fun _ _ _ _ => by simp, by simp [U]⟩
theorem Fac.add {P N B P' N' B' : ℕ} : Fac v P N B → Fac v P' N' B' → Fac v (P + P') (N + N') (B + B') := by
  rintro ⟨M, a, b, c⟩ ⟨M', a', b', c'⟩
  refine ⟨fun r s => M r s + M' r s, ?_, fun r hr s hs => ?_, by rw [U_add]; linarith⟩
  · rw [ev_add, ← a, ← a']; push_cast; ring
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (b r hr s hs) (b' r hr s hs))
theorem Fac.smul (t : ℕ) {P N B : ℕ} : Fac v P N B → Fac v (t * P) (t * N) (t * B) := by
  rintro ⟨M, a, b, c⟩
  refine ⟨fun r s => (t : ℤ) * M r s, ?_, fun r hr s hs => ?_, ?_⟩
  · rw [ev_smul, ← a]; push_cast; ring
  · rw [abs_mul, Nat.abs_cast]; push_cast; exact mul_le_mul_of_nonneg_left (b r hr s hs) (Int.natCast_nonneg _)
  · rw [U_smul]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) c

theorem z_eq : ((Nat.shiftLeft (ones 94 4096) 91 : ℕ) : ℤ) = ev fun _ _ => 2 ^ 91 := by
  rw [sl, ones_eq _ _ (by norm_num), ev, show 4096 = 64 * 64 from rfl, packSum, sum_mul_range]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- **The sum of the inequalities is not definite.** -/
theorem Fac.fals {P N B : ℕ} (h : Fac v P N B) (hv : v 63 ≠ 0) (hB : B ≤ 2475880078570760549798248448)
    (hp : pd par64 (Nat.sub (Nat.add P (Nat.shiftLeft (ones 94 4096) 91)) N) = true) : False := by
  obtain ⟨M, a, b, c⟩ := h
  have hB : (B : ℤ) ≤ 2 ^ 91 := by have : (B : ℤ) ≤ 2475880078570760549798248448 := by exact_mod_cast hB
                                   exact this.trans (by norm_num)
  have b' : ∀ r < 64, ∀ s < 64, |M r s| ≤ 2 ^ 91 := fun r hr s hs => (b r hr s hs).trans hB
  have z := z_eq
  have n : 0 ≤ ev fun r s => M r s + 2 ^ 91 := sum_nonneg fun r hr => sum_nonneg fun s hs => by
    have := (abs_le.mp (b' r (mem_range.mp hr) s (mem_range.mp hs))).1
    exact mul_nonneg (by linarith) (by positivity)
  have q := pd_ev hp rfl rfl (by decide) (M := M) (v := v) ?_ b' ⟨63, by norm_num, hv⟩
  · linarith
  · change ((P + Nat.shiftLeft (ones 94 4096) 91 - N : ℕ) : ℤ) = ev fun r s => M r s + 2 ^ 91
    rw [ev_add, ← a, ← z] at n ⊢
    omega

/-! ### Coordinates -/

def kz (C r : ℕ) : ℤ := (slot 22 C r : ℤ) - 2097152
/-- The coordinates of a configuration by their flat index. -/
noncomputable def yc (Y : Config) (r : ℕ) : ℝ := co Y (r / 3) (r % 3)
/-- The displacement from a centre, with the constant. -/
noncomputable def vv (c : ℕ) (Y : Config) : ℕ → ℝ := vec (co (Y - rc c)) (1 / 2 ^ 7)

theorem vv63 (c : ℕ) (Y : Config) : vv c Y 63 = 1 / 2 ^ 7 := by rw [vv, vec, if_neg (by norm_num)]
theorem vv_lt {c r : ℕ} {Y : Config} (hr : r < 63) : vv c Y r = yc Y r - kz c r / 2 ^ 20 := by
  have e : ∀ a < 3, co (rc c) (r / 3) a = (zz c (r / 3) a : ℝ) / 2 ^ 20 := by
    intro a ha
    have b : ((Fin.ofNat 21 (r / 3) : Fin 21) : ℕ) = r / 3 := Nat.mod_eq_of_lt (by omega)
    interval_cases a
    · change rc c (Fin.ofNat 21 (r / 3)) 0 = _; rw [rc0, b]
    · change rc c (Fin.ofNat 21 (r / 3)) 1 = _; rw [rc1, b]
    · change rc c (Fin.ofNat 21 (r / 3)) 2 = _; rw [rc2, b]
  have z : zz c (r / 3) (r % 3) = kz c r := by
    unfold zz kk kz; rw [Nat.div_add_mod]
  rw [vv, vec, if_pos hr, yc, ← z, ← e _ (Nat.mod_lt _ (by norm_num))]
  try rfl

theorem kz_le (C r : ℕ) : |kz C r| ≤ 2097152 := by
  have := slot_lt 22 C r
  have h : (slot 22 C r : ℤ) < 4194304 := by exact_mod_cast this
  have h0 : (0 : ℤ) ≤ slot 22 C r := Int.natCast_nonneg _
  unfold kz; rw [abs_le]; constructor <;> linarith

/-- `Y` is in the ball of the centre `C`. -/
def InB (C q : ℕ) (Y : Config) : Prop := ∑ r ∈ range 63, (yc Y r - kz C r / 2 ^ 20) ^ 2 ≤ (q : ℝ) / 2 ^ 40
/-- The value of a functional is in the interval. -/
def InS (s lo hi : ℕ) (Y : Config) : Prop :=
  (lo : ℝ) - 2 ^ 47 ≤ 2 ^ 20 * ∑ r ∈ range 63, (kz s r : ℝ) * yc Y r ∧ 2 ^ 20 * ∑ r ∈ range 63, (kz s r : ℝ) * yc Y r ≤ (hi : ℝ) - 2 ^ 47

/-! ### The numbers of the kernel -/

theorem row_z (C : ℕ) : (rowN C : ℤ) = ∑ r ∈ range 63, (slot 22 C r : ℤ) * pB r := by
  rw [rowN, sm_eq]; push_cast
  exact sum_congr rfl fun r _ => by rw [sl, pB_def]; push_cast; rfl
theorem col_z (C : ℕ) : (colN C : ℤ) = ∑ r ∈ range 63, (slot 22 C r : ℤ) * pB (64 * r) := by
  rw [colN, sm_eq]; push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [sl, show 2 ^ (Nat.mul 6016 r) = pB (64 * r) from pB_of (by change 6016 * r = _; ring)]; push_cast; rfl
theorem on1 {r : ℕ} (hr : r < 63) : slot 22 (ones 22 63) r = 1 := by
  have : ∀ r < 63, slot 22 (ones 22 63) r = 1 := by decide +kernel
  exact this r hr
theorem row_k (C : ℕ) : ∑ r ∈ range 63, kz C r * (pB r : ℤ) = rowN C - 2097152 * rowN (ones 22 63) := by
  rw [row_z, row_z, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun r hr => by rw [on1 (mem_range.mp hr), kz]; push_cast; ring
theorem col_k (C : ℕ) : ∑ r ∈ range 63, kz C r * (pB (64 * r) : ℤ) = colN C - 2097152 * colN (ones 22 63) := by
  rw [col_z, col_z, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun r hr => by rw [on1 (mem_range.mp hr), kz]; push_cast; ring
theorem dot_k (A C : ℕ) : ∑ r ∈ range 63, kz A r * kz C r = dotN A C + 277076930199552 - 2097152 * (sumN A + sumN C) := by
  rw [dotN, sumN, sumN, sm_eq, sm_eq, sm_eq]
  simp only [nm]
  push_cast
  simp only [kz, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring
/-! ### The inequalities of a step -/

theorem lane_L : 2 ^ 384930 = pB 4095 := pB_of rfl
theorem lane_63 : 2 ^ 5922 = pB 63 := pB_of rfl

/-- The identity. -/
noncomputable def gN : ℕ := sm (fun r => Nat.shiftLeft 1 (Nat.mul 6110 r)) 63
theorem gN_z : (gN : ℤ) = ∑ r ∈ range 63, (pB (65 * r) : ℤ) := by
  rw [gN, sm_eq]; push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [sl, one_mul, show 2 ^ (Nat.mul 6110 r) = pB (65 * r) from pB_of (by change 6110 * r = _; ring)]
/-- The ones in the last column. -/
noncomputable def cN1 : ℕ := colN (ones 22 63) * pB 63

theorem sum_vv {c : ℕ} {Y : Config} (f : ℕ → ℝ → ℝ) : ∑ r ∈ range 63, f r (vv c Y r) = ∑ r ∈ range 63, f r (yc Y r - kz c r / 2 ^ 20) :=
  sum_congr rfl fun r hr => by rw [vv_lt (mem_range.mp hr)]

theorem dgm_le (t : ℤ) (r s : ℕ) : |dgm t r s| ≤ |t| := by unfold dgm; split_ifs <;> simp
theorem brd_le {l : ℕ → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∀ r, |l r| ≤ b) (r s : ℕ) : |brd l r s| ≤ b := by
  unfold brd; split_ifs
  · exact h r
  · simpa using hb
theorem opr_le {a : ℕ → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∀ r, |a r| ≤ b) (r s : ℕ) : |opr a r s| ≤ b * b := by
  unfold opr; split_ifs
  · rw [abs_mul]; exact mul_le_mul (h r) (h s) (abs_nonneg _) hb
  · simpa using mul_nonneg hb hb
theorem cor_abs (k : ℤ) (r s : ℕ) : |cor k r s| ≤ |k| := by unfold cor; split_ifs <;> simp

theorem ball_fac {c q : ℕ} {Y : Config} (h : InB c q Y) : Fac (vv c Y) (67108864 * gN) (q * pB 4095) (67108864 + q) := by
  refine ⟨fun r s => dgm 67108864 r s + cor (-(q : ℤ)) r s, ?_, fun r _ s _ => ?_, ?_⟩
  · rw [ev_add, ev_dgm, ev_cor', ← gN_z]; push_cast; ring
  · have a := cor_abs (-(q : ℤ)) r s
    rw [abs_neg, Nat.abs_cast] at a
    have := dgm_le 67108864 r s
    refine (abs_add_le _ _).trans ?_
    push_cast
    norm_num at this ⊢; linarith
  · rw [U_add, U_dgm, U_cor2, vv63, sum_vv fun _ x => x ^ 2]
    unfold InB at h
    push_cast
    have h := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 67108864)
    norm_num at h ⊢; linarith

/-- The matrix of a ball with another centre. -/
theorem ball_mat (c C q : ℕ) (Y : Config) {W : ℕ} (eW : (W : ℤ) = ∑ r ∈ range 63, (kz c r - kz C r) ^ 2) : ∃ M : ℕ → ℕ → ℤ,
    ev M = ((67108864 * gN + (colN c * (8192 * pB 63) + W * pB 4095) : ℕ) : ℤ) - (colN C * (8192 * pB 63) + q * pB 4095 : ℕ) ∧
    (∀ r s, |M r s| ≤ 68719476736 + (W + q)) ∧ U M (vv c Y) = 67108864 * (∑ r ∈ range 63, (yc Y r - kz C r / 2 ^ 20) ^ 2 - q / 2 ^ 40) := by
  have cz : ∑ r ∈ range 63, 8192 * (kz c r - kz C r) * (pB (64 * r) : ℤ) = 8192 * (colN c - colN C) := by
    have : ∑ r ∈ range 63, 8192 * (kz c r - kz C r) * (pB (64 * r) : ℤ) = 8192 * (∑ r ∈ range 63, kz c r * (pB (64 * r) : ℤ) - ∑ r ∈ range 63, kz C r * (pB (64 * r) : ℤ)) := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun r _ => by ring
    rw [this, col_k, col_k]; ring
  refine ⟨fun r s => dgm 67108864 r s + (brd (fun r => 8192 * (kz c r - kz C r)) r s + cor (W - q) r s), ?_, fun r s => ?_, ?_⟩
  · rw [ev_add, ev_add, ev_dgm, ev_brd, ev_cor', ← gN_z, cz]; push_cast; ring
  · have q0 : (0 : ℤ) ≤ q := Int.natCast_nonneg _
    have w0 : (0 : ℤ) ≤ W := Int.natCast_nonneg _
    have a := cor_abs ((W : ℤ) - q) r s
    have a' : |(W : ℤ) - q| ≤ W + q := by rw [abs_le]; constructor <;> linarith
    have b := dgm_le 67108864 r s
    have d := brd_le (l := fun r => 8192 * (kz c r - kz C r)) (b := 34359738368) (by norm_num) (fun r => by
      have x := abs_le.mp (kz_le c r); have y := abs_le.mp (kz_le C r)
      rw [abs_le]; constructor <;> linarith) r s
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    norm_num at b ⊢; linarith
  · rw [U_add, U_add, U_dgm, U_brd, U_cor2, vv63, sum_vv fun _ x => x ^ 2, sum_vv fun r x => ((8192 * (kz c r - kz C r) : ℤ) : ℝ) * x]
    have eW : (W : ℝ) = ∑ r ∈ range 63, ((kz c r : ℝ) - kz C r) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) eW; push_cast at this; exact this
    have key : ∑ r ∈ range 63, (yc Y r - kz C r / 2 ^ 20) ^ 2 = ∑ r ∈ range 63, (yc Y r - kz c r / 2 ^ 20) ^ 2 +
        2 / 2 ^ 20 * ∑ r ∈ range 63, ((kz c r : ℝ) - kz C r) * (yc Y r - kz c r / 2 ^ 20) + 1 / 2 ^ 40 * (W : ℝ) := by
      rw [eW, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    have m : ∑ r ∈ range 63, ((8192 * (kz c r - kz C r) : ℤ) : ℝ) * (yc Y r - kz c r / 2 ^ 20) = 8192 * ∑ r ∈ range 63, ((kz c r : ℝ) - kz C r) * (yc Y r - kz c r / 2 ^ 20) := by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by push_cast; ring
    rw [key, m]
    push_cast
    ring

theorem targ_fac {c C q : ℕ} {Y : Config} (h : ¬InB C q Y) {W : ℕ} (eW : (W : ℤ) = ∑ r ∈ range 63, (kz c r - kz C r) ^ 2) :
    Fac (vv c Y) (colN C * (8192 * pB 63) + q * pB 4095) (67108864 * gN + (colN c * (8192 * pB 63) + W * pB 4095)) (68719476736 + (W + q)) := by
  obtain ⟨M, a, b, d⟩ := ball_mat c C q Y eW
  refine ⟨fun r s => (-1 : ℤ) * M r s, ?_, fun r _ s _ => ?_, ?_⟩
  · rw [ev_smul, a]; ring
  · rw [abs_mul, abs_neg, abs_one, one_mul]; push_cast; exact b r s
  · rw [U_smul, d]
    have h := not_le.mp h
    push_cast; linarith

theorem ball2_fac {c C q : ℕ} {Y : Config} (h : InB C q Y) {W : ℕ} (eW : (W : ℤ) = ∑ r ∈ range 63, (kz c r - kz C r) ^ 2) :
    Fac (vv c Y) (67108864 * gN + (colN c * (8192 * pB 63) + W * pB 4095)) (colN C * (8192 * pB 63) + q * pB 4095) (68719476736 + (W + q)) := by
  obtain ⟨M, a, b, d⟩ := ball_mat c C q Y eW
  refine ⟨M, a.symm, fun r _ s _ => ?_, ?_⟩
  · push_cast; exact b r s
  · rw [d]; unfold InB at h; linarith

/-- The square of a functional as a difference. -/
noncomputable def slOf (s : ℕ) : Sl where
  s := s
  p := colN s * rowN s + 4398046511104 * (colN (ones 22 63) * rowN (ones 22 63))
  n := 2097152 * (colN s * rowN (ones 22 63) + colN (ones 22 63) * rowN s)
  c := colN s * pB 63
  m := sumN s

theorem sl_opr (s : ℕ) : ev (opr (kz s)) = (slOf s).p - (slOf s).n := by
  rw [ev_opr, col_k, row_k, slOf]; push_cast; ring

theorem slab_fac {c s lo hi : ℕ} {Y : Config} (h : InS s lo hi Y) {a b g : ℕ} (eg : g = a + b)
    (ha : 2097152 * (sumN s + sumN c) + lo ≤ dotN s c + 435406604599296) (hb : 2097152 * (sumN s + sumN c) + hi ≤ dotN s c + 435406604599296)
    (ea : a = (dotN s c + 435406604599296 + 8191 - (2097152 * (sumN s + sumN c) + lo)) / 8192)
    (eb : b = (dotN s c + 435406604599296 - (2097152 * (sumN s + sumN c) + hi)) / 8192)
    (a1 : a ≤ 2281701376) (a2 : 2013265920 ≤ a) (b1 : b ≤ 2281701376) (b2 : 2013265920 ≤ b)
    {p1 p2 : ℕ} (hp1 : p1 = a - 2147483648 + (2147483648 - a)) (hp2 : p2 = b - 2147483648 + (2147483648 - b)) :
    Fac (vv c Y) (2 * (slOf s).p + (g * (slOf s).c + 9007199254740992 * cN1) + 2 * (a * b + 4611686018427387904) * pB 4095)
      (2 * (slOf s).n + (4294967296 * (slOf s).c + g * 2097152 * cN1) + 4294967296 * g * pB 4095)
      (1125899906842624 + 2 * (p1 * p2)) := by
  set A : ℤ := a - 2147483648 with hA
  set B : ℤ := b - 2147483648 with hB
  have zA : |A| ≤ 134217728 := by rw [abs_le]; constructor <;> omega
  have zB : |B| ≤ 134217728 := by rw [abs_le]; constructor <;> omega
  have dk := dot_k s c
  -- the ends of the interval, rounded outside
  have uA : ∑ r ∈ range 63, kz s r * kz c r - ((lo : ℤ) - 2 ^ 47) ≤ 8192 * A := by rw [dk]; omega
  have uB : 8192 * B ≤ ∑ r ∈ range 63, kz s r * kz c r - ((hi : ℤ) - 2 ^ 47) := by rw [dk]; omega
  have cz : ∑ r ∈ range 63, (A + B) * kz s r * (pB (64 * r) : ℤ) = (A + B) * (colN s - 2097152 * colN (ones 22 63)) := by
    rw [← col_k, mul_sum]; exact sum_congr rfl fun r _ => by ring
  refine ⟨fun r t => 2 * opr (kz s) r t + (brd (fun r => (A + B) * kz s r) r t + cor (2 * (A * B)) r t), ?_, fun r _ t _ => ?_, ?_⟩
  · rw [ev_add, ev_add, ev_smul, sl_opr, ev_brd, ev_cor', cz, hA, hB, eg, cN1]
    simp only [slOf]; push_cast; ring
  · have x := opr_le (a := kz s) (b := 2097152) (by norm_num) (kz_le s) r t
    have y := brd_le (l := fun r => (A + B) * kz s r) (b := 268435456 * 2097152) (by norm_num) (fun r => by
      rw [abs_mul]; exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (kz_le s r) (abs_nonneg _) (by norm_num)) r t
    have w := cor_abs (2 * (A * B)) r t
    have n : ∀ x p : ℕ, p = x - 2147483648 + (2147483648 - x) → |(x : ℤ) - 2147483648| = (p : ℤ) := fun x p e => by
      rcases le_total x 2147483648 with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    have w' : |2 * (A * B)| = 2 * ((p1 : ℤ) * p2) := by
      rw [abs_mul, abs_two, abs_mul, hA, hB, n a p1 hp1, n b p2 hp2]
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_two]
    push_cast; linarith
  · rw [U_add, U_add, U_smul, U_opr, U_brd, U_cor2, vv63]
    set z := ∑ r ∈ range 63, (kz s r : ℝ) * vv c Y r with hz
    have e1 : ∑ r ∈ range 63, (((A + B) * kz s r : ℤ) : ℝ) * vv c Y r = (A + B) * z := by
      rw [hz, mul_sum]; exact sum_congr rfl fun r _ => by push_cast; ring
    have e2 : 2 ^ 20 * z = 2 ^ 20 * ∑ r ∈ range 63, (kz s r : ℝ) * yc Y r - ((∑ r ∈ range 63, kz s r * kz c r : ℤ) : ℝ) := by
      rw [hz, sum_vv fun r x => (kz s r : ℝ) * x]
      push_cast
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => by field_simp
    have uA : ((∑ r ∈ range 63, kz s r * kz c r : ℤ) : ℝ) - ((lo : ℝ) - 2 ^ 47) ≤ 8192 * A := by exact_mod_cast uA
    have uB : 8192 * (B : ℝ) ≤ ((∑ r ∈ range 63, kz s r * kz c r : ℤ) : ℝ) - ((hi : ℝ) - 2 ^ 47) := by exact_mod_cast uB
    obtain ⟨h1, h2⟩ := h
    have p1 : 0 ≤ 128 * z + A := by norm_num at e2 h1 uA ⊢; linarith
    have p2 : 128 * z + B ≤ 0 := by norm_num at e2 h2 uB ⊢; linarith
    rw [e1]
    push_cast
    have m := mul_nonpos_of_nonneg_of_nonpos p1 p2
    clear_value z A B
    have e : 2 * z ^ 2 + (2 * (1 / 2 ^ 7) * ((A + B : ℝ) * z) + 2 * (A * B : ℝ) * (1 / 2 ^ 7) ^ 2) = 2 / 2 ^ 14 * ((128 * z + A) * (128 * z + B)) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) m
end T21.Ref.Cell
