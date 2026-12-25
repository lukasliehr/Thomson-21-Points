import T21.OneKer2
import T21.OneOut
import T21.FaceUse

/-! # The constant of the harmonic part

`e0_sound`: seven factor matrices give a lower bound for the sum of the series over all pairs, with a multiple of the Gram distance. -/
noncomputable section
namespace T21.One
open Finset Real CaseGeometry T21.Face T21.Face.K T21.One.K
open scoped RealInnerProductSpace

/-! ### Loops -/
theorem allN_sound {f : ℕ → Bool} : ∀ {n : ℕ}, allN f n = true → ∀ i < n, f i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    have h : f n = true ∧ allN f n = true := by simpa [allN, Bool.and_eq_true] using h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | rfl
    · exact ih h.2 i c
    · exact h.1
theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- A sum over pairs as a sum over `j < i < 21`. -/
theorem pairs_nat (g : ℕ → ℕ → ℝ) (f : Label → Label → ℝ) (h : ∀ i j : Label, i < j → f i j = g j i) :
    pairs f = ∑ i ∈ range 21, ∑ j ∈ range i, g i j := by
  unfold pairs
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range i, g i j) 21]
  refine sum_congr rfl fun i _ => ?_
  have e : ∑ j ∈ range i, g i j = ∑ j ∈ range 21, if j < i then g i j else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_range, mem_filter]; have := i.isLt; omega
  rw [e, ← Fin.sum_univ_eq_sum_range (fun j => if j < (i : ℕ) then g i j else 0) 21]
  refine sum_congr rfl fun j _ => ?_
  by_cases c : j < i
  · rw [if_pos c, if_pos (Fin.lt_def.mp c), h j i c]
  · rw [if_neg c, if_neg fun k => c (Fin.lt_def.mpr k)]
theorem offdiag (f : Label → Label → ℝ) (h : ∀ i j, f i j = f j i) : (∑ i, ∑ j, if i ≠ j then f i j else 0) = 2 * pairs f := by
  have d := sum_eq_diag_pairs (fun i j => if i ≠ j then f i j else 0) fun i j => by simp only [h i j, ne_comm (a := i)]
  have e : pairs (fun i j => if i ≠ j then f i j else 0) = pairs f := by
    unfold pairs
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases a : i < j
    · simp only [a, if_true, ne_eq, a.ne, not_false_eq_true]
    · simp only [a, if_false]
  rw [d, e]; simp

/-! ### Legendre polynomials at products -/
theorem abs_P_le {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (l : ℕ) : |Zonal.P l ⟪u, v⟫| ≤ 1 := by
  have one : Zonal.P l (1 : ℝ) = 1 := Zonal.P_one l
  have k : ∀ s : ℝ, s ^ 2 = 1 → 0 ≤ 2 + 2 * s * Zonal.P l ⟪u, v⟫ := fun s hs => by
    have h := zonal_weights (ι := Fin 2) ![1, s] (X := ![u, v]) (by intro i; fin_cases i <;> simp [hu, hv]) l
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq, hu, hv, one_pow, one,
      real_inner_comm u v] at h
    linarith
  have h1 := k 1 (by norm_num)
  have h2 := k (-1) (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-! ### One degree -/
theorem pack_zero (n : ℕ) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih]
theorem cmb_pack {n : ℕ} {R : List ℕ} (i : ℕ) (h : ∀ r ∈ R, r < 18446744073709551616 ^ n) : cmb i R = pack n fun j => (R.map fun r => lane r i * lane r j).sum := by
  induction R with
  | nil => simp only [cmb, List.map_nil, List.sum_nil, pack_zero]
  | cons r R ih =>
    simp only [cmb, List.map_cons, List.sum_cons, Nat.mul_eq, Nat.add_eq]
    rw [ih fun r h' => h r (List.mem_cons_of_mem _ h'), ← pack_add, ← pack_mul, pack_lane (h r List.mem_cons_self)]
theorem csm_pack {n : ℕ} {R : List ℕ} (h : ∀ r ∈ R, r < 18446744073709551616 ^ n) : csm R = pack n fun j => (R.map fun r => lane r j).sum := by
  induction R with
  | nil => simp only [csm, List.map_nil, List.sum_nil, pack_zero]
  | cons r R ih =>
    simp only [csm, List.map_cons, List.sum_cons, Nat.add_eq]
    rw [ih fun r h' => h r (List.mem_cons_of_mem _ h'), ← pack_add, pack_lane (h r List.mem_cons_self)]
theorem sum_le_len {R : List ℕ} {f : ℕ → ℕ} {B : ℕ} (h : ∀ r ∈ R, f r ≤ B) : (R.map f).sum ≤ R.length * B := by
  induction R with
  | nil => simp
  | cons r R ih =>
    have := ih fun r h' => h r (List.mem_cons_of_mem _ h')
    have := h r List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Entry of the matrix of the factor `R`, unit `2^-54`. -/
def gm (R : List ℕ) (i j : ℕ) : ℝ := (R.map fun r => ((lane r i : ℝ) - 134217728) * ((lane r j : ℝ) - 134217728)).sum
theorem gm_symm (R : List ℕ) (i j : ℕ) : gm R i j = gm R j i := by unfold gm; congr 1; exact List.map_congr_left fun r _ => mul_comm _ _
theorem gm_eq (R : List ℕ) (i j : ℕ) : gm R i j = ((R.map fun r => lane r i * lane r j).sum : ℕ) + 18014398509481984 * R.length -
    134217728 * (((R.map fun r => lane r i).sum : ℕ) + ((R.map fun r => lane r j).sum : ℕ)) := by
  unfold gm
  induction R with
  | nil => simp
  | cons r R ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at *; rw [ih]; push_cast; ring
theorem gm_psd {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (R : List ℕ) (l : ℕ) : 0 ≤ ∑ i : Label, ∑ j : Label, gm R i j * Zonal.P l ⟪Y i, Y j⟫ := by
  induction R with
  | nil => simp [gm]
  | cons r R ih =>
    have h := zonal_weights (fun i : Label => (lane r i : ℝ) - 134217728) hy l
    have e : ∀ i j : Label, gm (r :: R) i j * Zonal.P l ⟪Y i, Y j⟫ =
        ((lane r i : ℝ) - 134217728) * ((lane r j : ℝ) - 134217728) * Zonal.P l ⟪Y i, Y j⟫ + gm R i j * Zonal.P l ⟪Y i, Y j⟫ := fun i j => by
      simp only [gm, List.map_cons, List.sum_cons]; ring
    simp only [e, sum_add_distrib]
    exact add_nonneg h ih

/-- What a passed test of one degree says: `tr` bounds the trace, the entries agree up to `2^27`. -/
theorem degOK_sound {n l tr : ℕ} {h t R : List ℕ} (H : degOK n h t l R tr = true) :
    ∑ i : Label, gm R i i ≤ tr ∧ ∀ i < 21, ∀ j < i,
      |gm R i j - (((fld (h.getD i 0) (8 * j + l) : ℝ) - 2147483648) * 268435456 + muB n l (fld (t.getD i 0) j) - muA n l)| ≤ 134217728 := by
  simp -implicitDefEqProofs only [degOK, force_eq, Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨len, hR, H1, H2⟩ := H
  have R1 : ∀ r ∈ R, r < 18446744073709551616 ^ 21 ∧ ∀ i < 21, lane r i ≤ 268435456 := fun r hr => by
    have a := (Bool.and_eq_true ..).mp (List.all_eq_true.mp hR r hr)
    refine ⟨lt_B (n := 21) (m := 1344) (by norm_num) a.1, fun i hi => Nat.le_of_ble_eq_true (allN_sound a.2 i hi)⟩
  have C : ∀ i < 21, ∀ j < 21, lane (cmb i R) j = (R.map fun r => lane r i * lane r j).sum := fun i hi j hj => by
    rw [cmb_pack i fun r hr => (R1 r hr).1]
    refine lane_pack (fun j hj => ?_) hj
    have := sum_le_len (R := R) (f := fun r => lane r i * lane r j) (B := 268435456 * 268435456) fun r hr => Nat.mul_le_mul ((R1 r hr).2 i hi) ((R1 r hr).2 j hj)
    have := Nat.mul_le_mul_right (268435456 * 268435456) len
    omega
  have S : ∀ j < 21, lane (csm R) j = (R.map fun r => lane r j).sum := fun j hj => by
    rw [csm_pack fun r hr => (R1 r hr).1]
    refine lane_pack (fun j hj => ?_) hj
    have := sum_le_len (R := R) (f := fun r => lane r j) (B := 268435456) fun r hr => (R1 r hr).2 j hj
    omega
  constructor
  · rw [Fin.sum_univ_eq_sum_range (fun i => gm R i i) 21]
    simp only [sumN_eq, Nat.mul_eq, Nat.add_eq] at H1
    have H1 := (Nat.cast_le (α := ℝ)).mpr H1
    push_cast at H1
    have e : ∑ i ∈ range 21, gm R i i = ∑ i ∈ range 21, ((lane (cmb i R) i : ℝ) + 18014398509481984 * R.length) - 268435456 * ∑ i ∈ range 21, (lane (csm R) i : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [gm_eq, C i hi i hi, S i hi]; ring
    rw [e]; linarith
  · intro i hi j hj
    have a := allN_sound H2 i hi
    have a := (Bool.and_eq_true ..).mp (allN_sound a j hj)
    have a1 := Nat.le_of_ble_eq_true a.1
    have a2 := Nat.le_of_ble_eq_true a.2
    try simp only [Nat.mul_eq, Nat.add_eq] at a1 a2
    rw [C i hi j (by omega), S i hi, S j (by omega)] at a1 a2
    have a1 := (Nat.cast_le (α := ℝ)).mpr a1
    have a2 := (Nat.cast_le (α := ℝ)).mpr a2
    rw [gm_eq]
    push_cast at a1 a2 ⊢
    rw [abs_le]
    constructor <;> linarith

/-! ### All degrees -/
section
variable (h t : List ℕ)
/-- Coefficient of `P_l` for the pair `i, j`, unit `2^-26`. -/
def cf (l : ℕ) (i j : Label) : ℝ := (fld (h.getD (max i j).val 0) (8 * (min i j).val + l) : ℝ) - 2147483648
/-- The products of the reference configuration, rounded. -/
def tau (i j : Label) : ℝ := (fld (t.getD (max i j).val 0) (min i j).val : ℝ) / 16384 - 1
/-- The series of the pair `i, j`. -/
def Hs (i j : Label) : List ℕ := hl (la (h.getD (max i j).val 0) (min i j).val) (lb (h.getD (max i j).val 0) (min i j).val)
/-- Entries of the matrix of degree `l`, unit `2^-54`. -/
def mm (n l : ℕ) (i j : Label) : ℝ := cf h l i j * 268435456 + muB n l (fld (t.getD (max i j).val 0) (min i j).val) - muA n l
end
theorem Hs_symm (h : List ℕ) (i j : Label) : Hs h i j = Hs h j i := by unfold Hs; rw [max_comm, min_comm]
theorem tau_symm (t : List ℕ) (i j : Label) : tau t i j = tau t j i := by unfold tau; rw [max_comm, min_comm]
theorem la_len (r j : ℕ) : (la r j).length = 8 := rfl
theorem lb_len (r j : ℕ) : (lb r j).length = 8 := rfl
theorem Hs_len (h : List ℕ) (i j : Label) : (Hs h i j).length = 43 := rfl

theorem pairs_congr {f g : Label → Label → ℝ} (h : ∀ i j, i < j → f i j = g i j) : pairs f = pairs g :=
  le_antisymm (pairs_mono fun i j c => (h i j c).le) (pairs_mono fun i j c => (h i j c).ge)

theorem sub_two (f c : ℕ) : ((Nat.sub f c : ℕ) : ℝ) - ((Nat.sub c f : ℕ) : ℝ) = f - c := by
  rcases le_total f c with e | e
  · rw [show Nat.sub f c = 0 from Nat.sub_eq_zero_of_le e, show Nat.sub c f = c - f from rfl, Nat.cast_sub e]; push_cast; ring
  · rw [show Nat.sub c f = 0 from Nat.sub_eq_zero_of_le e, show Nat.sub f c = f - c from rfl, Nat.cast_sub e]; push_cast; ring
theorem lst_real (f : ℕ → ℕ) (c : ℕ) (g : ℕ → ℝ) :
    rd (lst fun l => Nat.sub (f l) c) g - rd (lst fun l => Nat.sub c (f l)) g = ∑ l ∈ range 8, ((f l : ℝ) - c) * g l := by
  have s := fun l => sub_two (f l) c
  simp only [lst, rd, sum_range_succ, sum_range_zero, Nat.reduceAdd]
  linear_combination g 0 * s 0 + g 1 * s 1 + g 2 * s 2 + g 3 * s 3 + g 4 * s 4 + g 5 * s 5 + g 6 * s 6 + g 7 * s 7
theorem ser_Hs (h : List ℕ) (i j : Label) (x : ℝ) : ser leg2 (Hs h i j) x * 2 ^ 26 = ∑ l ∈ range 8, cf h l i j * Zonal.P l x := by
  rw [Hs, ser_hl (la_len ..) (lb_len ..), la, lb, lst_real]
  simp only [cf, Nat.mul_eq, Nat.add_eq, Nat.cast_ofNat]

variable {Y : Config}
theorem deg_low (hy : ∀ i, ‖Y i‖ = 1) {n l tr : ℕ} {h t R : List ℕ} (H : degOK n h t l R tr = true) :
    -((tr : ℝ) + 420 * 134217728) ≤ 2 * pairs fun i j => mm h t n l i j * Zonal.P l (product Y i j) := by
  obtain ⟨H1, H2⟩ := degOK_sound H
  have d := sum_eq_diag_pairs (fun i j : Label => gm R i j * Zonal.P l ⟪Y i, Y j⟫) fun i j => by rw [gm_symm, real_inner_comm]
  have psd := gm_psd hy R l
  have one : ∑ i : Label, gm R i i * Zonal.P l ⟪Y i, Y i⟫ = ∑ i : Label, gm R i i := sum_congr rfl fun i _ => by
    rw [real_inner_self_eq_norm_sq, hy, one_pow, Zonal.P_one, mul_one]
  rw [d, one] at psd
  have m : pairs (fun i j : Label => gm R i j * Zonal.P l ⟪Y i, Y j⟫) ≤ pairs (fun i j => mm h t n l i j * Zonal.P l (product Y i j) + 134217728) :=
    pairs_mono fun i j ij => by
      have a := H2 j.val j.isLt i.val (Fin.lt_def.mp ij)
      have e : mm h t n l i j = ((fld (h.getD j.val 0) (8 * i.val + l) : ℝ) - 2147483648) * 268435456 + muB n l (fld (t.getD j.val 0) i.val) - muA n l := by
        unfold mm cf; rw [max_eq_right ij.le, min_eq_left ij.le]
      rw [← e, gm_symm] at a
      have b := abs_P_le (hy i) (hy j) l
      change _ ≤ mm h t n l i j * Zonal.P l ⟪Y i, Y j⟫ + 134217728
      have c := abs_mul (gm R i j - mm h t n l i j) (Zonal.P l ⟪Y i, Y j⟫)
      have c2 := mul_le_mul a b (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 134217728)
      have c3 := le_abs_self ((gm R i j - mm h t n l i j) * Zonal.P l ⟪Y i, Y j⟫)
      nlinarith
  rw [pairs_add, pairs_const] at m
  linarith

theorem P1 (x : ℝ) : Zonal.P 1 x = x := by
  rw [Zonal.P, taylor_one (Nat.zero_le _)]
  simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
theorem P2 (x : ℝ) : Zonal.P 2 x = (3 * x ^ 2 - 1) / 2 := by
  rw [Zonal.P, taylor_one (Nat.zero_le _)]
  simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
  ring

/-- One pair: the series, the constant, the multiple of the squared distance and the seven matrices. -/
theorem one_pair (h t : List ℕ) (n : ℕ) (i j : Label) (x : ℝ) : ser leg2 (Hs h i j) x * 2 ^ 54 =
    (268435456 * (cf h 0 i j - n - 3 * n * tau t i j ^ 2) + 805306368 * n * (x - tau t i j) ^ 2) + ∑ l ∈ range 7, mm h t n (l + 1) i j * Zonal.P (l + 1) x := by
  have s := ser_Hs h i j x
  rw [show (2 : ℝ) ^ 54 = 2 ^ 26 * 268435456 by norm_num, ← mul_assoc, s]
  have a1 : mm h t n 1 i j = cf h 1 i j * 268435456 + 1610612736 * n * tau t i j := by
    simp only [mm, muA, muB, tau, Nat.mul_eq]; simp; ring
  have a2 : mm h t n 2 i j = cf h 2 i j * 268435456 - 536870912 * n := by
    have b1 : Nat.beq 2 1 = false := rfl
    simp only [mm, muA, muB, Nat.mul_eq, b1]; simp
  have a : ∀ l, 3 ≤ l → mm h t n l i j = cf h l i j * 268435456 := fun l hl => by
    have h1 : Nat.beq l 1 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    have h2 : Nat.beq l 2 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    simp [mm, muA, muB, h1, h2]
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, zero_add]
  rw [a1, a2, a 3 (by norm_num), a 4 (by norm_num), a 5 (by norm_num), a 6 (by norm_num), a 7 (by norm_num), P_zero, P1, P2]
  ring

theorem degs_sound {n : ℕ} {h t : List ℕ} : ∀ {Rs : List (List ℕ)} {trs : List ℕ} {l : ℕ}, degs n h t l Rs trs = true →
    trs.length = Rs.length ∧ ∀ k < Rs.length, degOK n h t (l + k) (Rs.getD k []) (trs.getD k 0) = true := by
  intro Rs
  induction Rs with
  | nil =>
    intro trs l H
    cases trs with
    | nil => exact ⟨rfl, fun k hk => by simp at hk⟩
    | cons a b => simp [degs] at H
  | cons R Rs ih =>
    intro trs l H
    cases trs with
    | nil => simp [degs] at H
    | cons tr trs =>
      have H : degOK n h t l R tr = true ∧ degs n h t (l + 1) Rs trs = true := by simpa only [degs, Bool.and_eq_true] using H
      obtain ⟨a, b⟩ := ih H.2
      refine ⟨by simp [a], fun k hk => ?_⟩
      cases k with
      | zero => exact H.1
      | succ k => have := b k (by simpa using hk); simpa [show l + (k + 1) = l + 1 + k by ring] using this

theorem ksum_eq (l : List ℕ) : (K.sum l : ℝ) = ∑ k ∈ range l.length, (l.getD k 0 : ℝ) := by
  rw [sum_eq]; push_cast; rfl
theorem sq_real {a b c u : ℕ} (h1 : a = c * c) (h2 : b = 2 * c) : ((Nat.sub (u * u + a) (b * u) : ℕ) : ℝ) = ((u : ℝ) - c) ^ 2 := by
  subst h1 h2
  have : 2 * c * u ≤ u * u + c * c := by zify; nlinarith [sq_nonneg ((u : ℤ) - c)]
  rw [T21.Face.sub_eq this]; push_cast; ring
theorem con_real {n : ℕ} {h t trs : List ℕ} {e : ℕ} (H : conOK n h t trs e = true) :
    (e : ℝ) - 1180591620717411303424 + (K.sum trs : ℕ) + 394600120320 ≤ 2 * pairs fun i j => 268435456 * (cf h 0 i j - n - 3 * n * tau t i j ^ 2) := by
  have H := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true H)
  rw [pairs_nat (fun i j => 268435456 * (((fld (h.getD i 0) (8 * j) : ℝ) - 2147483648) - n - 3 * n * ((fld (t.getD i 0) j : ℝ) / 16384 - 1) ^ 2)) _ fun i j ij => by
    unfold cf tau; rw [max_eq_right ij.le, min_eq_left ij.le, Nat.add_zero]]
  simp only [sumN_eq, Nat.mul_eq, Nat.add_eq] at H
  have sq : ∀ u : ℕ, ((Nat.sub (u * u + 268435456) (32768 * u) : ℕ) : ℝ) = 268435456 * ((u : ℝ) / 16384 - 1) ^ 2 := fun u => by
    rw [sq_real (c := 16384) (by norm_num) (by norm_num)]; push_cast; ring
  push_cast [sq] at H
  have e : ∑ i ∈ range 21, ∑ j ∈ range i, (268435456 * (((fld (h.getD i 0) (8 * j) : ℝ) - 2147483648) - n - 3 * n * ((fld (t.getD i 0) j : ℝ) / 16384 - 1) ^ 2)) =
      ∑ i ∈ range 21, ∑ j ∈ range i, (268435456 * (fld (h.getD i 0) (8 * j) : ℝ)) -
      ∑ i ∈ range 21, ∑ j ∈ range i, ((576460752303423488 : ℝ) + n * (268435456 + 3 * (268435456 * ((fld (t.getD i 0) j : ℝ) / 16384 - 1) ^ 2))) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  linarith

/-- **The harmonic part.** -/
theorem e0_sound (hy : ∀ i, ‖Y i‖ = 1) {n e : ℕ} {h t trs : List ℕ} {Rs : List (List ℕ)} (hd : degs n h t 1 Rs trs = true)
    (len : Rs.length = 7) (hc : conOK n h t trs e = true) :
    (e : ℝ) / 2 ^ 54 - 2 ^ 16 + 3 * n / 2 ^ 26 * (2 * pairs fun i j => (product Y i j - tau t i j) ^ 2) ≤
      ∑ i, ∑ j, if i ≠ j then ser leg2 (Hs h i j) (product Y i j) else 0 := by
  obtain ⟨l1, D⟩ := degs_sound hd
  rw [offdiag _ fun i j => by rw [Hs_symm, prod_symm]]
  have p : pairs (fun i j => ser leg2 (Hs h i j) (product Y i j)) * 2 ^ 54 =
      pairs (fun i j => 268435456 * (cf h 0 i j - n - 3 * n * tau t i j ^ 2)) + 805306368 * n * pairs (fun i j => (product Y i j - tau t i j) ^ 2) +
      ∑ l ∈ range 7, pairs fun i j => mm h t n (l + 1) i j * Zonal.P (l + 1) (product Y i j) := by
    rw [mul_comm, ← pairs_mul, ← pairs_mul, ← pairs_add, ← pairs_sum, ← pairs_add]
    exact pairs_congr fun i j _ => by rw [mul_comm]; exact one_pair h t n i j _
  have low : ∑ l ∈ range 7, -((trs.getD l 0 : ℝ) + 420 * 134217728) ≤ ∑ l ∈ range 7, 2 * pairs fun i j => mm h t n (l + 1) i j * Zonal.P (l + 1) (product Y i j) :=
    sum_le_sum fun l hl => deg_low hy (by have := D l (by rw [len]; exact mem_range.mp hl); rwa [add_comm 1 l] at this)
  rw [← mul_sum, sum_neg_distrib, sum_add_distrib, ← len, ← l1, ← ksum_eq, l1, len, sum_const, card_range] at low
  have c := con_real hc
  generalize pairs (fun i j => ser leg2 (Hs h i j) (product Y i j)) = A at *
  generalize pairs (fun i j => (product Y i j - tau t i j) ^ 2) = B at *
  generalize pairs (fun i j => 268435456 * (cf h 0 i j - n - 3 * n * tau t i j ^ 2)) = C at *
  generalize (∑ l ∈ range 7, pairs fun i j => mm h t n (l + 1) i j * Zonal.P (l + 1) (product Y i j)) = E at *
  have r : 2 * A = (2 * C + 1610612736 * n * B + 2 * E) / 2 ^ 54 := by rw [eq_div_iff (by norm_num)]; linarith
  rw [r]
  norm_num at low
  have q : (e : ℝ) / 2 ^ 54 - 2 ^ 16 + 3 * n / 2 ^ 26 * (2 * B) = ((e : ℝ) - 1180591620717411303424 + 1610612736 * n * B) / 2 ^ 54 := by ring
  rw [q]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
end T21.One
#print axioms T21.One.e0_sound
