import T21.OneKer3
import T21.OneOut
import T21.FaceMain
import T21.OneE0

/-! # The packed test of the side functions: meaning -/
noncomputable section
namespace T21.One
open Finset Real T21.Face T21.Face.K T21.One.K

/-! ### Larger number in every lane -/
theorem and_top {v : ℕ} (h : v < 18446744073709551616) : v &&& 9223372036854775808 = 9223372036854775808 * if 9223372036854775808 ≤ v then 1 else 0 := by
  have e := Nat.and_two_pow v 63
  norm_num at e
  rw [e, mul_comm]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with c
  · have : v / 2 ^ 63 % 2 = 1 := by omega
    norm_num at this; simp [this]
  · have : v / 2 ^ 63 % 2 = 0 := by omega
    norm_num at this; simp [this]
theorem pack_div (n : ℕ) (f : ℕ → ℕ) : (pack n fun i => 9223372036854775808 * f i) / 2 ^ 63 = pack n f := by
  rw [← pack_mul, show (9223372036854775808 : ℕ) = 2 ^ 63 by norm_num]
  exact Nat.mul_div_cancel_left _ (by positivity)
theorem pack_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : pack n f - pack n g = pack n fun i => f i - g i := by
  have : pack n f = pack n g + pack n fun i => f i - g i := by
    rw [pack_add]; exact pack_congr fun i hi => by have := h i hi; omega
  rw [this, Nat.add_sub_cancel_left]
theorem mxp_pack {n : ℕ} {x y : ℕ → ℕ} (hx : ∀ i < n, x i < 9223372036854775808) (hy : ∀ i < n, y i < 9223372036854775808) :
    mxp (pack n fun _ => 9223372036854775808) (pack n x) (pack n y) = pack n fun i => max (x i) (y i) := by
  have d : pack n x + pack n (fun _ => 9223372036854775808) - pack n y = pack n fun i => x i + 9223372036854775808 - y i := by
    rw [pack_add]; exact pack_sub fun i hi => by have := hy i hi; omega
  have s : (pack n fun i => x i + 9223372036854775808 - y i) &&& (pack n fun _ => 9223372036854775808) =
      pack n fun i => 9223372036854775808 * if y i ≤ x i then 1 else 0 := by
    rw [land_pack (fun i hi => by have := hx i hi; omega) (fun i _ => by norm_num)]
    refine pack_congr fun i hi => ?_
    have := hx i hi; have := hy i hi
    rw [and_top (by omega)]
    congr 1
    split_ifs <;> first | rfl | omega
  show pack n y + ((pack n x + pack n (fun _ => 9223372036854775808) - pack n y) &&&
    (((pack n x + pack n (fun _ => 9223372036854775808) - pack n y) &&& pack n fun _ => 9223372036854775808) -
      ((pack n x + pack n (fun _ => 9223372036854775808) - pack n y) &&& pack n fun _ => 9223372036854775808) >>> 63)) = _
  rw [d, s, Nat.shiftRight_eq_div_pow, pack_div, pack_sub fun i _ => by split_ifs <;> norm_num,
    land_pack (fun i hi => by have := hx i hi; omega) (fun i _ => by split_ifs <;> norm_num), pack_add]
  refine pack_congr fun i hi => ?_
  have := hx i hi; have := hy i hi
  split_ifs with c
  · have m : (x i + 9223372036854775808 - y i) &&& (9223372036854775808 * 1 - 1) = (x i + 9223372036854775808 - y i) % 2 ^ 63 := Nat.and_two_pow_sub_one_eq_mod _ 63
    rw [m]; omega
  · rw [show 9223372036854775808 * 0 - 0 = 0 by norm_num, Nat.and_zero]; omega

/-! ### Packed lists -/
theorem pkl_eq {α : Type} (f : α → ℕ) (d : α) (R : List α) : pkl f R = pack R.length fun i => f (R.getD i d) := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [pkl, List.length_cons, pack, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_eq, Nat.add_eq]; rw [ih]
theorem pkl2_eq {α : Type} (f : α → α → ℕ) (d : α) (R : List α) :
    pkl2 f R = pack R.length fun i => if i + 1 < R.length then f (R.getD i d) (R.getD (i + 1) d) else 0 := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    cases R with
    | nil => simp [pkl2, pack]
    | cons r' R =>
      rw [pkl2.eq_def]
      simp only [Nat.mul_eq, Nat.add_eq]
      rw [ih]
      simp only [List.length_cons, pack, List.getD_cons_zero, List.getD_cons_succ]
      simp
theorem dot_ext : ∀ (a V W : List ℕ), a.length ≤ V.length → a.length ≤ W.length → (∀ l < a.length, V.getD l 0 = W.getD l 0) → dot a V = dot a W := by
  intro a
  induction a with
  | nil => intro V W _ _ _; simp [dot]
  | cons c a ih =>
    intro V W h1 h2 h
    cases V with
    | nil => simp at h1
    | cons v V =>
      cases W with
      | nil => simp at h2
      | cons w W =>
        have h0 := h 0 (by simp)
        simp only [List.getD_cons_zero] at h0
        simp only [dot, h0]
        rw [ih V W (by simpa using h1) (by simpa using h2) fun l hl => by simpa using h (l + 1) (by simpa using hl)]
theorem dot_append : ∀ (a b P : List ℕ), a.length ≤ P.length → dot (a ++ b) P = dot a P + dot b (P.drop a.length) := by
  intro a
  induction a with
  | nil => intro b P _; simp [dot]
  | cons c a ih =>
    intro b P h
    cases P with
    | nil => simp at h
    | cons p P =>
      simp only [List.cons_append, dot, List.length_cons, List.drop_succ_cons, Nat.mul_eq, Nat.add_eq]
      rw [ih b P (by simpa using h)]; ring
theorem dot_zero (n : ℕ) : ∀ P : List ℕ, dot (List.replicate n 0) P = 0 := by
  induction n with
  | zero => intro P; simp [dot]
  | succ n ih =>
    intro P
    cases P with
    | nil => simp [List.replicate_succ, dot]
    | cons p P => simp [List.replicate_succ, dot, ih P]
theorem dot_hl {a b P : List ℕ} (ha : a.length = 8) (h : 43 ≤ P.length) : dot (hl a b) P = dot a P + dot b (P.drop 35) := by
  rw [hl, dot_append a _ P (by omega), dot_append _ _ _ (by simp; omega), dot_zero, ha]
  simp [List.drop_drop]
theorem sum_app (a b : List ℕ) : K.sum (a ++ b) = K.sum a + K.sum b := by
  induction a with
  | nil => simp [K.sum]
  | cons c a ih => simp only [List.cons_append, K.sum, Nat.add_eq]; rw [ih]; ring
theorem sum_hl (a b : List ℕ) : K.sum (hl a b) = K.sum a + K.sum b := by
  rw [hl, sum_app, sum_app]
  have : K.sum (List.replicate 27 0) = 0 := by decide
  rw [this]; ring

/-! ### The axis -/
theorem pack_last {m : ℕ} {f : ℕ → ℕ} (h : f m = 0) : pack (m + 1) f = pack m f := by
  rw [pack_append m 1 f]; simp [pack, h]
theorem pack_shift {m : ℕ} {f : ℕ → ℕ} (h : f m = 0) :
    18446744073709551616 * pack (m + 1) f = pack (m + 1) fun i => if i = 0 then 0 else f (i - 1) := by
  rw [pack_last h]; simp [pack]

/-- What is used of the columns of an axis with `m + 1` nodes. -/
structure GAX {α : Type} (A : AX) (m : ℕ) (P Q : α → List ℕ) (d : α) (R : List α) : Prop where
  len : R.length = m + 1
  h : A.h = pack (m + 1) fun _ => 9223372036854775808
  o : A.o = pack (m + 1) fun _ => 1
  o' : A.o' = pack (m + 1) fun i => if i < m then 1 else 0
  l1 : A.pp.length = 8
  l2 : A.pn.length = 8
  l3 : A.qp.length = 8
  l4 : A.qn.length = 8
  sm : ∀ x ∈ A.pp ++ (A.pn ++ (A.qp ++ A.qn)), x < 18446744073709551616 ^ (m + 1) ∧ ∀ i < m + 1, lane x i ≤ 268435456
  lp : ∀ i < m + 1, 43 ≤ (P (R.getD i d)).length ∧ 43 ≤ (Q (R.getD i d)).length
  p : ∀ i < m + 1, ∀ l < 8, lane (A.pp.getD l 0) i = (P (R.getD i d)).getD l 0 ∧ lane (A.pn.getD l 0) i = (P (R.getD i d)).getD (35 + l) 0
  q : ∀ i < m, ∀ l < 8, lane (A.qp.getD l 0) i = (Q (R.getD i d)).getD l 0 ∧ lane (A.qn.getD l 0) i = (Q (R.getD i d)).getD (35 + l) 0
  q' : ∀ l < 8, lane (A.qp.getD l 0) m = 0 ∧ lane (A.qn.getD l 0) m = 0

theorem sml_sound {A : AX} {n x : ℕ} (ho : A.o = pack n fun _ => 1) (h : sml A n x = true) : x < 18446744073709551616 ^ n ∧ ∀ i < n, lane x i ≤ 268435456 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
  have a := lt_B rfl h1
  refine ⟨a, fun i hi => (small_of_land (b := 28) (by norm_num) a ?_ i hi).le⟩
  have h2 := Nat.eq_of_beq_eq_true h2
  rw [ho, ← geo_one] at h2
  exact h2
theorem axOK_sound {α : Type} {A : AX} {m : ℕ} {P Q : α → List ℕ} {d : α} {R : List α} (h : axOK A (m + 1) P Q d R = true) : GAX A m P Q d R := by
  simp -implicitDefEqProofs only [axOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩ := h
  have o := ones_B rfl h3
  have o1 := ones_B (n := m) rfl h4
  have key := fun i (hi : i < m + 1) => (Bool.and_eq_true ..).mp (allN_sound h10 i hi)
  have row := fun i (hi : i < m + 1) l (hl : l < 8) => (Bool.and_eq_true ..).mp (allN_sound ((Bool.and_eq_true ..).mp (key i hi).2).2 l hl)
  have cor := fun i (hi : i < m + 1) l (hl : l < 8) => (Bool.and_eq_true ..).mp (row i hi l hl).2
  refine ⟨Nat.eq_of_beq_eq_true h1, ?_, o, ?_, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8,
    fun x hx => sml_sound o (List.all_eq_true.mp h9 x hx), fun i hi => ⟨Nat.le_of_ble_eq_true (key i hi).1, Nat.le_of_ble_eq_true ((Bool.and_eq_true ..).mp (key i hi).2).1⟩,
    fun i hi l hl => ?_, fun i hi l hl => ?_, fun l hl => ?_⟩
  · rw [Nat.eq_of_beq_eq_true h2, o, Nat.mul_eq, pack_mul]
  · rw [o1, pack_last (by simp)]
    exact pack_congr fun i hi => by rw [if_pos hi]
  · have := (Bool.and_eq_true ..).mp (row i hi l hl).1
    exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩
  · have := cor i (by omega) l hl
    have c : Nat.ble (i + 2) (m + 1) = true := Nat.ble_eq.mpr (by omega)
    simp only [Nat.add_eq, c, cond_true] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩
  · have := cor m (by omega) l hl
    have c : Nat.ble (m + 2) (m + 1) = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    simp only [Nat.add_eq, c, cond_false] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

/-- Sums of a column list in one lane. -/
def dl (V W a b : List ℕ) (i : ℕ) : ℕ := dot a (V.map fun v => lane v i) + dot b (W.map fun v => lane v i)
theorem dl_pack {n : ℕ} {V W : List ℕ} (a b : List ℕ) (hV : ∀ x ∈ V, x < 18446744073709551616 ^ n) (hW : ∀ x ∈ W, x < 18446744073709551616 ^ n) :
    dot a V + dot b W = pack n (dl V W a b) := by
  rw [dot_pack a V hV, dot_pack b W hW, pack_add]; rfl
theorem dot_le' {i : ℕ} : ∀ (a V : List ℕ), (∀ v ∈ V, lane v i ≤ 268435456) → dot a (V.map fun v => lane v i) ≤ K.sum a * 268435456 := by
  intro a
  induction a with
  | nil => intro V _; simp [dot]
  | cons c a ih =>
    intro V hV
    cases V with
    | nil => simp [dot]
    | cons v V =>
      simp only [dot, K.sum, List.map_cons, Nat.mul_eq, Nat.add_eq]
      have h1 := ih V fun v h => hV v (List.mem_cons_of_mem _ h)
      have h2 := Nat.mul_le_mul_left c (hV v List.mem_cons_self)
      rw [Nat.add_mul]; omega
theorem getD_map_lane (V : List ℕ) (i l : ℕ) (hl : l < V.length) : (V.map fun v => lane v i).getD l 0 = lane (V.getD l 0) i := by
  simp [List.getD, hl]
theorem dl_eq {V W a b X : List ℕ} {i : ℕ} (ha : a.length = 8) (hb : b.length = 8) (hV : V.length = 8) (hW : W.length = 8) (hX : 43 ≤ X.length)
    (h : ∀ l < 8, lane (V.getD l 0) i = X.getD l 0 ∧ lane (W.getD l 0) i = X.getD (35 + l) 0) : dl V W a b i = dot (hl a b) X := by
  rw [dot_hl ha hX, dl]
  congr 1
  · refine dot_ext a _ _ (by simp [ha, hV]) (by omega) fun l hl => ?_
    rw [getD_map_lane V i l (by omega)]; exact (h l (by omega)).1
  · refine dot_ext b _ _ (by simp [hb, hW]) (by simp; omega) fun l hl => ?_
    rw [getD_map_lane W i l (by omega), getD_drop]; exact (h l (by omega)).2
theorem dl_zero {V W a b : List ℕ} {i : ℕ} (ha : a.length = 8) (hb : b.length = 8) (hV : V.length = 8) (hW : W.length = 8)
    (h : ∀ l < 8, lane (V.getD l 0) i = 0 ∧ lane (W.getD l 0) i = 0) : dl V W a b i = 0 := by
  have r : ∀ (a : List ℕ) (n : ℕ), dot a (List.replicate n 0) = 0 := by
    intro a
    induction a with
    | nil => intro n; simp [dot]
    | cons c a ih => intro n; cases n with
      | zero => simp [dot]
      | succ n => simp [List.replicate_succ, dot, ih n]
  rw [dl, dot_ext a _ (List.replicate 8 0) (by simp [ha, hV]) (by simp [ha]) fun l hl => by
      rw [getD_map_lane V i l (by omega), (h l (by omega)).1]; have : l < 8 := by omega
      interval_cases l <;> rfl,
    dot_ext b _ (List.replicate 8 0) (by simp [hb, hW]) (by simp [hb]) fun l hl => by
      rw [getD_map_lane W i l (by omega), (h l (by omega)).2]; have : l < 8 := by omega
      interval_cases l <;> rfl, r, r]
end T21.One
#print axioms T21.One.axOK_sound
#print axioms T21.One.dl_eq
#print axioms T21.One.dl_zero
