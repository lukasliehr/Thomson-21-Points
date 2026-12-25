import T21.TwoTable
import T21.TwoPackSound

/-! Soundness of the packed table. -/
noncomputable section
namespace T21.Two
open Finset

/-! ### Lengths and coefficients of products -/

theorem len_add (p q : Poly) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih => cases q with
    | nil => simp [add]
    | cons b q => simp only [add, List.length_cons, ih]; omega

theorem len_smul (c : ℤ) (p : Poly) : (smul c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [smul, ih]

theorem len_mul (p q : Poly) (hp : p ≠ []) (hq : q ≠ []) :
    (mul p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a p ih =>
    have q1 : 1 ≤ q.length := List.length_pos_iff.mpr hq
    rw [mul, len_add, len_smul, List.length_cons, List.length_cons]
    by_cases h : p = []
    · subst h; simp [mul]; omega
    · have := ih h; omega

theorem mul_ne_nil (a : ℤ) (p q : Poly) : mul (a :: p) q ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [mul, len_add, List.length_cons] at this; simp at this

theorem hom_len (a b d : ℤ) (l : Poly) :
    ((hom [a, b] [d, d] l).1.length ≤ l.length + 1) ∧ (hom [a, b] [d, d] l).2 ≠ [] ∧
      (hom [a, b] [d, d] l).2.length ≤ l.length + 1 := by
  induction l with
  | nil => simp [hom]
  | cons c l ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have w := len_mul [d, d] _ (by simp) i2
    simp only [List.length_cons, List.length_nil] at w
    refine ⟨?_, by simpa [hom] using mul_ne_nil d [d] _, w.trans (by rw [List.length_cons]; omega)⟩
    simp only [hom, len_add, len_smul, List.length_cons]
    by_cases h : (hom [a, b] [d, d] l).1 = []
    · have z : (mul [a, b] []).length = 2 := rfl
      rw [h, z]; omega
    · have u := len_mul [a, b] _ (by simp) h
      simp only [List.length_cons, List.length_nil] at u
      omega

def ppow (A : Poly) : ℕ → Poly
  | 0 => [1]
  | k + 1 => mul A (ppow A k)

theorem ppow_ne (a : ℤ) (A : Poly) (k : ℕ) : ppow (a :: A) k ≠ [] := by
  cases k with
  | zero => simp [ppow]
  | succ k => exact mul_ne_nil _ _ _

theorem ppow_len (a b : ℤ) (k : ℕ) : (ppow [a, b] k).length ≤ k + 1 := by
  induction k with
  | zero => simp [ppow]
  | succ k ih =>
    have := len_mul [a, b] (ppow [a, b] k) (by simp) (ppow_ne _ _ _)
    simp only [List.length_cons, List.length_nil] at this
    rw [ppow]; omega

theorem ppow_ev (A : Poly) (k : ℕ) (x : ℝ) : ev (ppow A k) x = ev A x ^ k := by
  induction k with
  | zero => simp [ppow]
  | succ k ih => rw [ppow, ev_mul, ih]; ring

theorem ppow_hor (X : ℤ) (A : Poly) (k : ℕ) : horI X (ppow A k) = horI X A ^ k := by
  induction k with
  | zero => simp [ppow, horI]
  | succ k ih => rw [ppow, horI_mul, ih]; ring

theorem ppow_nrm (A : Poly) (k : ℕ) : nrm (ppow A k) ≤ nrm A ^ k := by
  induction k with
  | zero => simp [ppow, nrm]
  | succ k ih => exact (nrm_mul _ _).trans (by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ ih)

def Nn (p : Poly) : Prop := ∀ c ∈ p, 0 ≤ c

theorem nn_add {p q : Poly} (hp : Nn p) (hq : Nn q) : Nn (add p q) := by
  induction p generalizing q with
  | nil => simpa [add] using hq
  | cons a p ih => cases q with
    | nil => simpa [add] using hp
    | cons b q =>
      intro c hc
      simp only [add, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact add_nonneg (hp a (by simp)) (hq b (by simp))
      · exact ih (fun c h => hp c (by simp [h])) (fun c h => hq c (by simp [h])) c hc

theorem nn_smul {a : ℤ} (ha : 0 ≤ a) {p : Poly} (hp : Nn p) : Nn (smul a p) := by
  induction p with
  | nil => simp [smul, Nn]
  | cons b p ih =>
    intro c hc
    simp only [smul, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact mul_nonneg ha (hp b (by simp))
    · exact ih (fun c h => hp c (by simp [h])) c hc

theorem nn_mul {p q : Poly} (hp : Nn p) (hq : Nn q) : Nn (mul p q) := by
  induction p with
  | nil => simp [mul, Nn]
  | cons a p ih =>
    refine nn_add (nn_smul (hp a (by simp)) hq) ?_
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact le_rfl
    · exact ih (fun c h => hp c (by simp [h])) c hc

theorem nn_ppow {A : Poly} (hA : Nn A) (k : ℕ) : Nn (ppow A k) := by
  induction k with
  | zero => simp [ppow, Nn]
  | succ k ih => exact nn_mul hA ih

/-! ### Digits -/

def horN (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + X * horN X l

theorem digs_hor {X q : ℕ} (l : List ℕ) (h : ∀ a ∈ l, a < X) :
    digs X q l.length (horN X l) = l.map (· / q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have a0 := h a (by simp)
    have X0 : 0 < X := by omega
    simp only [List.length_cons, digs, horN, List.map_cons, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt a0, Nat.add_mul_div_left _ _ X0, Nat.div_eq_of_lt a0, zero_add]
    rw [ih fun b hb => h b (by simp [hb])]

/-- The first `n` coefficients, moved by `H`. -/
def pad (H : ℤ) (n : ℕ) (p : Poly) : List ℕ := (List.range n).map fun i => (p.getD i 0 + H).toNat

theorem horN_range (X n : ℕ) (f : ℕ → ℕ) :
    horN X ((List.range n).map f) = ∑ i ∈ range n, f i * X ^ i := by
  induction n generalizing f with
  | zero => simp [horN]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, horN, ih, sum_range_succ', mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one]
    rw [add_comm]
    exact congrArg (· + f 0) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

theorem horI_sum (X : ℤ) (p : Poly) (n : ℕ) (h : p.length ≤ n) :
    horI X p = ∑ i ∈ range n, p.getD i 0 * X ^ i := by
  induction p generalizing n with
  | nil => simp [horI]
  | cons a p ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [horI, ih m (by simpa using h), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    exact congrArg (· + a) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

theorem ev_sum (p : Poly) (n : ℕ) (h : p.length ≤ n) (y : ℝ) :
    ev p y = ∑ i ∈ range n, y ^ i * (p.getD i 0 : ℝ) := by
  induction p generalizing n with
  | nil => simp
  | cons a p ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [ev_cons, ih m (by simpa using h), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul]
    rw [add_comm]
    exact congrArg (· + (a : ℝ)) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

theorem coef_le_nrm (p : Poly) (i : ℕ) : |p.getD i 0| ≤ nrm p := by
  induction p generalizing i with
  | nil => simp [nrm]
  | cons a p ih =>
    simp only [nrm, Nat.cast_add, Int.natCast_natAbs]
    cases i with
    | zero => simp
    | succ i =>
      have := ih i
      simp only [List.getD_cons_succ]
      have := abs_nonneg a
      omega

theorem horN_pad {X : ℕ} {H : ℤ} {n : ℕ} {p : Poly} (hl : p.length ≤ n) (hc : ∀ i, 0 ≤ p.getD i 0 + H) :
    (horN X (pad H n p) : ℤ) = horI X p + ∑ i ∈ range n, H * (X : ℤ) ^ i := by
  rw [pad, horN_range, horI_sum X p n hl, ← sum_add_distrib]
  push_cast
  exact sum_congr rfl fun i _ => by rw [Int.toNat_of_nonneg (hc i)]; ring

/-! ### Horner's rule with naturals -/

theorem shift_horner (M A B : ℕ) (X a b d : ℤ) (hA : horI X [a, b] = A) (hB : horI X [d, d] = B)
    (l : Poly) (h : bdL M l = true) :
    ((hN A (shiftL M l) (powL B l.length) : ℕ) : ℤ) =
      horI X (hom [a, b] [d, d] l).1 + M * hN A (List.replicate l.length 1) (powL B l.length) ∧
    horI X (hom [a, b] [d, d] l).2 = (B : ℤ) ^ l.length := by
  induction l with
  | nil => simp [shiftL, hN, hom, horI, powL]
  | cons c l ih =>
    simp only [bdL, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨i1, i2⟩ := ih h.2
    have c0 : 0 ≤ c + M := by omega
    have w : horI X (hom [a, b] [d, d] (c :: l)).2 = (B : ℤ) ^ (c :: l).length := by
      simp only [hom, horI_mul, i2, hB, List.length_cons]; ring
    refine ⟨?_, w⟩
    simp only [shiftL, List.length_cons, powL, hN, List.replicate_succ, hom, horI_add, horI_smul,
      horI_mul, hA, hB, i2]
    push_cast
    rw [i1, Int.toNat_of_nonneg c0]; ring

theorem hN_mono {A A' : ℕ} (h : A ≤ A') (l ws : List ℕ) : hN A l ws ≤ hN A' l ws := by
  induction l generalizing ws with
  | nil => simp [hN]
  | cons c l ih => cases ws with
    | nil => simp [hN]
    | cons w ws => simp only [hN]; exact Nat.add_le_add_left (Nat.mul_le_mul h (ih ws)) _

theorem hom_nrm (a b d : ℤ) (l : Poly) :
    nrm (hom [a, b] [d, d] l).1 ≤ hN (nrm [a, b]) (absL l) (powL (nrm [d, d]) l.length) ∧
      nrm (hom [a, b] [d, d] l).2 ≤ nrm [d, d] ^ l.length := by
  induction l with
  | nil => simp [hom, nrm, hN, absL]
  | cons c l ih =>
    obtain ⟨i1, i2⟩ := ih
    have w : nrm (hom [a, b] [d, d] (c :: l)).2 ≤ nrm [d, d] ^ (l.length + 1) := by
      simp only [hom]
      exact (nrm_mul _ _).trans (by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ i2)
    refine ⟨?_, by simpa using w⟩
    simp only [hom, absL, List.length_cons, powL, hN] at w ⊢
    refine (nrm_add _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [nrm_smul]; exact Nat.mul_le_mul_left _ w
    · exact (nrm_mul _ _).trans (Nat.mul_le_mul_left _ i1)

/-! ### Rows as points of a cone -/

def Row.l (r : Row) : Fin 4 → ℕ := ![r.l0, r.l1, r.l2, r.l3]
def Row.m (r : Row) : Fin 4 → ℕ := ![r.m0, r.m1, r.m2, r.m3]

/-- The values `a` and `w` are, up to the rounding, nonnegative combinations of the rows. -/
def Cone (T : List Row) (q1 q2 K : ℕ) (a w : Fin 4 → ℝ) : Prop :=
  ∃ (n : ℕ) (γ : ℕ → ℝ) (ρ : ℕ → Row), (∀ i < n, 0 ≤ γ i ∧ ρ i ∈ T) ∧ ∀ j,
    (∑ i ∈ range n, γ i * (q1 * (((ρ i).l j : ℝ) - K)) ≤ a j) ∧
    (∑ i ∈ range n, γ i * (q2 * ((ρ i).m j : ℝ)) ≤ w j) ∧
    (w j ≤ ∑ i ∈ range n, γ i * (q2 * (((ρ i).m j : ℝ) + 1)))

/-- The test of two rows. -/
def Good (K : ℕ) (r s : Row) : Prop :=
  K * ((∑ j, r.m j) + (∑ j, s.m j) + 8) ≤ ∑ j, (r.l j * s.m j + r.m j * s.l j)

theorem cone_half {T T' : List Row} {q1 q2 K : ℕ} {a w' : Fin 4 → ℝ}
    {n : ℕ} {γ : ℕ → ℝ} {ρ : ℕ → Row} (h : ∀ i < n, 0 ≤ γ i ∧ ρ i ∈ T)
    {n' : ℕ} {γ' : ℕ → ℝ} {ρ' : ℕ → Row} (h' : ∀ i < n', 0 ≤ γ' i ∧ ρ' i ∈ T') (j : Fin 4)
    (h1 : ∑ i ∈ range n, γ i * (q1 * (((ρ i).l j : ℝ) - K)) ≤ a j)
    (h2 : ∑ i ∈ range n', γ' i * (q2 * ((ρ' i).m j : ℝ)) ≤ w' j)
    (h3 : w' j ≤ ∑ i ∈ range n', γ' i * (q2 * (((ρ' i).m j : ℝ) + 1))) :
    ∑ i ∈ range n, ∑ k ∈ range n', γ i * γ' k * (q1 * q2 *
      (((ρ i).l j : ℝ) * (ρ' k).m j - K * ((ρ' k).m j + 1))) ≤ a j * w' j := by
  have w0 : 0 ≤ w' j := le_trans (sum_nonneg fun k hk =>
    mul_nonneg (h' k (mem_range.mp hk)).1 (by positivity)) h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 w0)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have g0 := (h i (mem_range.mp hi)).1
  have a1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) ((ρ i).l j))
  have a2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) K)
  have e : ∑ k ∈ range n', γ i * γ' k * (q1 * q2 *
      (((ρ i).l j : ℝ) * (ρ' k).m j - K * ((ρ' k).m j + 1))) = γ i * q1 *
      (((ρ i).l j : ℝ) * (∑ k ∈ range n', γ' k * (q2 * ((ρ' k).m j : ℝ))) -
        K * ∑ k ∈ range n', γ' k * (q2 * (((ρ' k).m j : ℝ) + 1))) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (sub_le_sub a1 a2) (mul_nonneg g0 (Nat.cast_nonneg (α := ℝ) q1))
  linarith

theorem cone_pos {T T' : List Row} {q1 q2 K : ℕ} (hT : ∀ r ∈ T, ∀ s ∈ T', Good K r s)
    {a w a' w' : Fin 4 → ℝ} (h : Cone T q1 q2 K a w) (h' : Cone T' q1 q2 K a' w') :
    0 ≤ ∑ j, (a j * w' j + w j * a' j) := by
  obtain ⟨n, γ, ρ, g, k⟩ := h
  obtain ⟨n', γ', ρ', g', k'⟩ := h'
  have A := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 4))) =>
    cone_half (T := T) (T' := T') g g' j (k j).1 (k' j).2.1 (k' j).2.2
  have B := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 4))) =>
    cone_half (T := T') (T' := T) g' g j (k' j).1 (k j).2.1 (k j).2.2
  have C := add_le_add A B
  rw [← sum_add_distrib] at C
  refine le_trans ?_ (C.trans_eq (by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring))
  have swap : ∀ j : Fin 4, ∑ i ∈ range n', ∑ k ∈ range n, γ' i * γ k * ((q1 : ℝ) * q2 *
      (((ρ' i).l j : ℝ) * (ρ k).m j - K * ((ρ k).m j + 1))) = ∑ k ∈ range n, ∑ i ∈ range n',
      γ' i * γ k * ((q1 : ℝ) * q2 * (((ρ' i).l j : ℝ) * (ρ k).m j - K * ((ρ k).m j + 1))) :=
    fun j => sum_comm
  simp only [swap, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_nonneg fun i hi => ?_
  rw [sum_comm]
  refine sum_nonneg fun k hk => ?_
  have q := hT _ (g i (mem_range.mp hi)).2 _ (g' k (mem_range.mp hk)).2
  have q' : (K : ℝ) * ((∑ j, ((ρ i).m j : ℝ)) + (∑ j, ((ρ' k).m j : ℝ)) + 8) ≤
      ∑ j, (((ρ i).l j : ℝ) * (ρ' k).m j + (ρ i).m j * (ρ' k).l j) := by exact_mod_cast q
  have e : ∑ j : Fin 4, (γ i * γ' k * ((q1 : ℝ) * q2 *
        (((ρ i).l j : ℝ) * (ρ' k).m j - K * ((ρ' k).m j + 1))) +
      γ' k * γ i * ((q1 : ℝ) * q2 * (((ρ' k).l j : ℝ) * (ρ i).m j - K * ((ρ i).m j + 1)))) =
      γ i * γ' k * (q1 * q2) * ((∑ j, (((ρ i).l j : ℝ) * (ρ' k).m j + (ρ i).m j * (ρ' k).l j)) -
        K * ((∑ j, ((ρ i).m j : ℝ)) + (∑ j, ((ρ' k).m j : ℝ)) + 8)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_nonneg (g i (mem_range.mp hi)).1 (g' k (mem_range.mp hk)).1)
    (by positivity)) (by linarith)

/-! ### Lanes -/

theorem col_hor (Y : ℕ) (f : Row → ℕ) (t : List Row) : col Y f t = horN Y (t.map f) := by
  induction t with
  | nil => rfl
  | cons r t ih => simp [col, horN, ih]

theorem col_add (Y : ℕ) (f g : Row → ℕ) (t : List Row) :
    col Y f t + col Y g t = col Y (fun r => f r + g r) t := by
  induction t with
  | nil => rfl
  | cons r t ih => simp only [col, ← ih]; ring

theorem col_mul (Y c : ℕ) (f : Row → ℕ) (t : List Row) :
    c * col Y f t = col Y (fun r => c * f r) t := by
  induction t with
  | nil => rfl
  | cons r t ih => simp only [col, ← ih]; ring

theorem col_sub (Y : ℕ) (f g : Row → ℕ) (t : List Row) (h : ∀ r ∈ t, g r ≤ f r) :
    col Y f t - col Y g t = col Y (fun r => f r - g r) t := by
  have e : col Y f t = col Y (fun r => f r - g r) t + col Y g t := by
    induction t with
    | nil => rfl
    | cons r t ih =>
      have a := h r (by simp)
      have b := ih fun s hs => h s (by simp [hs])
      simp only [col, b]
      have : f r = f r - g r + g r := by omega
      nth_rewrite 1 [this]; ring
  omega

theorem land_step (v a b A B : ℕ) (ha : a < 2 * 2^v) (hb : b < 2 * 2^v) :
    Nat.land (a + 2 * 2^v * A) (b + 2 * 2^v * B) = Nat.land a b + 2 * 2^v * Nat.land A B := by
  have p : 2 * 2^v = 2^(v+1) := by ring
  rw [p] at ha hb ⊢
  change (a + 2^(v+1) * A) &&& (b + 2^(v+1) * B) = (a &&& b) + 2^(v+1) * (A &&& B)
  have c : (a &&& b) < 2^(v+1) := lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, add_comm a, add_comm b, add_comm (a &&& b),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ c]
  split_ifs <;> rw [Nat.testBit_and]

theorem land_col (v : ℕ) (g : Row → ℕ) (t : List Row) (h : ∀ r ∈ t, g r < 2 * 2^v)
    (e : Nat.land (col (2 * 2^v) g t) (col (2 * 2^v) (fun _ => 2^v) t) = col (2 * 2^v) (fun _ => 2^v) t) :
    ∀ r ∈ t, 2^v ≤ g r := by
  have P : 0 < 2^v := by positivity
  induction t with
  | nil => simp
  | cons r t ih =>
    simp only [col] at e
    rw [land_step v _ _ _ _ (h r (by simp)) (by omega)] at e
    have c : Nat.land (g r) (2^v) ≤ 2^v := Nat.and_le_right
    have e1 : Nat.land (g r) (2^v) = 2^v := by
      have := congrArg (· % (2 * 2^v)) e
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have e2 : Nat.land (col (2 * 2^v) g t) (col (2 * 2^v) (fun _ => 2^v) t) =
        col (2 * 2^v) (fun _ => 2^v) t := by
      rw [e1] at e
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * 2^v) (Nat.add_left_cancel e)
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact e1.symm.le.trans Nat.and_le_left
    · exact ih (fun s hs => h s (by simp [hs])) e2 s hs

/-- The sizes of the entries. -/
def Bdd (L Q : ℕ) (r : Row) : Prop := ∀ j, r.l j ≤ L ∧ r.m j ≤ Q

theorem rowOk_sound {v K Q : ℕ} {t : List Row} (ht : ∀ s ∈ t, Bdd (2 * K) Q s) {r : Row}
    (hr : Bdd (2 * K) Q r) (big : 16 * (2 * K) * (Q + 1) < 2^v)
    (h : rowOk (lanes (2 * 2^v) t) (2^v * (lanes (2 * 2^v) t).one) K
      (K * ((lanes (2 * 2^v) t).M0 + (lanes (2 * 2^v) t).M1 +
        ((lanes (2 * 2^v) t).M2 + (lanes (2 * 2^v) t).M3))) r = true) :
    ∀ s ∈ t, Good K r s := by
  have h' := Nat.eq_of_beq_eq_true h
  simp only [lanes, col_mul, col_add, mul_one] at h'
  have b : ∀ s ∈ t, K * (r.m0 + r.m1 + (r.m2 + r.m3) + 8) * 1 +
      K * (s.m0 + s.m1 + (s.m2 + s.m3)) ≤ 2^v := by
    intro s hs
    have a0 := (hr 0).2; have a1 := (hr 1).2; have a2 := (hr 2).2; have a3 := (hr 3).2
    have b0 := (ht s hs 0).2; have b1 := (ht s hs 1).2; have b2 := (ht s hs 2).2; have b3 := (ht s hs 3).2
    simp only [Row.m, Matrix.cons_val] at a0 a1 a2 a3 b0 b1 b2 b3
    calc _ = K * (r.m0 + r.m1 + (r.m2 + r.m3) + 8 + (s.m0 + s.m1 + (s.m2 + s.m3))) := by ring
      _ ≤ K * (8 * (Q + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 * (2 * K) * (Q + 1) := by nlinarith
      _ ≤ _ := big.le
  simp only [mul_one] at b
  rw [col_sub _ _ _ _ (fun s hs => le_trans (b s hs) (Nat.le_add_left _ _))] at h'
  have c := land_col v _ t (fun s hs => by
    have a : ∀ x y, x ≤ 2 * K → y ≤ Q → x * y ≤ 2 * K * Q := fun x y => Nat.mul_le_mul
    have x0 := hr 0; have x1 := hr 1; have x2 := hr 2; have x3 := hr 3
    have y0 := ht s hs 0; have y1 := ht s hs 1; have y2 := ht s hs 2; have y3 := ht s hs 3
    simp only [Row.m, Row.l, Matrix.cons_val] at x0 x1 x2 x3 y0 y1 y2 y3
    have z0 := a _ _ x0.1 y0.2; have z1 := a _ _ x1.1 y1.2
    have z2 := a _ _ x2.1 y2.2; have z3 := a _ _ x3.1 y3.2
    have u0 := a _ _ y0.1 x0.2; have u1 := a _ _ y1.1 x1.2
    have u2 := a _ _ y2.1 x2.2; have u3 := a _ _ y3.1 x3.2
    rw [mul_comm] at u0 u1 u2 u3
    have g : 8 * (2 * K * Q) ≤ 16 * (2 * K) * (Q + 1) := by nlinarith
    omega) h'
  intro s hs
  have d := c s hs
  have b' := b s hs
  simp only [Good, Row.l, Row.m, Fin.sum_univ_four, Matrix.cons_val]
  have e : K * (r.m0 + r.m1 + r.m2 + r.m3 + (s.m0 + s.m1 + s.m2 + s.m3) + 8) =
      K * (r.m0 + r.m1 + (r.m2 + r.m3) + 8) + K * (s.m0 + s.m1 + (s.m2 + s.m3)) := by ring
  rw [e]
  omega

theorem allOk_sound {T : Lanes} {Z K S : ℕ} {l : List Row} (h : allOk T Z K S l = true) :
    ∀ r ∈ l, rowOk T Z K S r = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [allOk, Bool.and_eq_true] at h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact ih h.2 r hr

end T21.Two
