module

public import CAP.PSD.Gram
public import CAP.PSD.Sound
public import CAP.Core.PackedMul
public import Mathlib.Tactic.LinearCombination

/-!
# E2 for a matrix of the form `K BᵀB - γ I`: soundness

`colEntry wc β cols r j` is the entry `B r j` of the matrix whose columns are the packed numbers of `cols`.
`gram_entry`: if `gramB` accepts, the matrix `gram P rows` of the checker of E2 is `K BᵀB - γ I`.
`singular_bound`: if moreover `check P rows cols'` holds, then `γ ∑ v_i² ≤ K ∑_r (∑_j B r j v_j)²` for every real
vector `v`.
-/

@[expose] public section

namespace CAP.PSD

open Finset

theorem frcP_eq {α : Type} (v : ℕ) (F : ℕ → α) : frcP v F = F v := rfl

/-- The entry `B r j`: slot `r` of column `j`, minus the offset. -/
def colEntry (wc β : ℕ) (cols : List ℕ) (r j : ℕ) : ℤ := (slot wc (cols.getD j 0) r : ℤ) - β

/-! ## The reverse and the scalar product -/

theorem revP_eq (w x : ℕ) : ∀ n : ℕ, revP w x n = packSum w n (fun i => slot w x (n - 1 - i)) := by
  intro n
  induction n with
  | zero => show (0 : ℕ) = _; rw [packSum_zero]
  | succ n ih =>
    show revP w x n <<< w + slot w x n = _
    rw [ih, packSum_succ, Nat.shiftLeft_eq]
    have e : packSum w n (fun j => slot w x (n + 1 - 1 - (j + 1))) = packSum w n (fun i => slot w x (n - 1 - i)) :=
      packSum_congr w n (fun j _ => by
        show slot w x (n + 1 - 1 - (j + 1)) = slot w x (n - 1 - j)
        congr 1
        omega)
    rw [e]
    show _ = slot w x (n + 1 - 1 - 0) + _
    rw [Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- The scalar product of the slots of two packed numbers with `n` slots below `2 ^ m`. -/
theorem dotP_eq (w n m nb x y : ℕ) (hn : 0 < n) (hnb : n < 2 ^ nb) (hw : 2 * m + nb ≤ w)
    (hx : x < 2 ^ (w * n))
    (hxs : ∀ i, i < n → slot w x i < 2 ^ m) (hys : ∀ i, i < n → slot w y i < 2 ^ m) :
    dotP w n x (revP w y n) = ∑ i ∈ range n, slot w x i * slot w y i := by
  show slot w (x * revP w y n) (n - 1) = _
  rw [revP_eq]
  nth_rewrite 1 [← packSum_slot w n x hx]
  have hB : n * 2 ^ (2 * m) ≤ 2 ^ w := by
    calc n * 2 ^ (2 * m) ≤ 2 ^ nb * 2 ^ (2 * m) := Nat.mul_le_mul_right _ hnb.le
      _ = 2 ^ (2 * m + nb) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [slot_mul_packSum w n _ _ (2 ^ (2 * m)) hn (Nat.two_pow_pos _) hB (fun i j hi hj => by
    have h1 := hxs i hi
    have h2 := hys (n - 1 - j) (by omega)
    calc slot w x i * slot w y (n - 1 - j) < 2 ^ m * 2 ^ m := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul])]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  show slot w x i * slot w y (n - 1 - (n - 1 - i)) = _
  congr 2
  omega

/-- The sum of the slots, as a scalar product with the vector of ones. -/
theorem dotP_ones (w n m nb x : ℕ) (hn : 0 < n) (hnb : n < 2 ^ nb) (hw : 2 * m + nb ≤ w) (hx : x < 2 ^ (w * n))
    (hxs : ∀ i, i < n → slot w x i < 2 ^ m) : dotP w n x (ones w n) = ∑ i ∈ range n, slot w x i := by
  show slot w (x * ones w n) (n - 1) = _
  have hw0 : 0 < w := by
    have : 0 < nb := by
      rcases Nat.eq_zero_or_pos nb with h | h
      · rw [h] at hnb
        omega
      · exact h
    omega
  rw [ones_eq w n hw0]
  nth_rewrite 1 [← packSum_slot w n x hx]
  have hB : n * 2 ^ (2 * m) ≤ 2 ^ w := by
    calc n * 2 ^ (2 * m) ≤ 2 ^ nb * 2 ^ (2 * m) := Nat.mul_le_mul_right _ hnb.le
      _ = 2 ^ (2 * m + nb) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [slot_mul_packSum w n _ _ (2 ^ (2 * m)) hn (Nat.two_pow_pos _) hB (fun i j hi _ => by
    have h1 := hxs i hi
    rw [mul_one]
    exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact sum_congr rfl fun i _ => mul_one _

/-- The test of a column. -/
theorem colOk_sound (w n m c : ℕ) (hm : m ≤ w) (hw : 0 < w) (h : colOk w n m c = true) :
    c < 2 ^ (w * n) ∧ ∀ i, i < n → slot w c i < 2 ^ m := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1' : c < 2 ^ (w * n) := by
    have : c < 1 <<< (w * n) := Nat.blt_eq.mp h1
    rwa [Nat.one_shiftLeft] at this
  refine ⟨h1', ?_⟩
  have h2' : c &&& ((2 ^ w - 2 ^ m) * ones w n) = 0 := by
    have : c &&& ((1 <<< w - 1 <<< m) * ones w n) = 0 := Nat.eq_of_beq_eq_true h2
    rwa [Nat.one_shiftLeft, Nat.one_shiftLeft] at this
  rw [ones_eq w n hw] at h2'
  nth_rewrite 1 [← packSum_slot w n c h1'] at h2'
  exact slots_lt_of_and_hi w m n (slot w c) hm (fun j _ => slot_lt w c j) h2'

theorem colsOk_sound (w n m : ℕ) : ∀ l : List ℕ, colsOk w n m l = true →
    ∀ p, p < l.length → colOk w n m (l.getD p 0) = true := by
  intro l
  induction l with
  | nil => intro _ p hp; exact absurd hp (Nat.not_lt_zero p)
  | cons c cs ih =>
    intro h p hp
    have h' : (colOk w n m c && colsOk w n m cs) = true := h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
    cases p with
    | zero => simpa using h1
    | succ p =>
      rw [List.getD_cons_succ]
      exact ih h2 p (by simpa using hp)

theorem lenL_eq : ∀ l : List ℕ, lenL l = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons c cs ih => show Nat.succ (lenL cs) = _; rw [ih]; rfl

/-! ## The lists -/

/-- The triple of a column. -/
noncomputable def tripleOf (w n c : ℕ) : ℕ × ℕ × ℕ := (c, revP w c n, dotP w n c (ones w n))

theorem withTriples_eq {α : Type} (w n : ℕ) : ∀ (cols : List ℕ) (k : List (ℕ × ℕ × ℕ) → α),
    withTriples w n cols k = k (cols.map (tripleOf w n)) := by
  intro cols
  induction cols with
  | nil => intro k; rfl
  | cons c cs ih =>
    intro k
    show withTriples w n cs (fun l => frcP (revP w c n) (fun r => frcP (dotP w n c (ones w n))
      (fun t => k ((c, r, t) :: l)))) = _
    rw [ih]
    rfl

theorem getD_map_tripleOf (w n : ℕ) : ∀ (l : List ℕ) (k : ℕ),
    (l.map (tripleOf w n)).getD k (tripleOf w n 0) = tripleOf w n (l.getD k 0) := by
  intro l
  induction l with
  | nil => intro k; rfl
  | cons c cs ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      exact ih k

theorem rowT_sound (wr rows : ℕ) (t : ℕ × ℕ × ℕ → ℕ → Bool) (d : ℕ × ℕ × ℕ) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (off : ℕ), rowT wr rows t l off = true →
      ∀ k, k < l.length → t (l.getD k d) (slot wr rows (off + k)) = true := by
  intro l
  induction l with
  | nil => intro off _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons y ys ih =>
    intro off h k hk
    have h' : (t y (slot wr rows off) && rowT wr rows t ys (off + 1)) = true := h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
    cases k with
    | zero => simpa using h1
    | succ k =>
      have h3 := ih (off + 1) h2 k (by simpa using hk)
      rw [List.getD_cons_succ]
      have e : off + (k + 1) = off + 1 + k := by omega
      rw [e]
      exact h3

theorem triOff_succ_succ (m p : ℕ) : triOff (m + 1) (p + 1) = (m + 1) + triOff m p := by
  unfold triOff
  rw [sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_add_right]
  omega

theorem gramGo_sound (wr rows : ℕ) (dg : ℕ × ℕ × ℕ → ℕ → Bool) (og : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℕ → Bool)
    (d : ℕ × ℕ × ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (off : ℕ), gramGo wr rows dg og l l.length off = true →
      ∀ p q, p ≤ q → q < l.length →
        (p = q → dg (l.getD p d) (slot wr rows (off + triOff l.length p)) = true) ∧
        (p < q → og (l.getD p d) (l.getD q d) (slot wr rows (off + triOff l.length p + (q - p))) = true) := by
  intro l
  induction l with
  | nil => intro off _ p q _ hq; exact absurd hq (Nat.not_lt_zero q)
  | cons x rest ih =>
    intro off h p q hpq hq
    have h' : (dg x (slot wr rows off) && rowT wr rows (og x) rest (off + 1)
        && gramGo wr rows dg og rest rest.length (off + (rest.length + 1))) = true := h
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    cases p with
    | zero =>
      rw [triOff_zero, Nat.add_zero]
      refine ⟨fun e => ?_, fun hlt => ?_⟩
      · simpa using h1
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have h4 := rowT_sound wr rows (og x) d rest (off + 1) h2 q' (by simpa using hq)
        rw [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
        have e : off + (q' + 1) = off + 1 + q' := by omega
        rw [e]
        exact h4
    | succ p =>
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have h5 := ih (off + (rest.length + 1)) h3 p q' (by omega) (by simpa using hq)
      rw [List.getD_cons_succ, List.getD_cons_succ, List.length_cons, triOff_succ_succ]
      have e1 : off + (rest.length + 1 + triOff rest.length p) = off + (rest.length + 1) + triOff rest.length p := by
        omega
      have e2 : q' + 1 - (p + 1) = q' - p := by omega
      rw [e1, e2]
      exact ⟨fun e => h5.1 (by omega), fun hlt => h5.2 (by omega)⟩

/-! ## The entries -/

theorem sum_offset (n : ℕ) (f g : ℕ → ℕ) (β : ℕ) :
    ∑ r ∈ range n, ((f r : ℤ) - β) * ((g r : ℤ) - β)
      = ((∑ r ∈ range n, f r * g r : ℕ) : ℤ) + n * (β * β)
        - β * (((∑ r ∈ range n, f r : ℕ) : ℤ) + ((∑ r ∈ range n, g r : ℕ) : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    push_cast
    ring

/-- **The entries of the stored matrix.** If the test accepts, the entry `(p, q)`, `p ≤ q`, of the data of the
checker of E2 is `K ∑ r, B r p * B r q`, minus `γ` and halved on the diagonal. -/
theorem gram_entry {P : Params} {wc m K β γ : ℕ} {cols : List ℕ} {rows : ℕ}
    (h : gramB P wc m K β γ cols rows = true) (p q : ℕ) (hpq : p ≤ q) (hq : q < P.n) :
    (if p = q then 2 * dataEntry P rows p q else dataEntry P rows p q)
      = K * ∑ r ∈ range P.n, colEntry wc β cols r p * colEntry wc β cols r q - (if p = q then (γ : ℤ) else 0) := by
  have h' : (Nat.beq (lenL cols) P.n && Nat.ble 1 P.n && Nat.ble 1 P.a && Nat.blt P.n (Nat.shiftLeft 1 P.nb) &&
      Nat.ble (Nat.add (Nat.mul 2 m) P.nb) wc && colsOk wc P.n m cols &&
      gramGo P.w rows (diagT wc P.n K β (Nat.mul P.n (Nat.mul β β)) (Nat.shiftLeft 1 (Nat.sub P.a 1)) γ)
        (offT wc P.n K β (Nat.mul P.n (Nat.mul β β)) (Nat.shiftLeft 1 (Nat.sub P.a 1)))
        (cols.map (tripleOf wc P.n)) P.n 0) = true := by
    have h0 := h
    unfold gramB at h0
    rw [withTriples_eq] at h0
    exact h0
  obtain ⟨h6, hgo⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨h5, hcols⟩ := Bool.and_eq_true_iff.mp h6
  obtain ⟨h4, hw⟩ := Bool.and_eq_true_iff.mp h5
  obtain ⟨h3, hnb⟩ := Bool.and_eq_true_iff.mp h4
  obtain ⟨h2, ha⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨hlen, hn⟩ := Bool.and_eq_true_iff.mp h2
  have hlen' : cols.length = P.n := by rw [← lenL_eq]; exact Nat.eq_of_beq_eq_true hlen
  have hn' : 0 < P.n := Nat.le_of_ble_eq_true hn
  have ha' : 1 ≤ P.a := Nat.le_of_ble_eq_true ha
  have hnb' : P.n < 2 ^ P.nb := by
    have : P.n < 1 <<< P.nb := Nat.blt_eq.mp hnb
    rwa [Nat.one_shiftLeft] at this
  have hw' : 2 * m + P.nb ≤ wc := Nat.le_of_ble_eq_true hw
  have hw0 : 0 < wc := by
    have : 0 < P.nb := by
      rcases Nat.eq_zero_or_pos P.nb with h0 | h0
      · rw [h0] at hnb'
        omega
      · exact h0
    omega
  have hcol : ∀ k, k < P.n → cols.getD k 0 < 2 ^ (wc * P.n) ∧ ∀ i, i < P.n → slot wc (cols.getD k 0) i < 2 ^ m :=
    fun k hk => colOk_sound wc P.n m _ (by omega) hw0 (colsOk_sound wc P.n m cols hcols k (by omega))
  have hll : (cols.map (tripleOf wc P.n)).length = P.n := by rw [List.length_map, hlen']
  have hgo' : gramGo P.w rows (diagT wc P.n K β (Nat.mul P.n (Nat.mul β β)) (Nat.shiftLeft 1 (Nat.sub P.a 1)) γ)
      (offT wc P.n K β (Nat.mul P.n (Nat.mul β β)) (Nat.shiftLeft 1 (Nat.sub P.a 1)))
      (cols.map (tripleOf wc P.n)) (cols.map (tripleOf wc P.n)).length 0 = true := by
    rw [hll]
    exact hgo
  have hg := gramGo_sound P.w rows _ _ (tripleOf wc P.n 0) (cols.map (tripleOf wc P.n)) 0 hgo' p q hpq
    (by rw [hll]; exact hq)
  rw [hll, Nat.zero_add, getD_map_tripleOf, getD_map_tripleOf] at hg
  have hp : p < P.n := by omega
  obtain ⟨hpx, hps⟩ := hcol p hp
  obtain ⟨hqx, hqs⟩ := hcol q hq
  have hτp := dotP_ones wc P.n m P.nb _ hn' hnb' hw' hpx hps
  have hτq := dotP_ones wc P.n m P.nb _ hn' hnb' hw' hqx hqs
  have hD := dotP_eq wc P.n m P.nb _ (cols.getD q 0) hn' hnb' hw' hpx hps hqs
  have hS := sum_offset P.n (slot wc (cols.getD p 0)) (slot wc (cols.getD q 0)) β
  have hhalf : Nat.shiftLeft 1 (Nat.sub P.a 1) = 2 ^ (P.a - 1) := Nat.one_shiftLeft _
  unfold colEntry dataEntry
  rw [hS, ← hτp, ← hτq, ← hD]
  by_cases e : p = q
  · subst e
    rw [if_pos rfl, if_pos rfl, Nat.sub_self]
    have ht := Nat.eq_of_beq_eq_true (hg.1 rfl)
    have ht' : 2 * triEnt P.w P.n rows p 0 + K * (β * (dotP wc P.n (cols.getD p 0) (ones wc P.n)
        + dotP wc P.n (cols.getD p 0) (ones wc P.n))) + γ
        = 2 * 2 ^ (P.a - 1) + K * (dotP wc P.n (cols.getD p 0) (revP wc (cols.getD p 0) P.n) + P.n * (β * β)) := by
      rw [← hhalf]
      exact ht
    zify at ht'
    linear_combination ht'
  · rw [if_neg e, if_neg e, sub_zero]
    have ht := Nat.eq_of_beq_eq_true (hg.2 (by omega))
    have ht' : triEnt P.w P.n rows p (q - p) + K * (β * (dotP wc P.n (cols.getD p 0) (ones wc P.n)
        + dotP wc P.n (cols.getD q 0) (ones wc P.n)))
        = 2 ^ (P.a - 1) + K * (dotP wc P.n (cols.getD p 0) (revP wc (cols.getD q 0) P.n) + P.n * (β * β)) := by
      rw [← hhalf]
      exact ht
    zify at ht'
    linear_combination ht'

/-- **The matrix of the checker of E2 is `K BᵀB - γ I`.** -/
theorem gram_eq {P : Params} {wc m K β γ : ℕ} {cols : List ℕ} {rows : ℕ}
    (h : gramB P wc m K β γ cols rows = true) (i j : Fin P.n) :
    gram P rows i j = K * ∑ r ∈ range P.n, colEntry wc β cols r i * colEntry wc β cols r j
      - (if i = j then (γ : ℤ) else 0) := by
  unfold gram
  by_cases e : i = j
  · subst e
    have h1 := gram_entry h i i (le_refl _) i.isLt
    rw [if_pos rfl, if_pos rfl] at h1
    rw [if_pos rfl, if_pos rfl]
    exact h1
  · have ne : (i : ℕ) ≠ j := fun h' => e (Fin.ext h')
    rw [if_neg e, if_neg e, sub_zero]
    by_cases hlt : i < j
    · have h1 := gram_entry h i j (le_of_lt hlt) j.isLt
      rw [if_neg ne, if_neg ne, sub_zero] at h1
      rw [if_pos hlt]
      exact h1
    · have hji : (j : ℕ) < i := by
        have : ¬ (i : ℕ) < j := hlt
        omega
      have h1 := gram_entry h j i hji.le i.isLt
      rw [if_neg (ne_of_lt hji), if_neg (ne_of_lt hji), sub_zero] at h1
      rw [if_neg hlt, h1]
      congr 1
      exact sum_congr rfl fun r _ => mul_comm _ _

open Matrix in
theorem quad_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * G i j * x j := by
  have e : ∑ i, ∑ j, x i * G i j * x j = star x ⬝ᵥ G *ᵥ x := by
    simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, Finset.mul_sum, mul_assoc]
  rw [e]
  by_cases hx : x = 0
  · subst hx
    simp
  · exact (hG.dotProduct_mulVec_pos hx).le

/-- **A lower bound for the least singular value.** If the test `gramB` accepts the columns of `B` and the
checker of E2 accepts the stored matrix, then `γ ∑ i, v_i² ≤ K ∑ r, (∑ j, B r j * v_j)²` for every real vector. -/
theorem singular_bound {P : Params} {wc m K β γ : ℕ} {cols : List ℕ} {rows lc : ℕ}
    (hg : gramB P wc m K β γ cols rows = true) (hc : check P rows lc = true) (v : Fin P.n → ℝ) :
    (γ : ℝ) * ∑ i, v i ^ 2
      ≤ K * ∑ r : Fin P.n, (∑ j : Fin P.n, (colEntry wc β cols r j : ℝ) * v j) ^ 2 := by
  have hq := quad_nonneg _ (check_sound P rows lc hc) v
  have h1 : ∀ i j : Fin P.n, v i * ((gram P rows).map (Int.cast : ℤ → ℝ)) i j * v j
      = K * ∑ r : Fin P.n, ((colEntry wc β cols r i : ℝ) * v i) * ((colEntry wc β cols r j : ℝ) * v j)
        - (if i = j then (γ : ℝ) * (v i * v j) else 0) := by
    intro i j
    rw [Matrix.map_apply, gram_eq hg i j]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun r => (colEntry wc β cols r i : ℝ) * (colEntry wc β cols r j : ℝ)) P.n]
    have e1 : ∀ S d : ℝ, v i * (K * S - d) * v j = K * (S * (v i * v j)) - d * (v i * v j) := by
      intro S d
      ring
    rw [e1, Finset.sum_mul]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    · split_ifs <;> simp
  have key : ∑ i, ∑ j, v i * ((gram P rows).map (Int.cast : ℤ → ℝ)) i j * v j
      = K * ∑ r : Fin P.n, (∑ j : Fin P.n, (colEntry wc β cols r j : ℝ) * v j) ^ 2 - γ * ∑ i, v i ^ 2 := by
    simp only [h1, Finset.sum_sub_distrib]
    congr 1
    · simp only [← Finset.mul_sum]
      congr 1
      have e2 : ∀ x : Fin P.n, ∑ y : Fin P.n, ∑ r : Fin P.n,
            ((colEntry wc β cols r x : ℝ) * v x) * ((colEntry wc β cols r y : ℝ) * v y)
          = ∑ r : Fin P.n, ∑ y : Fin P.n,
            ((colEntry wc β cols r x : ℝ) * v x) * ((colEntry wc β cols r y : ℝ) * v y) :=
        fun x => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun x _ => e2 x), Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq, Finset.sum_mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
      ring
  rw [key] at hq
  linarith

end CAP.PSD
