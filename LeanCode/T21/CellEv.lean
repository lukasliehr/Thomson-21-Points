import T21.PackPsd
import Mathlib.Tactic.FieldSimp

/-! **Packed matrices of order 64 with entries of both signs**: the number `ev M` of a matrix, its value `U M v` (only the upper triangle counts), and the
test of `T21/PackPsd.lean` for them. -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd

/-- The number of a matrix: the lane `64 r + s` of width 94 for the entry `(r, s)`. -/
def ev (M : ℕ → ℕ → ℤ) : ℤ := ∑ r ∈ range 64, ∑ s ∈ range 64, M r s * 2 ^ (94 * (64 * r + s))
/-- The value of the quadratic form of the upper triangle. -/
noncomputable def U (M : ℕ → ℕ → ℤ) (v : ℕ → ℝ) : ℝ := ∑ r ∈ range 64, ∑ s ∈ range 64, (M (min r s) (max r s) : ℝ) * v r * v s

theorem ev_add (M N : ℕ → ℕ → ℤ) : ev (fun r s => M r s + N r s) = ev M + ev N := by
  simp only [ev, add_mul, sum_add_distrib]
theorem ev_smul (c : ℤ) (M : ℕ → ℕ → ℤ) : ev (fun r s => c * M r s) = c * ev M := by
  simp only [ev, mul_sum, mul_assoc]
theorem ev_zero : ev (fun _ _ => 0) = 0 := by simp [ev]
theorem ev_sum {ι : Type*} (I : Finset ι) (M : ι → ℕ → ℕ → ℤ) : ev (fun r s => ∑ i ∈ I, M i r s) = ∑ i ∈ I, ev (M i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [ev]
  | insert a I h ih => simp only [sum_insert h, ev_add, ih]
theorem U_add (M N : ℕ → ℕ → ℤ) (v : ℕ → ℝ) : U (fun r s => M r s + N r s) v = U M v + U N v := by
  simp only [U, Int.cast_add, add_mul, sum_add_distrib]
theorem U_smul (c : ℤ) (M : ℕ → ℕ → ℤ) (v : ℕ → ℝ) : U (fun r s => c * M r s) v = c * U M v := by
  simp only [U, mul_sum, Int.cast_mul, mul_assoc]
theorem U_zero (v : ℕ → ℝ) : U (fun _ _ => 0) v = 0 := by simp [U]
theorem U_sum {ι : Type*} (I : Finset ι) (M : ι → ℕ → ℕ → ℤ) (v : ℕ → ℝ) : U (fun r s => ∑ i ∈ I, M i r s) v = ∑ i ∈ I, U (M i) v := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [U]
  | insert a I h ih => simp only [sum_insert h, U_add, ih]

theorem sum_mul_range {R : Type*} [AddCommMonoid R] (n m : ℕ) (f : ℕ → R) : ∑ k ∈ range (n * m), f k = ∑ r ∈ range m, ∑ s ∈ range n, f (n * r + s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- **The test for a signed matrix.** -/
theorem pd_ev {P : Par} {A : ℕ} (h : pd P A = true) (hn : P.n = 64) (hw : P.w = 94) (hz : P.z + 2 ≤ 94) {M : ℕ → ℕ → ℤ}
    (hA : (A : ℤ) = ev fun r s => M r s + 2 ^ P.z) (hb : ∀ r < 64, ∀ s < 64, |M r s| ≤ 2 ^ P.z) {v : ℕ → ℝ} (hv : ∃ i < 64, v i ≠ 0) :
    0 < U M v := by
  have p := pd_pos h (v := v) (by rw [hn]; exact hv)
  let f : ℕ → ℕ := fun k => (M (k / 64) (k % 64) + 2 ^ P.z).toNat
  have p2 : (2 : ℤ) ^ P.z * 4 ≤ 2 ^ 94 := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hz
    rwa [pow_add] at this
  have p0 : (0 : ℤ) < 2 ^ P.z := by positivity
  have b : ∀ r < 64, ∀ s < 64, 0 ≤ M r s + 2 ^ P.z ∧ M r s + 2 ^ P.z < 2 ^ 94 := fun r hr s hs => by
    have := abs_le.mp (hb r hr s hs)
    constructor <;> linarith
  have fv : ∀ r < 64, ∀ s < 64, (f (64 * r + s) : ℤ) = M r s + 2 ^ P.z := fun r hr s hs => by
    have e : (64 * r + s) / 64 = r ∧ (64 * r + s) % 64 = s := by omega
    change ((M ((64 * r + s) / 64) ((64 * r + s) % 64) + 2 ^ P.z).toNat : ℤ) = _
    rw [e.1, e.2, Int.toNat_of_nonneg (b r hr s hs).1]
  have fl : ∀ k < 64 * 64, f k < 2 ^ 94 := fun k hk => by
    have h1 : k / 64 < 64 := by omega
    have h2 : k % 64 < 64 := by omega
    have := fv _ h1 _ h2
    rw [Nat.div_add_mod] at this
    have h3 := (b _ h1 _ h2).2
    rw [← this] at h3
    exact_mod_cast h3
  have eA : A = packSum 94 (64 * 64) f := by
    have : (A : ℤ) = (packSum 94 (64 * 64) f : ℕ) := by
      rw [hA, packSum, sum_mul_range, ev]
      push_cast
      refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
      rw [fv r (mem_range.mp hr) s (mem_range.mp hs)]
    exact_mod_cast this
  have en : ∀ r < 64, ∀ s < 64, ent P A r s = M (min r s) (max r s) := fun r hr s hs => by
    have h1 : min r s < 64 := by omega
    have h2 : max r s < 64 := by omega
    rw [ent, hn, hw, eA, slot_packSum 94 (64 * 64) f fl _ (by omega), fv _ h1 _ h2]
    ring
  rw [hn] at p
  refine lt_of_lt_of_eq p (sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_)
  rw [en r (mem_range.mp hr) s (mem_range.mp hs)]

/-! ### Powers of the lane, opaque -/

/-- `2 ^ (94 k)`. -/
@[irreducible] def pB (k : ℕ) : ℕ := 2 ^ (94 * k)
theorem pB_def (k : ℕ) : pB k = 2 ^ (94 * k) := by unfold pB; rfl
theorem pB_zero : pB 0 = 1 := by rw [pB_def]; rfl
theorem pB_add (a b : ℕ) : pB (a + b) = pB a * pB b := by rw [pB_def, pB_def, pB_def, mul_add, pow_add]
theorem pB_z (k : ℕ) : ((pB k : ℕ) : ℤ) = 2 ^ (94 * k) := by rw [pB_def]; push_cast; rfl
theorem pB_of {k n : ℕ} (h : n = 94 * k) : 2 ^ n = pB k := by rw [pB_def, h]
theorem pB_two : pB 2 = pB 1 * pB 1 := pB_add 1 1
theorem pB_65 : pB 65 = pB 64 * pB 1 := pB_add 64 1
theorem pB_128 : pB 128 = pB 64 * pB 64 := pB_add 64 64
theorem pB_130 : pB 130 = pB 64 * pB 64 * (pB 1 * pB 1) := by rw [← pB_128, ← pB_two]; exact pB_add 128 2

/-! ### Matrices with one block -/

/-- Only the block `(i, j)`. -/
def bk1 (i j : ℕ) (t : ℕ → ℕ → ℤ) (r s : ℕ) : ℤ := if r / 3 = i ∧ s / 3 = j then t (r % 3) (s % 3) else 0
/-- Only the last column at the point `i`. -/
def bor (i : ℕ) (l : ℕ → ℤ) (r s : ℕ) : ℤ := if r / 3 = i ∧ s = 63 then l (r % 3) else 0
/-- Only the last entry. -/
def cor (k : ℤ) (r s : ℕ) : ℤ := if r = 63 ∧ s = 63 then k else 0

/-- The number of a block and of a column. -/
def bl (t : ℕ → ℕ → ℤ) : ℤ := ∑ a ∈ range 3, ∑ b ∈ range 3, t a b * pB (64 * a + b)
def cl (l : ℕ → ℤ) : ℤ := ∑ a ∈ range 3, l a * pB (64 * a)
noncomputable def qf3 (t : ℕ → ℕ → ℤ) (x y : ℕ → ℝ) : ℝ := ∑ a ∈ range 3, ∑ b ∈ range 3, (t a b : ℝ) * x a * y b

theorem sum3 {R : Type*} [AddCommMonoid R] {i : ℕ} (hi : i < 21) (g : ℕ → R) (h : ∀ r, r / 3 ≠ i → g r = 0) :
    ∑ r ∈ range 64, g r = ∑ a ∈ range 3, g (3 * i + a) := by
  have e : range 64 = range (3 * 21 + 1) := rfl
  rw [e, sum_range_succ, h _ (by omega), add_zero, sum_mul_range]
  refine sum_eq_single_of_mem i (mem_range.mpr hi) fun j _ hj => sum_eq_zero fun a ha => h _ ?_
  have := mem_range.mp ha
  omega

theorem dm {i a : ℕ} (ha : a < 3) : (3 * i + a) / 3 = i ∧ (3 * i + a) % 3 = a := by omega

theorem ev_bk1 {i j : ℕ} (hi : i < 21) (hj : j < 21) (t : ℕ → ℕ → ℤ) : ev (bk1 i j t) = bl t * pB (192 * i + 3 * j) := by
  unfold ev bl
  rw [sum3 hi _ fun r hr => sum_eq_zero fun s _ => by rw [bk1, if_neg fun h => hr h.1, zero_mul], sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sum3 hj _ fun s hs => by rw [bk1, if_neg fun h => hs h.2, zero_mul], sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have h1 := dm (i := i) (mem_range.mp ha)
  have h2 := dm (i := j) (mem_range.mp hb)
  rw [bk1, h1.1, h1.2, h2.1, h2.2, if_pos ⟨rfl, rfl⟩, mul_assoc, pB_z, pB_z, ← pow_add]
  exact congrArg (fun n => t a b * 2 ^ n) (by ring)

theorem ev_bor {i : ℕ} (hi : i < 21) (l : ℕ → ℤ) : ev (bor i l) = cl l * pB (192 * i + 63) := by
  unfold ev cl
  rw [sum3 hi _ fun r hr => sum_eq_zero fun s _ => by rw [bor, if_neg fun h => hr h.1, zero_mul], sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_eq_single_of_mem 63 (by simp) fun s _ hs => by rw [bor, if_neg fun h => hs h.2, zero_mul]]
  have h1 := dm (i := i) (mem_range.mp ha)
  rw [bor, h1.1, h1.2, if_pos ⟨rfl, rfl⟩, mul_assoc, pB_z, pB_z, ← pow_add]
  exact congrArg (fun n => l a * 2 ^ n) (by ring)

theorem ev_cor (k : ℤ) : ev (cor k) = k * 2 ^ (94 * (64 * 63 + 63)) := by
  unfold ev
  have a : ∀ r ∈ range 64, r ≠ 63 → ∑ s ∈ range 64, cor k r s * 2 ^ (94 * (64 * r + s)) = 0 := fun r _ hr =>
    sum_eq_zero fun s _ => by rw [cor, if_neg fun h => hr h.1, zero_mul]
  have b : ∀ s ∈ range 64, s ≠ 63 → cor k 63 s * 2 ^ (94 * (64 * 63 + s)) = 0 := fun s _ hs => by rw [cor, if_neg fun h => hs h.2, zero_mul]
  have m : 63 ∈ range 64 := mem_range.mpr (by norm_num)
  refine (sum_eq_single_of_mem 63 m a).trans ((sum_eq_single_of_mem 63 m b).trans ?_)
  rw [cor, if_pos ⟨rfl, rfl⟩]

/-- The vector of a displacement: the coordinates and the constant. -/
def vec (d : ℕ → ℕ → ℝ) (k : ℝ) (r : ℕ) : ℝ := if r < 63 then d (r / 3) (r % 3) else k

theorem vec_dm {d : ℕ → ℕ → ℝ} {k : ℝ} {i a : ℕ} (hi : i < 21) (ha : a < 3) : vec d k (3 * i + a) = d i a := by
  rw [vec, if_pos (by omega), (dm ha).1, (dm ha).2]

theorem U_bk1_lt {i j : ℕ} (hij : i < j) (hj : j < 21) (t : ℕ → ℕ → ℤ) (d : ℕ → ℕ → ℝ) (k : ℝ) :
    U (bk1 i j t) (vec d k) = 2 * qf3 t (d i) (d j) := by
  have hi := hij.trans hj
  have e : U (bk1 i j t) (vec d k) = (∑ r ∈ range 64, ∑ s ∈ range 64, (bk1 i j t r s : ℝ) * vec d k r * vec d k s) +
      ∑ r ∈ range 64, ∑ s ∈ range 64, (bk1 i j t s r : ℝ) * vec d k r * vec d k s := by
    unfold U
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rcases le_total r s with h | h
    · rw [min_eq_left h, max_eq_right h, show bk1 i j t s r = 0 from if_neg fun q => by omega]; simp
    · rw [min_eq_right h, max_eq_left h, show bk1 i j t r s = 0 from if_neg fun q => by omega]; simp
  have a : ∑ r ∈ range 64, ∑ s ∈ range 64, (bk1 i j t r s : ℝ) * vec d k r * vec d k s = qf3 t (d i) (d j) := by
    unfold qf3
    rw [sum3 hi _ fun r hr => sum_eq_zero fun s _ => by rw [bk1, if_neg fun h => hr h.1]; simp]
    refine sum_congr rfl fun a ha => ?_
    rw [sum3 hj _ fun s hs => by rw [bk1, if_neg fun h => hs h.2]; simp]
    refine sum_congr rfl fun b hb => ?_
    have h1 := dm (i := i) (mem_range.mp ha)
    have h2 := dm (i := j) (mem_range.mp hb)
    rw [bk1, h1.1, h1.2, h2.1, h2.2, if_pos ⟨rfl, rfl⟩, vec_dm hi (mem_range.mp ha), vec_dm hj (mem_range.mp hb)]
  rw [e, a, sum_comm, two_mul]
  congr 1
  rw [← a]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

theorem U_bk1_eq {i : ℕ} (hi : i < 21) (t : ℕ → ℕ → ℤ) (ht : ∀ a b, t a b = t b a) (d : ℕ → ℕ → ℝ) (k : ℝ) :
    U (bk1 i i t) (vec d k) = qf3 t (d i) (d i) := by
  have e : U (bk1 i i t) (vec d k) = ∑ r ∈ range 64, ∑ s ∈ range 64, (bk1 i i t r s : ℝ) * vec d k r * vec d k s := by
    unfold U
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rcases le_total r s with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, show bk1 i i t s r = bk1 i i t r s by unfold bk1; simp only [ht (s % 3), and_comm]]
  rw [e]
  unfold qf3
  rw [sum3 hi _ fun r hr => sum_eq_zero fun s _ => by rw [bk1, if_neg fun h => hr h.1]; simp]
  refine sum_congr rfl fun a ha => ?_
  rw [sum3 hi _ fun s hs => by rw [bk1, if_neg fun h => hs h.2]; simp]
  refine sum_congr rfl fun b hb => ?_
  have h1 := dm (i := i) (mem_range.mp ha)
  have h2 := dm (i := i) (mem_range.mp hb)
  rw [bk1, h1.1, h1.2, h2.1, h2.2, if_pos ⟨rfl, rfl⟩, vec_dm hi (mem_range.mp ha), vec_dm hi (mem_range.mp hb)]

theorem U_bor {i : ℕ} (hi : i < 21) (l : ℕ → ℤ) (d : ℕ → ℕ → ℝ) (k : ℝ) :
    U (bor i l) (vec d k) = 2 * k * ∑ a ∈ range 3, (l a : ℝ) * d i a := by
  have e : U (bor i l) (vec d k) = (∑ r ∈ range 64, ∑ s ∈ range 64, (bor i l r s : ℝ) * vec d k r * vec d k s) +
      ∑ r ∈ range 64, ∑ s ∈ range 64, (bor i l s r : ℝ) * vec d k r * vec d k s := by
    unfold U
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rcases le_total r s with h | h
    · rw [min_eq_left h, max_eq_right h, show bor i l s r = 0 from if_neg fun q => by omega]; simp
    · rw [min_eq_right h, max_eq_left h, show bor i l r s = 0 from if_neg fun q => by omega]; simp
  have a : ∑ r ∈ range 64, ∑ s ∈ range 64, (bor i l r s : ℝ) * vec d k r * vec d k s = k * ∑ a ∈ range 3, (l a : ℝ) * d i a := by
    rw [sum3 hi _ fun r hr => sum_eq_zero fun s _ => by rw [bor, if_neg fun h => hr h.1]; simp, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_eq_single_of_mem 63 (by simp) fun s _ hs => by rw [bor, if_neg fun h => hs h.2]; simp]
    have h1 := dm (i := i) (mem_range.mp ha)
    rw [bor, h1.1, h1.2, if_pos ⟨rfl, rfl⟩, vec_dm hi (mem_range.mp ha), vec, if_neg (by norm_num)]
    ring
  rw [e, a, sum_comm]
  have : ∑ s ∈ range 64, ∑ r ∈ range 64, (bor i l s r : ℝ) * vec d k r * vec d k s = k * ∑ a ∈ range 3, (l a : ℝ) * d i a := by
    rw [← a]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  rw [this]
  ring

theorem U_cor (c : ℤ) (d : ℕ → ℕ → ℝ) (k : ℝ) : U (cor c) (vec d k) = c * k ^ 2 := by
  unfold U
  rw [sum_eq_single_of_mem 63 (by simp) fun r hr hr' => sum_eq_zero fun s hs => by
      rw [cor, if_neg fun h => ?_]; · simp
      have := mem_range.mp hr; have := mem_range.mp hs; omega,
    sum_eq_single_of_mem 63 (by simp) fun s hs hs' => by
      rw [cor, if_neg fun h => ?_]; · simp
      have := mem_range.mp hs; omega]
  simp [cor, vec]
  ring

theorem bk1_le {i j : ℕ} {t : ℕ → ℕ → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∀ a < 3, ∀ c < 3, |t a c| ≤ b) (r s : ℕ) : |bk1 i j t r s| ≤ b := by
  unfold bk1
  split_ifs
  · exact h _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
  · simpa using hb
theorem bor_le {i : ℕ} {l : ℕ → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∀ a < 3, |l a| ≤ b) (r s : ℕ) : |bor i l r s| ≤ b := by
  unfold bor
  split_ifs
  · exact h _ (Nat.mod_lt _ (by norm_num))
  · simpa using hb
theorem cor_le {k b : ℤ} (hb : 0 ≤ b) (h : |k| ≤ b) (r s : ℕ) : |cor k r s| ≤ b := by
  unfold cor
  split_ifs
  · exact h
  · simpa using hb

end T21.Ref.Cell
