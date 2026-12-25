import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic
import CAP.Core.PackedLemmas

/-! Kronecker substitution for polynomials with integer coefficients: the value at powers of two is a packed number
whose signed digits are the coefficients. -/

namespace T21.Ref.Kro
open MvPolynomial Finset

variable {n : ℕ}

/-- The position of a monomial. -/
def code (g : Fin n → ℕ) (m : Fin n →₀ ℕ) : ℕ := ∑ i, m i * g i

theorem code_add (g : Fin n → ℕ) (m k : Fin n →₀ ℕ) : code g (m + k) = code g m + code g k := by
  simp [code, add_mul, sum_add_distrib]

/-- The sum of the absolute values of the coefficients. -/
noncomputable def nrm (F : MvPolynomial (Fin n) ℤ) : ℤ := ∑ m ∈ F.support, |coeff m F|

theorem nrm_le_of_subset (F : MvPolynomial (Fin n) ℤ) {S : Finset (Fin n →₀ ℕ)} (h : F.support ⊆ S) :
    nrm F = ∑ m ∈ S, |coeff m F| :=
  sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, abs_zero]

theorem nrm_nonneg (F : MvPolynomial (Fin n) ℤ) : 0 ≤ nrm F := sum_nonneg fun _ _ => abs_nonneg _

theorem nrm_add (F G : MvPolynomial (Fin n) ℤ) : nrm (F + G) ≤ nrm F + nrm G := by
  classical
  rw [nrm_le_of_subset (F + G) (support_add (p := F) (q := G)), nrm_le_of_subset F subset_union_left,
    nrm_le_of_subset G subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun m _ => by rw [coeff_add]; exact abs_add_le _ _

theorem nrm_neg (F : MvPolynomial (Fin n) ℤ) : nrm (-F) = nrm F := by
  simp [nrm, support_neg]

theorem nrm_monomial (m : Fin n →₀ ℕ) (c : ℤ) : nrm (monomial m c) ≤ |c| := by
  classical
  rw [nrm_le_of_subset _ (support_monomial_subset (s := m) (a := c)), sum_singleton, coeff_monomial, if_pos rfl]

theorem nrm_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin n) ℤ) : nrm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, nrm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (nrm_add _ _).trans (by linarith)

theorem nrm_mul (F G : MvPolynomial (Fin n) ℤ) : nrm (F * G) ≤ nrm F * nrm G := by
  conv_lhs => rw [as_sum F, as_sum G, sum_mul_sum]
  refine (nrm_sum _ _).trans ?_
  rw [nrm, nrm, sum_mul_sum]
  refine sum_le_sum fun i _ => (nrm_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [monomial_mul, ← abs_mul]
  exact nrm_monomial _ _

theorem nrm_C (c : ℤ) : nrm (C c : MvPolynomial (Fin n) ℤ) ≤ |c| := nrm_monomial 0 c
theorem nrm_X (i : Fin n) : nrm (X i : MvPolynomial (Fin n) ℤ) ≤ 1 :=
  (nrm_monomial (Finsupp.single i 1) 1).trans (by norm_num)

/-- All monomials of `F` satisfy `P`, and the coefficients have absolute sum at most `M`. -/
structure Bd (P : (Fin n →₀ ℕ) → Prop) (M : ℤ) (F : MvPolynomial (Fin n) ℤ) : Prop where
  mem : ∀ m ∈ F.support, P m
  le : nrm F ≤ M

theorem Bd.mono {P Q : (Fin n →₀ ℕ) → Prop} {M N : ℤ} {F : MvPolynomial (Fin n) ℤ} (h : Bd P M F) (hP : ∀ m, P m → Q m)
    (hM : M ≤ N) : Bd Q N F := ⟨fun m hm => hP m (h.mem m hm), h.le.trans hM⟩

theorem Bd.add {P : (Fin n →₀ ℕ) → Prop} {M N : ℤ} {F G : MvPolynomial (Fin n) ℤ} (hF : Bd P M F) (hG : Bd P N G) :
    Bd P (M + N) (F + G) := by
  classical
  refine ⟨fun m hm => ?_, (nrm_add F G).trans (add_le_add hF.le hG.le)⟩
  rcases mem_union.mp (support_add hm) with h | h
  · exact hF.mem m h
  · exact hG.mem m h

theorem Bd.neg {P : (Fin n →₀ ℕ) → Prop} {M : ℤ} {F : MvPolynomial (Fin n) ℤ} (hF : Bd P M F) : Bd P M (-F) :=
  ⟨fun m hm => hF.mem m (by rwa [support_neg] at hm), by rw [nrm_neg]; exact hF.le⟩

theorem Bd.sub {P : (Fin n →₀ ℕ) → Prop} {M N : ℤ} {F G : MvPolynomial (Fin n) ℤ} (hF : Bd P M F) (hG : Bd P N G) :
    Bd P (M + N) (F - G) := by rw [sub_eq_add_neg]; exact hF.add hG.neg

theorem Bd.mul {P Q R : (Fin n →₀ ℕ) → Prop} {M N : ℤ} {F G : MvPolynomial (Fin n) ℤ} (hF : Bd P M F) (hG : Bd Q N G)
    (h : ∀ m k, P m → Q k → R (m + k)) : Bd R (M * N) (F * G) := by
  classical
  refine ⟨fun m hm => ?_, (nrm_mul F G).trans (mul_le_mul hF.le hG.le (nrm_nonneg _) ((nrm_nonneg _).trans hF.le))⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (support_mul F G hm)
  exact h a b (hF.mem a ha) (hG.mem b hb)

theorem Bd.sum {ι : Type*} {P : (Fin n →₀ ℕ) → Prop} (s : Finset ι) {M : ι → ℤ} {F : ι → MvPolynomial (Fin n) ℤ}
    (h : ∀ i ∈ s, Bd P (M i) (F i)) : Bd P (∑ i ∈ s, M i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun m hm => by simp at hm, by simp [nrm]⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Bd.C (c : ℤ) {M : ℤ} (h : |c| ≤ M) : Bd (n := n) (fun m => m = 0) M (C c) :=
  ⟨fun m hm => by
    classical
    exact mem_singleton.mp (support_monomial_subset hm), (nrm_C c).trans h⟩

theorem Bd.X (i : Fin n) : Bd (fun m => m = Finsupp.single i 1) 1 (X i) :=
  ⟨fun m hm => by
    classical
    exact mem_singleton.mp (support_monomial_subset hm), nrm_X i⟩

/-- The signed digit at the position `t`: the sum of the coefficients of the monomials at `t`. -/
noncomputable def dig (g : Fin n → ℕ) (F : MvPolynomial (Fin n) ℤ) (t : ℕ) : ℤ :=
  ∑ m ∈ F.support with code g m = t, coeff m F

theorem abs_dig (g : Fin n → ℕ) (F : MvPolynomial (Fin n) ℤ) (t : ℕ) : |dig g F t| ≤ nrm F :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)

/-- The value at the powers of two. -/
theorem eval_kro (w : ℕ) (g : Fin n → ℕ) (F : MvPolynomial (Fin n) ℤ) {N : ℕ} (h : ∀ m ∈ F.support, code g m < N) :
    eval (fun i => (2 : ℤ) ^ (w * g i)) F = ∑ t ∈ range N, dig g F t * 2 ^ (w * t) := by
  classical
  rw [eval_eq']
  have : ∀ m ∈ F.support, coeff m F * ∏ i, ((2 : ℤ) ^ (w * g i)) ^ m i = coeff m F * 2 ^ (w * code g m) := by
    intro m _
    congr 1
    simp_rw [← pow_mul]
    rw [prod_pow_eq_pow_sum, code, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl this, ← sum_fiberwise_of_maps_to (s := F.support) (t := range N) (g := code g)
    (fun m hm => mem_range.mpr (h m hm))]
  refine sum_congr rfl fun t _ => ?_
  rw [dig, sum_mul]
  exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]

/-- The packed number with an offset, and the reading of its slots. -/
theorem slot_kro (w : ℕ) (g : Fin n → ℕ) (F : MvPolynomial (Fin n) ℤ) {N O Z : ℕ} (h : ∀ m ∈ F.support, code g m < N)
    (hO : nrm F ≤ O) (hw : 2 * O < 2 ^ w)
    (hZ : (Z : ℤ) = eval (fun i => (2 : ℤ) ^ (w * g i)) F + O * CAP.packSum w N fun _ => 1) {t : ℕ} (ht : t < N) :
    ((CAP.slot w Z t : ℕ) : ℤ) = dig g F t + O := by
  have b : ∀ t, 0 ≤ dig g F t + O ∧ dig g F t + O ≤ 2 * O := fun t => by
    have := abs_le.mp ((abs_dig g F t).trans hO)
    constructor <;> linarith [this.1, this.2]
  have e : Z = CAP.packSum w N fun t => (dig g F t + O).toNat := by
    have : (Z : ℤ) = ((CAP.packSum w N fun t => (dig g F t + O).toNat : ℕ) : ℤ) := by
      rw [hZ, eval_kro w g F h]
      simp only [CAP.packSum]
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [Int.toNat_of_nonneg (b t).1]
      ring
    exact_mod_cast this
  rw [e, CAP.slot_packSum w N _ (fun t _ => ?_) t ht, Int.toNat_of_nonneg (b t).1]
  have := (b t).2
  zify
  rw [Int.toNat_of_nonneg (b t).1]
  calc dig g F t + O ≤ 2 * O := this
    _ < 2 ^ w := by exact_mod_cast hw

/-- If the positions of the possible monomials are different, the digits are the coefficients. -/
theorem dig_eq {g : Fin n → ℕ} {F : MvPolynomial (Fin n) ℤ} {P : (Fin n →₀ ℕ) → Prop} (h : ∀ m ∈ F.support, P m)
    (inj : ∀ m k, P m → P k → code g m = code g k → m = k) {m : Fin n →₀ ℕ} (hm : P m) :
    dig g F (code g m) = coeff m F := by
  classical
  by_cases hs : m ∈ F.support
  · refine sum_eq_single_of_mem m (mem_filter.mpr ⟨hs, rfl⟩) ?_
    intro k hk hne
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    exact absurd (inj k m (h k h1) hm h2) hne
  · rw [notMem_support_iff.mp hs]
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    exact absurd (inj k m (h k h1) hm h2 ▸ h1) hs

/-- A polynomial whose coefficients are nonnegative is nonnegative for nonnegative reals. -/
theorem aeval_nonneg {F : MvPolynomial (Fin n) ℤ} (h : ∀ m ∈ F.support, 0 ≤ coeff m F) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ aeval x F := by
  rw [aeval_def, eval₂_eq']
  exact sum_nonneg fun m hm => mul_nonneg (by simpa using h m hm) (prod_nonneg fun i _ => pow_nonneg (hx i) _)

end T21.Ref.Kro
