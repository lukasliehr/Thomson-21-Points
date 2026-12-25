import T21.QuadPoly

/-! # Weights of monomials are different: a small kernel test -/
namespace T21.Quad
namespace K
/-- runs through `S(n, d) = S(n-1, d) ∪ (g (n-1) + S(n, d-1))`, the unions must be disjoint -/
noncomputable def mkI (g : Nat → Nat) (n : Nat) : Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun _ f => f 1) (fun n ih d =>
    Nat.rec (motive := fun _ => (Nat → Bool) → Bool) (fun f => f 1) (fun d ih' f => ih (Nat.succ d) fun a => ih' fun b => frc (Nat.shiftLeft b (g n)) fun b =>
      and (Nat.beq (Nat.land a b) 0) (frc (Nat.lor a b) f)) d) n
/-- the weights `g` separate the monomials in `n` variables of degree at most `d`, all weights are below `W` -/
noncomputable def injK (g : Nat → Nat) (n d W : Nat) : Bool := mkI g n d fun S => Nat.blt S (Nat.pow 2 W)
end K
open Finset K

def wn (g : ℕ → ℕ) (n : ℕ) (m : ℕ → ℕ) : ℕ := ∑ i ∈ range n, g i * m i
def dn (n : ℕ) (m : ℕ → ℕ) : ℕ := ∑ i ∈ range n, m i
def InjG (g : ℕ → ℕ) (n d S : ℕ) : Prop := (∀ m, dn n m ≤ d → S.testBit (wn g n m) = true) ∧
  ∀ m m', dn n m ≤ d → dn n m' ≤ d → wn g n m = wn g n m' → ∀ i < n, m i = m' i

theorem good_zero (g : ℕ → ℕ) (n : ℕ) : InjG g n 0 1 := by
  have h : ∀ m, dn n m ≤ 0 → ∀ i < n, m i = 0 := fun m hm i hi => (sum_eq_zero_iff.1 (Nat.le_zero.1 hm)) i (mem_range.2 hi)
  refine ⟨fun m hm => ?_, fun m m' hm hm' _ i hi => by rw [h m hm i hi, h m' hm' i hi]⟩
  have : wn g n m = 0 := sum_eq_zero fun i hi => by rw [h m hm i (mem_range.1 hi), mul_zero]
  rw [this]; rfl

theorem mkI_sound (g : ℕ → ℕ) : ∀ (n d : ℕ) {f : ℕ → Bool}, mkI g n d f = true → ∃ S, f S = true ∧ InjG g n d S
  | 0, d, f, h => ⟨1, h, fun m _ => by simp [wn], fun _ _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, 0, f, h => ⟨1, h, good_zero g (n + 1)⟩
  | n + 1, d + 1, f, h => by
    have h' : mkI g n (d + 1) (fun a => mkI g (n + 1) d fun b => frc (b <<< g n) fun b => Nat.beq (a &&& b) 0 && frc (a ||| b) f) = true := h
    obtain ⟨a, h1, ga, ia⟩ := mkI_sound g n (d + 1) h'
    obtain ⟨b, h2, gb, ib⟩ := mkI_sound g (n + 1) d h1
    simp only [frc_eq, Bool.and_eq_true] at h2
    have h0 := Nat.eq_of_beq_eq_true h2.1
    refine ⟨_, h2.2, ?_⟩
    have e1 : ∀ m : ℕ → ℕ, m n = 0 → wn g (n + 1) m = wn g n m ∧ dn (n + 1) m = dn n m := fun m hm => by simp [wn, dn, sum_range_succ, hm]
    have e2 : ∀ m : ℕ → ℕ, m n ≠ 0 → wn g (n + 1) m = g n + wn g (n + 1) (Function.update m n (m n - 1)) ∧
        dn (n + 1) m = 1 + dn (n + 1) (Function.update m n (m n - 1)) := fun m hm => by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have q : ∀ i ∈ range n, Function.update m n (m n - 1) i = m i := fun i hi => Function.update_of_ne (mem_range.1 hi).ne _ _
      constructor
      · rw [wn, wn, sum_range_succ, sum_range_succ, Function.update_self, sum_congr rfl (fun i hi => congrArg (g i * ·) (q i hi)), hk]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
      · rw [dn, dn, sum_range_succ, sum_range_succ, Function.update_self, sum_congr rfl q, hk]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    have p1 : ∀ m, m n = 0 → dn (n + 1) m ≤ d + 1 → a.testBit (wn g (n + 1) m) = true := fun m h0 hm => by
      rw [(e1 m h0).1]; exact ga m ((e1 m h0).2 ▸ hm)
    have p2 : ∀ m, m n ≠ 0 → dn (n + 1) m ≤ d + 1 → (b <<< g n).testBit (wn g (n + 1) m) = true := fun m h0 hm => by
      rw [(e2 m h0).1, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, gb _ (by have := (e2 m h0).2; omega)]; simp
    have nn : ∀ k, a.testBit k = true → (b <<< g n).testBit k = true → False := fun k u v => by
      have := congrArg (fun x => Nat.testBit x k) h0
      simp [u, v] at this
    refine ⟨fun m hm => ?_, fun m m' hm hm' e => ?_⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true]
      by_cases c : m n = 0
      · exact .inl (p1 m c hm)
      · exact .inr (p2 m c hm)
    · by_cases c : m n = 0 <;> by_cases c' : m' n = 0
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact ia m m' ((e1 m c).2 ▸ hm) ((e1 m' c').2 ▸ hm') (by rw [← (e1 m c).1, ← (e1 m' c').1, e]) i hi
        · rw [c, c']
      · exact (nn _ (p1 m c hm) (e ▸ p2 m' c' hm')).elim
      · exact (nn _ (p1 m' c' hm') (e ▸ p2 m c hm)).elim
      · have q := ib _ _ (by have := (e2 m c).2; omega) (by have := (e2 m' c').2; omega) (Nat.add_left_cancel ((e2 m c).1.symm.trans (e.trans (e2 m' c').1)))
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · have := q i hi
          rwa [Function.update_of_ne hi'.ne, Function.update_of_ne hi'.ne] at this
        · have := q i hi
          rw [Function.update_self, Function.update_self] at this
          omega

theorem inj_of {g : ℕ → ℕ} {n d W : ℕ} (h : injK g n d W = true) : Inj n g d W := by
  obtain ⟨S, h1, h2, h3⟩ := mkI_sound g n d h
  simp only [Nat.blt_eq] at h1
  let ext : (Fin n →₀ ℕ) → ℕ → ℕ := fun m i => if h : i < n then m ⟨i, h⟩ else 0
  have ee : ∀ m (i : Fin n), ext m i = m i := fun m i => by simp [ext]
  have w : ∀ m, wt g m = wn g n (ext m) := fun m => by rw [wn, ← Fin.sum_univ_eq_sum_range (fun i => g i * ext m i) n]; exact sum_congr rfl fun i _ => by rw [ee]
  have dd : ∀ m, m.degree = dn n (ext m) := fun m => by
    rw [dn, ← Fin.sum_univ_eq_sum_range (fun i => ext m i) n, Finsupp.degree_eq_sum]; exact sum_congr rfl fun i _ => (ee m i).symm
  refine ⟨fun m hm => ?_, fun m m' hm hm' e => Finsupp.ext fun i => ?_⟩
  · rw [w]
    by_contra hc
    have := h2 _ (dd m ▸ hm)
    rw [Nat.testBit_eq_false_of_lt (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.not_lt.1 hc)))] at this
    exact absurd this (by simp)
  · rw [← ee, ← ee]; exact h3 _ _ (dd m ▸ hm) (dd m' ▸ hm') (by rw [← w, ← w, e]) i i.2

theorem inj6 : Inj 6 g6 6 8407 := inj_of (by decide +kernel)
end T21.Quad
#print axioms T21.Quad.inj6
