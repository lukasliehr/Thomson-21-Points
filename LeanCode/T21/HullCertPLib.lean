import T21.HullCertPHull
import T21.HullCertLib

/-! # The library of face types: from the checks at the nodes to the hypothesis `LibOK` of the priced test -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Cls

theorem same_ex {r r' s0 s1 s2 a b c d e f : ℕ} (h : same r r' s0 s1 s2 a b c d e f = true) :
    (qa r' 16 = qa r s0 ∧ qa r' 56 = qa r s1 ∧ qa r' 96 = qa r s2) ∧ bt r' 120 32 = va r 120 ∧ bt r' 152 32 = va r a ∧ bt r' 184 32 = va r b ∧
      bt r' 216 32 = va r c ∧ bt r' 248 32 = va r d ∧ bt r' 280 32 = va r e ∧ bt r' 312 32 = va r f := by
  unfold same two at h
  obtain ⟨h0, h⟩ := and2_iff.mp h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h⟩ := and2_iff.mp h
  obtain ⟨k0, h⟩ := and2_iff.mp h
  obtain ⟨k1, h⟩ := and2_iff.mp h
  obtain ⟨k2, h⟩ := and2_iff.mp h
  obtain ⟨k3, h⟩ := and2_iff.mp h
  obtain ⟨k4, h⟩ := and2_iff.mp h
  obtain ⟨k5, h⟩ := and2_iff.mp h
  obtain ⟨k6, -⟩ := and2_iff.mp h
  have F (s : ℕ) : Nat.land (Nat.shiftRight r' s) 4294967295 = bt r' s 32 := fld_eq _ _ _ (by norm_num)
  rw [F] at k0 k1 k2 k3 k4 k5 k6
  exact ⟨⟨Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩, Nat.eq_of_beq_eq_true k0, Nat.eq_of_beq_eq_true k1,
    Nat.eq_of_beq_eq_true k2, Nat.eq_of_beq_eq_true k3, Nat.eq_of_beq_eq_true k4, Nat.eq_of_beq_eq_true k5, Nat.eq_of_beq_eq_true k6⟩

theorem qa_bt (r s : ℕ) : qa r s = bt r s 12 := fld_eq _ _ _ (by norm_num)

theorem same_good {C : Dat} {r r' s0 s1 s2 a b c d e f : ℕ} (h : same r r' s0 s1 s2 a b c d e f = true)
    (g : Good C (qa r s0) (qa r s1) (qa r s2) (vg r 120 a b c d e f)) :
    (∀ l < 7, vb r' l < 2 ^ 26) ∧ Good C (bt r' 16 12) (bt r' 56 12) (bt r' 96 12) (v7 (vb r')) := by
  obtain ⟨⟨h0, h1, h2⟩, k0, k1, k2, k3, k4, k5, k6⟩ := same_ex h
  constructor
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
    unfold vb
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_of_eq_of_lt k0 (va_lt ..)
    · exact lt_of_eq_of_lt k1 (va_lt ..)
    · exact lt_of_eq_of_lt k2 (va_lt ..)
    · exact lt_of_eq_of_lt k3 (va_lt ..)
    · exact lt_of_eq_of_lt k4 (va_lt ..)
    · exact lt_of_eq_of_lt k5 (va_lt ..)
    · exact lt_of_eq_of_lt k6 (va_lt ..)
  · rw [← qa_bt, ← qa_bt, ← qa_bt, h0, h1, h2]
    have e : v7 (vb r') = vg r 120 a b c d e f := by
      funext x y z
      cases x <;> cases y <;> cases z <;> first | exact k0 | exact k1 | exact k2 | exact k3 | exact k4 | exact k5 | exact k6 | rfl
    rw [e]; exact g

theorem order_good {C : Dat} {s r r' : ℕ} (h : order s r r' = true) (g : Base C r) :
    (∀ l < 7, vb r' l < 2 ^ 26) ∧ Good C (bt r' 16 12) (bt r' 56 12) (bt r' 96 12) (v7 (vb r')) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := g.good6
  match s, h with
  | 0, h => exact same_good h g0
  | 1, h => exact same_good h g1
  | 2, h => exact same_good h g2
  | 3, h => exact same_good h g3
  | 4, h => exact same_good h g4
  | _ + 5, h => exact same_good h g5

/-- the loop of `orders`, with variables for the functions -/
theorem ord_abs (t : ℕ → ℕ → ℕ) (o : ℕ → ℕ → ℕ → Bool) (B nB P O : ℕ) : ∀ (n j : ℕ),
    (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih j => Bool.rec (motive := fun _ => Bool) false (ih (Nat.add j 1))
      (T21.Cls.force (Nat.land (Nat.shiftRight O (Nat.mul 24 j)) 16777215) fun e => Bool.rec (motive := fun _ => Bool) false
        (T21.Cls.force (t B (Nat.shiftRight e 3)) fun r => T21.Cls.force (t P j) fun r' => o (Nat.land e 7) r r') (Nat.blt (Nat.shiftRight e 3) nB))) n : ℕ → Bool) j = true →
    ∀ i, j ≤ i → i < j + n → ∃ s b, b < nB ∧ o s (t B b) (t P i) = true
  | 0, j, _, i, h1, h2 => by omega
  | n + 1, j, h, i, h1, h2 => by
    obtain ⟨a, b⟩ := and2_iff.mp h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [frc] at a
      obtain ⟨c, d⟩ := and2_iff.mp a
      rw [frc, frc] at d
      exact ⟨_, _, Nat.le_of_ble_eq_true c, d⟩
    · exact ord_abs t o B nB P O n (j + 1) b i h1 (by omega)

/-- **The library**: every type of `P` is a checked type of `B` with another order of the corners. -/
theorem lib_ok {C : Dat} {B nB P O n : ℕ} (hb : ∀ i < nB, Base C (typ B i)) (h : orders B nB P O n 0 = true) : LibOK C P n := by
  intro j hj
  unfold orders at h
  obtain ⟨s, b, h1, h2⟩ := ord_abs typ order B nB P O n 0 h j (Nat.zero_le _) (by omega)
  exact order_good h2 (hb b h1)

/-- checks of two neighbouring ranges -/
theorem base_join {C : Dat} {B a b c : ℕ} (h : ∀ i, a ≤ i → i < b → Base C (typ B i)) (k : ∀ i, b ≤ i → i < c → Base C (typ B i)) :
    ∀ i, a ≤ i → i < c → Base C (typ B i) := fun i h1 h2 => (Nat.lt_or_ge i b).elim (h i h1) fun h3 => k i h3 h2
end T21.HC1
#print axioms T21.HC1.lib_ok
