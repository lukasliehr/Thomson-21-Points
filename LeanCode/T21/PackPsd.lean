import CAP.Core.PackedLemmas
import CAP.Core.PackedMul
import T21.PackPsdK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! **Soundness of the test of `T21/PackPsdK.lean`**: `pd_sound`. -/

namespace T21.Pd
open Finset CAP

/-! ### Lanes -/

theorem slot_big {w K X j : ℕ} (h : X < 2 ^ (w * K)) (hj : K ≤ j) : slot w X j = 0 := by
  rw [slot_eq, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left w hj))), Nat.zero_mod]

theorem and_ones {w k : ℕ} (hk : k ≤ w) (K X : ℕ) :
    X &&& ((2 ^ k - 1) * packSum w K (fun _ => 1)) = packSum w K (fun j => slot w X j % 2 ^ k) := by
  have hc : 2 ^ k - 1 < 2 ^ w := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) one_pos) (Nat.pow_le_pow_right two_pos hk)
  rw [← packSum_const]
  have hM : packSum w K (fun _ => 2 ^ k - 1) < 2 ^ (w * K) := packSum_lt w K _ fun _ _ => hc
  have hX : X % 2 ^ (w * K) < 2 ^ (w * K) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e := and_split (w * K) (X / 2 ^ (w * K)) (X % 2 ^ (w * K)) 0 (packSum w K fun _ => 2 ^ k - 1) hX hM
  rw [Nat.mod_add_div, Nat.and_zero, mul_zero, add_zero, add_zero] at e
  have e2 := packSum_and w K (slot w (X % 2 ^ (w * K))) (fun _ => 2 ^ k - 1) (fun j _ => slot_lt _ _ _) (fun _ _ => hc)
  rw [packSum_slot w K _ hX] at e2
  rw [e, e2]
  refine packSum_congr w K fun j hj => ?_
  rw [slot_mod w X K j hj, Nat.and_two_pow_sub_one_eq_mod]

theorem slot_sub {w X Y : ℕ} (hw : 0 < w) (h : ∀ q, slot w Y q ≤ slot w X q) (q : ℕ) :
    slot w (X - Y) q = slot w X q - slot w Y q := by
  have big : ∀ Z ≤ X + Y + q + 1, Z < 2 ^ (w * (X + Y + q + 1)) := fun Z hZ =>
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right two_pos (hZ.trans (Nat.le_mul_of_pos_left _ hw)))
  have ex := packSum_slot w (X + Y + q + 1) X (big X (by omega))
  have ey := packSum_slot w (X + Y + q + 1) Y (big Y (by omega))
  have s := packSum_sub w (X + Y + q + 1) (slot w X) (slot w Y) fun j _ => h j
  rw [ex, ey] at s
  rw [s, slot_packSum w _ _ (fun j _ => (Nat.sub_le _ _).trans_lt (slot_lt _ _ _)) q (by omega)]

theorem slot_slot {w n X i j : ℕ} (hj : j < n) : slot w (slot (w * n) X i) j = slot w X (n * i + j) := by
  rw [slot_eq (w * n), slot_mod w _ n j hj, mul_assoc, slot_div]

/-- The product of a column and a row. -/
theorem slot_outer {w n K : ℕ} (t : ℕ → ℕ) (hK : K ≤ n) (ht : ∀ i j, i < K → j < K → t i * t j < 2 ^ w) (i : ℕ) {j : ℕ} (hj : j < n) :
    slot w (packSum (w * n) K t * packSum w K t) (n * i + j) = if i < K ∧ j < K then t i * t j else 0 := by
  have e : packSum (w * n) K t * packSum w K t = packSum (w * n) K (fun i => packSum w K (fun j => t i * t j)) := by
    simp only [packSum_mul]
    rw [packSum, packSum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have le : 2 ^ (w * K) ≤ 2 ^ (w * n) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left w hK)
  have row : ∀ i, i < K → packSum w K (fun j => t i * t j) < 2 ^ (w * K) := fun i hi => packSum_lt w K _ fun j hj => ht i j hi hj
  rw [e, ← slot_slot hj]
  by_cases hi : i < K
  · rw [slot_packSum (w * n) K _ (fun i hi => (row i hi).trans_le le) i hi]
    by_cases hj' : j < K
    · rw [slot_packSum w K _ (fun j hj => ht i j hi hj) j hj', if_pos ⟨hi, hj'⟩]
    · rw [slot_big (row i hi) (not_lt.mp hj'), if_neg fun h => hj' h.2]
  · rw [slot_big (packSum_lt (w * n) K _ fun i hi => (row i hi).trans_le le) (not_lt.mp hi), if_neg fun h => hi h.1, slot_eq, Nat.zero_div, Nat.zero_mod]

theorem spread_ones (w n : ℕ) (hn : 0 < n) : ∀ K, packSum (w * n) K (fun _ => 1) = packSum w (n * K) (fun r => if n ∣ r then 1 else 0)
  | 0 => by simp
  | K + 1 => by
    have a : packSum (w * n) (K + 1) (fun _ => 1) = packSum (w * n) K (fun _ => 1) + 1 * 2 ^ (w * n * K) := sum_range_succ _ _
    have b := packSum_split w (n * K) (n * (K + 1)) (fun r => if n ∣ r then 1 else 0) (by rw [mul_add]; omega)
    have c : n * (K + 1) - n * K = n := by rw [mul_add, mul_one]; omega
    have d : packSum w n (fun j => if n ∣ j + n * K then 1 else 0) = 1 := by
      rw [packSum, sum_eq_single 0]
      · simp
      · intro r hr h0
        rw [if_neg, zero_mul]
        intro h
        have h := (Nat.dvd_add_left (Dvd.intro K rfl)).mp h
        exact h0 (Nat.eq_zero_of_dvd_of_lt h (mem_range.mp hr))
      · intro h; exact absurd (mem_range.mpr hn) h
    rw [a, b, c, d, spread_ones w n hn K, one_mul, mul_one, mul_assoc]

/-- The row, spread to a column. -/
theorem spread {w n K b : ℕ} (t : ℕ → ℕ) (hn : 2 ≤ n) (hK : K ≤ n) (ht : ∀ i, i < K → t i < 2 ^ b) (hb : b ≤ w) (hw : n * 2 ^ b ≤ 2 ^ w) :
    (packSum w K t * packSum (w * (n - 1)) K (fun _ => 1)) &&& ((2 ^ b - 1) * packSum (w * n) K (fun _ => 1)) = packSum (w * n) K t := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [and_ones (hb.trans (Nat.le_mul_of_pos_right w (by omega))), Nat.add_sub_cancel]
  refine packSum_congr _ K fun i hi => ?_
  have a : slot (w * (n + 1)) (packSum w K t * packSum (w * n) K fun _ => 1) i % 2 ^ b =
      slot w (packSum w K t * packSum (w * n) K fun _ => 1) ((n + 1) * i) % 2 ^ b := by
    rw [slot_eq, slot_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (hb.trans (Nat.le_mul_of_pos_right w (by omega)))), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb), mul_assoc]
  have K0 : 0 < K := by omega
  have L0 : 0 < n * K := Nat.mul_pos (by omega) K0
  have small : ∀ i j, i < K → j < n * K → t i * (if n ∣ j then 1 else 0) < 2 ^ b := fun i j hi _ => by
    split
    · rw [mul_one]; exact ht i hi
    · rw [mul_zero]; exact Nat.two_pow_pos b
  have lt : ∀ k, convAt K (n * K) t (fun r => if n ∣ r then 1 else 0) k < 2 ^ w := fun k =>
    (convAt_lt K (n * K) t _ (2 ^ b) K0 (Nat.two_pow_pos b) small k).trans_le ((Nat.mul_le_mul_right _ hK).trans hw)
  rw [a, spread_ones w n (by omega) K, packSum_mul_packSum w K (n * K) t _ K0 L0,
    slot_packSum w _ _ (fun k _ => lt k) _ (by
      have : (n + 1) * i + (n + 1) ≤ (n + 1) * K := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      have e : (n + 1) * K = n * K + K := by ring
      omega)]
  have v : convAt K (n * K) t (fun r => if n ∣ r then 1 else 0) ((n + 1) * i) = t i := by
    rw [convAt, sum_eq_single i]
    · have e : (n + 1) * i - i = n * i := by rw [add_mul, one_mul, Nat.add_sub_cancel]
      rw [if_pos hi, e, if_pos (Nat.mul_lt_mul_of_pos_left hi (by omega)), if_pos (Dvd.intro i rfl), mul_one]
    · intro r hr hri
      have hr := mem_range.mp hr
      by_cases hrK : r < K
      · by_cases hL : (n + 1) * i - r < n * K
        · by_cases hd : n ∣ (n + 1) * i - r
          · exfalso
            obtain ⟨q, hq⟩ := hd
            have e : (n + 1) * i = n * q + r := by omega
            rw [hq] at hL
            have hqK : q < K := lt_of_mul_lt_mul_left hL (Nat.zero_le n)
            rcases lt_trichotomy q i with h | h | h
            · have : n * (q + 1) ≤ n * i := Nat.mul_le_mul_left n h
              have e' : (n + 1) * i = n * i + i := by ring
              rw [mul_add, mul_one] at this
              omega
            · subst h
              have e' : (n + 1) * q = n * q + q := by ring
              omega
            · have : n * (i + 1) ≤ n * q := Nat.mul_le_mul_left n h
              have e' : (n + 1) * i = n * i + i := by ring
              rw [mul_add, mul_one] at this
              omega
          · rw [if_neg hd]; simp
        · rw [if_neg hL, mul_zero]
      · rw [if_neg hrK, zero_mul]
    · intro h; exact absurd (mem_range.mpr (by rw [add_mul]; omega)) h
  rw [v, Nat.mod_eq_of_lt (ht i hi)]

/-! ### One step for the quadratic form -/

/-- `∑ a i j v i v j`. -/
noncomputable def qf (m : ℕ) (a : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ := ∑ i ∈ range m, ∑ j ∈ range m, a i j * v i * v j

theorem qf_step (m : ℕ) (a : ℕ → ℕ → ℝ) (l r v : ℕ → ℝ) (sy : ∀ j, j < m → a (j + 1) 0 = a 0 (j + 1)) (h0 : a 0 0 = l 0 * l 0 + r 0)
    (hr : ∀ j, j < m → a 0 (j + 1) = l 0 * l (j + 1) + r (j + 1)) :
    qf (m + 1) a v = (∑ i ∈ range (m + 1), l i * v i) ^ 2 + r 0 * v 0 ^ 2 + 2 * v 0 * ∑ j ∈ range m, r (j + 1) * v (j + 1) +
      qf m (fun i j => a (i + 1) (j + 1) - l (i + 1) * l (j + 1)) (fun i => v (i + 1)) := by
  have e1 : qf (m + 1) a v = a 0 0 * v 0 * v 0 + ∑ j ∈ range m, a 0 (j + 1) * v 0 * v (j + 1) + ∑ i ∈ range m, a (i + 1) 0 * v (i + 1) * v 0 +
      ∑ i ∈ range m, ∑ j ∈ range m, a (i + 1) (j + 1) * v (i + 1) * v (j + 1) := by
    rw [qf, sum_range_succ', sum_range_succ']
    simp only [sum_range_succ' (fun j => a (_ + 1) j * v (_ + 1) * v j), sum_add_distrib]
    ring
  have e2 : ∑ i ∈ range m, a (i + 1) 0 * v (i + 1) * v 0 = ∑ j ∈ range m, a 0 (j + 1) * v 0 * v (j + 1) :=
    sum_congr rfl fun j hj => by rw [sy j (mem_range.mp hj)]; ring
  have e3 : ∑ j ∈ range m, a 0 (j + 1) * v 0 * v (j + 1) = l 0 * v 0 * ∑ j ∈ range m, l (j + 1) * v (j + 1) + v 0 * ∑ j ∈ range m, r (j + 1) * v (j + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hr j (mem_range.mp hj)]; ring
  have e4 : qf m (fun i j => a (i + 1) (j + 1) - l (i + 1) * l (j + 1)) (fun i => v (i + 1)) =
      ∑ i ∈ range m, ∑ j ∈ range m, a (i + 1) (j + 1) * v (i + 1) * v (j + 1) - (∑ j ∈ range m, l (j + 1) * v (j + 1)) ^ 2 := by
    rw [sq, sum_mul_sum, ← sum_sub_distrib, qf]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3, e4, h0, sum_range_succ']
  ring

theorem qf_low (m : ℕ) (a : ℕ → ℕ → ℝ) (l r v : ℕ → ℝ) {E F : ℝ} (hE : 0 ≤ E) (sy : ∀ j, j < m → a (j + 1) 0 = a 0 (j + 1))
    (h0 : a 0 0 = l 0 * l 0 + r 0) (hr : ∀ j, j < m → a 0 (j + 1) = l 0 * l (j + 1) + r (j + 1)) (hs : ∀ j, j < m → |r (j + 1)| ≤ E)
    (h1 : m * E + F ≤ r 0) (ih : (E + F) * ∑ i ∈ range m, v (i + 1) ^ 2 ≤ qf m (fun i j => a (i + 1) (j + 1) - l (i + 1) * l (j + 1)) (fun i => v (i + 1))) :
    F * ∑ i ∈ range (m + 1), v i ^ 2 ≤ qf (m + 1) a v := by
  rw [qf_step m a l r v sy h0 hr, sum_range_succ']
  have c : -(E * (m * v 0 ^ 2 + ∑ j ∈ range m, v (j + 1) ^ 2)) ≤ 2 * v 0 * ∑ j ∈ range m, r (j + 1) * v (j + 1) := by
    have : E * (m * v 0 ^ 2 + ∑ j ∈ range m, v (j + 1) ^ 2) = ∑ j ∈ range m, E * (v 0 ^ 2 + v (j + 1) ^ 2) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [this, mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    have h := abs_le.mp (hs j (mem_range.mp hj))
    have p : 0 ≤ (E - r (j + 1)) * (v 0 - v (j + 1)) ^ 2 := mul_nonneg (by linarith [h.2]) (sq_nonneg _)
    have q : 0 ≤ (E + r (j + 1)) * (v 0 + v (j + 1)) ^ 2 := mul_nonneg (by linarith [h.1]) (sq_nonneg _)
    nlinarith [p, q]
  have d := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v 0))
  have s := sq_nonneg (∑ i ∈ range (m + 1), l i * v i)
  linarith

/-! ### The invariant -/

/-- The conditions on the parameters. -/
structure Good (P : Par) : Prop where
  n2 : 2 ≤ P.n
  t1 : 1 ≤ P.t
  z1 : P.z + 1 ≤ P.w
  e1 : P.e + 1 ≤ P.w
  h1 : P.n * 2 ^ (2 * P.t) + 2 ^ P.z ≤ 2 ^ P.h
  w1 : 2 ^ P.h + 2 ^ P.z + ((2 * P.n + 1) * 2 ^ (2 * P.t) + 2 ^ (P.e + 1)) ≤ 2 ^ (P.w - 1)

theorem parOk_good {P : Par} (h : parOk P = true) : Good P := by
  simp only [parOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b, Nat.le_of_ble_eq_true c, Nat.le_of_ble_eq_true d, Nat.le_of_ble_eq_true e, Nat.le_of_ble_eq_true f⟩

/-- `m` rows are left, `k` rows are done; `a` is the matrix that is left. -/
structure Inv (P : Par) (m k B S : ℕ) (a : ℕ → ℕ → ℤ) : Prop where
  S1 : S < 2 ^ (P.w * m)
  S2 : ∀ j, j < m → slot P.w S j ≤ k * 2 ^ P.t
  B1 : ∀ i j, i < m → j < m → m * 2 ^ (2 * P.t) ≤ slot P.w B (P.n * i + j)
  B2 : ∀ i j, i < m → j < m → slot P.w B (P.n * i + j) < 2 ^ P.h + 2 ^ P.z
  ent : ∀ i j, i ≤ j → j < m → a i j = (slot P.w B (P.n * i + j) : ℤ) + 2 ^ (P.t - 1) * (slot P.w S i + slot P.w S j) - (2 ^ P.h + k * (2 ^ (P.t - 1) * 2 ^ (P.t - 1)))
  sym : ∀ i j, a i j = a j i

section
variable {P : Par}

theorem Good.w0 (G : Good P) : 0 < P.w := by have := G.z1; omega
theorem Good.ww (G : Good P) : 2 ^ P.w = 2 * 2 ^ (P.w - 1) := two_pow_pred G.w0
theorem Good.tt (_ : Good P) : 2 ^ (2 * P.t) = 2 ^ P.t * 2 ^ P.t := by rw [two_mul, pow_add]
theorem Good.nt (G : Good P) : P.n * 2 ^ P.t < 2 ^ P.w := by
  have a : 2 ^ P.t ≤ 2 ^ (2 * P.t) := Nat.pow_le_pow_right two_pos (by omega)
  have b := Nat.mul_le_mul_left P.n a
  have c := (Nat.le_add_right _ _).trans G.h1
  have d := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans G.w1
  have f := Nat.two_pow_pos (P.w - 1)
  exact (b.trans (c.trans d)).trans_lt (by rw [G.ww]; exact lt_mul_of_one_lt_left f one_lt_two)
theorem Good.tw (G : Good P) : P.t ≤ P.w := by
  have a := G.nt
  have b : 2 ^ P.t ≤ P.n * 2 ^ P.t := Nat.le_mul_of_pos_left _ (by have := G.n2; omega)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (b.trans a.le)

/-- The matrix that is left after a step. -/
theorem Inv.next (G : Good P) {m k B S : ℕ} {a : ℕ → ℕ → ℤ} (hk : m + 1 + k = P.n) (I : Inv P (m + 1) k B S a) {t : ℕ → ℕ}
    (ht : ∀ j, j < m + 1 → t j < 2 ^ P.t) :
    Inv P m (k + 1) ((B - packSum (P.w * P.n) (m + 1) t * packSum P.w (m + 1) t) / 2 ^ (P.w * (P.n + 1))) ((S + packSum P.w (m + 1) t) / 2 ^ P.w)
      (fun i j => a (i + 1) (j + 1) - ((t (i + 1) : ℤ) - 2 ^ (P.t - 1)) * ((t (j + 1) : ℤ) - 2 ^ (P.t - 1))) := by
  have tt : ∀ i j, i < m + 1 → j < m + 1 → t i * t j < 2 ^ (2 * P.t) := fun i j hi hj => by
    rw [G.tt]; exact Nat.mul_lt_mul'' (ht i hi) (ht j hj)
  have q1 : 2 ^ (2 * P.t) ≤ (m + 1) * 2 ^ (2 * P.t) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have qw : 2 ^ (2 * P.t) ≤ 2 ^ P.w := by
    have a : 2 ^ (2 * P.t) ≤ (2 * P.n + 1) * 2 ^ (2 * P.t) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have b := (a.trans (Nat.le_add_right _ (2 ^ (P.e + 1)))).trans ((Nat.le_add_left _ _).trans G.w1)
    exact b.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
  have out := fun i j (hj : j < P.n) => slot_outer (w := P.w) (n := P.n) t (K := m + 1) (by omega) (fun i j hi hj => (tt i j hi hj).trans_le qw) i hj
  have n0 : 0 < P.n := by omega
  have sub := slot_sub (w := P.w) (X := B) (Y := packSum (P.w * P.n) (m + 1) t * packSum P.w (m + 1) t) G.w0 fun q => by
    have hj := Nat.mod_lt q n0
    have o := out (q / P.n) (q % P.n) hj
    rw [Nat.div_add_mod] at o
    rw [o]
    split
    · next h => have b := I.B1 _ _ h.1 h.2; rw [Nat.div_add_mod] at b; exact ((tt _ _ h.1 h.2).le.trans q1).trans b
    · exact Nat.zero_le _
  have new : ∀ i j, i < m → j < m → slot P.w ((B - packSum (P.w * P.n) (m + 1) t * packSum P.w (m + 1) t) / 2 ^ (P.w * (P.n + 1))) (P.n * i + j) =
      slot P.w B (P.n * (i + 1) + (j + 1)) - t (i + 1) * t (j + 1) := fun i j hi hj => by
    rw [slot_div, show P.n + 1 + (P.n * i + j) = P.n * (i + 1) + (j + 1) by ring, sub, out (i + 1) (j + 1) (by omega), if_pos ⟨by omega, by omega⟩]
  have sum : S + packSum P.w (m + 1) t = packSum P.w (m + 1) (fun j => slot P.w S j + t j) := by
    rw [packSum_add, packSum_slot _ _ _ I.S1]
  have dig : ∀ j, j < m + 1 → slot P.w S j + t j ≤ (k + 1) * 2 ^ P.t := fun j hj => by
    have a := I.S2 j hj; have b := ht j hj; rw [add_mul, one_mul]; omega
  have dig' : ∀ j, j < m + 1 → slot P.w S j + t j < 2 ^ P.w := fun j hj =>
    ((dig j hj).trans (Nat.mul_le_mul_right _ (by omega))).trans_lt G.nt
  have S' : (S + packSum P.w (m + 1) t) / 2 ^ P.w = packSum P.w m (fun j => slot P.w S (j + 1) + t (j + 1)) := by
    rw [sum, packSum_succ_div _ _ _ (dig' 0 (Nat.succ_pos m))]
  have Sj : ∀ j, j < m → slot P.w ((S + packSum P.w (m + 1) t) / 2 ^ P.w) j = slot P.w S (j + 1) + t (j + 1) := fun j hj => by
    rw [S', slot_packSum _ _ _ (fun j hj => dig' (j + 1) (by omega)) j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S']; exact packSum_lt _ _ _ fun j hj => dig' (j + 1) (by omega)
  · intro j hj; rw [Sj j hj]; exact dig (j + 1) (by omega)
  · intro i j hi hj
    have a := I.B1 (i + 1) (j + 1) (by omega) (by omega); have b := tt (i + 1) (j + 1) (by omega) (by omega)
    rw [new i j hi hj]; rw [add_mul, one_mul] at a; omega
  · intro i j hi hj
    rw [new i j hi hj]; exact (Nat.sub_le _ _).trans_lt (I.B2 (i + 1) (j + 1) (by omega) (by omega))
  · intro i j hij hj
    have b := tt (i + 1) (j + 1) (by omega) (by omega)
    have a := I.B1 (i + 1) (j + 1) (by omega) (by omega)
    rw [I.ent (i + 1) (j + 1) (by omega) (by omega), new i j (by omega) hj, Sj i (by omega), Sj j hj, Nat.cast_sub (b.le.trans (q1.trans a))]
    push_cast; ring
  · intro i j; rw [I.sym (i + 1) (j + 1)]; ring

/-- The equations of the first row, from the tests. -/
theorem Inv.row (G : Good P) {m k B S r : ℕ} {a : ℕ → ℕ → ℤ} (hk : m + 1 + k = P.n) (I : Inv P (m + 1) k B S a) {t : ℕ → ℕ}
    (ht : ∀ j, j < m + 1 → t j < 2 ^ P.t) {l : ℕ} (hl : l + 2 ^ (P.t - 1) = t 0)
    (e : packSum P.w (m + 1) (slot P.w B) + 2 ^ (P.t - 1) * S + 2 ^ (P.t - 1) * slot P.w S 0 * packSum P.w (m + 1) (fun _ => 1) +
        (2 ^ P.e + l * 2 ^ (P.t - 1)) * packSum P.w (m + 1) (fun _ => 1) =
      l * packSum P.w (m + 1) t + (2 ^ P.h + k * (2 ^ (P.t - 1) * 2 ^ (P.t - 1))) * packSum P.w (m + 1) (fun _ => 1) + r)
    (r1 : r < 2 ^ (P.w * (m + 1)) → ∀ j, j < m → slot P.w r (j + 1) < 2 ^ (P.e + 1)) (r0 : slot P.w r 0 < 2 ^ (P.w - 1)) :
    ∀ j, j < m + 1 → (0 < j → slot P.w r j < 2 ^ (P.e + 1)) ∧
      a 0 j = ((t 0 : ℤ) - 2 ^ (P.t - 1)) * ((t j : ℤ) - 2 ^ (P.t - 1)) + ((slot P.w r j : ℤ) - 2 ^ P.e) := by
  have T2 := two_pow_pred G.t1
  have tt := G.tt
  have g1 := G.h1; have g2 := G.w1; have g3 := G.ww
  have E2 : 2 ^ (P.e + 1) = 2 * 2 ^ P.e := by rw [pow_succ, mul_comm]
  have hl' : (t 0 : ℤ) - 2 ^ (P.t - 1) = l := by rw [← hl]; push_cast; ring
  have ent0 := fun j hj => I.ent 0 j (Nat.zero_le j) hj
  rw [hl']
  have cO : ((2 : ℤ) ^ (P.t - 1)) = ((2 ^ (P.t - 1) : ℕ) : ℤ) := by push_cast; rfl
  simp only [cO] at ent0 ⊢
  generalize 2 ^ (P.t - 1) = O at *
  have OT : O ≤ 2 ^ P.t := by omega
  have oq : O * 2 ^ P.t ≤ 2 ^ (2 * P.t) := by rw [tt]; exact Nat.mul_le_mul_right _ OT
  have oo : O * O ≤ 2 ^ (2 * P.t) := by rw [tt]; exact Nat.mul_le_mul OT OT
  have t0 := ht 0 (Nat.succ_pos m)
  have lo : l * O ≤ 2 ^ (2 * P.t) := by rw [tt]; exact Nat.mul_le_mul (by omega) OT
  have kn : k * 2 ^ (2 * P.t) + 2 ^ (2 * P.t) ≤ P.n * 2 ^ (2 * P.t) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have ex : (2 * P.n + 1) * 2 ^ (2 * P.t) = 2 * (P.n * 2 ^ (2 * P.t)) + 2 ^ (2 * P.t) := by ring
  have oS : ∀ j, j < m + 1 → O * slot P.w S j ≤ k * 2 ^ (2 * P.t) := fun j hj =>
    (Nat.mul_le_mul_left O (I.S2 j hj)).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left k oq)
  have koo : k * (O * O) ≤ k * 2 ^ (2 * P.t) := Nat.mul_le_mul_left k oo
  have lt : ∀ j, j < m + 1 → l * t j ≤ 2 ^ (2 * P.t) := fun j hj => by rw [tt]; exact Nat.mul_le_mul (by omega) (ht j hj).le
  have B2 : ∀ j, j < m + 1 → slot P.w B j < 2 ^ P.h + 2 ^ P.z := fun j hj => by
    have := I.B2 0 j (Nat.succ_pos m) hj; rwa [mul_zero, zero_add] at this
  have Xl : ∀ j, j < m + 1 → slot P.w B j + O * slot P.w S j + O * slot P.w S 0 + (2 ^ P.e + l * O) < 2 ^ P.w := fun j hj => by
    have a := oS j hj; have b := oS 0 (Nat.succ_pos m); have c := B2 j hj
    rw [ex] at g2
    generalize 2 ^ (2 * P.t) = Q at *
    generalize 2 ^ P.w = W at *
    generalize 2 ^ (P.w - 1) = W1 at *
    generalize 2 ^ (P.e + 1) = E1 at *
    generalize 2 ^ P.e = E at *
    generalize 2 ^ P.z = Z at *
    generalize 2 ^ P.h = H at *
    generalize P.n * Q = NQ at *
    generalize k * Q = KQ at *
    omega
  have eX : packSum P.w (m + 1) (slot P.w B) + O * S + O * slot P.w S 0 * packSum P.w (m + 1) (fun _ => 1) +
      (2 ^ P.e + l * O) * packSum P.w (m + 1) (fun _ => 1) =
      packSum P.w (m + 1) (fun j => slot P.w B j + O * slot P.w S j + O * slot P.w S 0 + (2 ^ P.e + l * O)) := by
    rw [packSum_add_const, packSum_add_const, packSum_add, packSum_mul, packSum_slot _ _ _ I.S1]
  have hr : r < 2 ^ (P.w * (m + 1)) := by
    have := packSum_lt P.w (m + 1) _ Xl
    rw [← eX, e] at this
    omega
  have r1 := r1 hr
  have rl : ∀ j, j < m + 1 → slot P.w r j < 2 ^ (P.w - 1) := fun j hj => by
    rcases j with _ | j
    · exact r0
    · exact (r1 j (by omega)).trans_le ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans g2))
  have Yl : ∀ j, j < m + 1 → l * t j + (2 ^ P.h + k * (O * O)) + slot P.w r j < 2 ^ P.w := fun j hj => by
    have a := lt j hj; have b := rl j hj
    rw [ex] at g2
    generalize 2 ^ (2 * P.t) = Q at *
    generalize 2 ^ P.w = W at *
    generalize 2 ^ (P.w - 1) = W1 at *
    generalize 2 ^ (P.e + 1) = E1 at *
    generalize 2 ^ P.e = E at *
    generalize 2 ^ P.z = Z at *
    generalize 2 ^ P.h = H at *
    generalize P.n * Q = NQ at *
    generalize k * Q = KQ at *
    generalize k * (O * O) = KO at *
    omega
  have eY : l * packSum P.w (m + 1) t + (2 ^ P.h + k * (O * O)) * packSum P.w (m + 1) (fun _ => 1) + r =
      packSum P.w (m + 1) (fun j => l * t j + (2 ^ P.h + k * (O * O)) + slot P.w r j) := by
    rw [packSum_add, packSum_add_const, packSum_mul, packSum_slot _ _ _ hr]
  rw [eX, eY] at e
  intro j hj
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact r1 j (by omega)
  have q := packSum_injective _ _ _ _ Xl Yl e j hj
  have n := ent0 j hj
  rw [mul_zero, zero_add] at n
  have q' : ((slot P.w B j + O * slot P.w S j + O * slot P.w S 0 + (2 ^ P.e + l * O) : ℕ) : ℤ) = ((l * t j + (2 ^ P.h + k * (O * O)) + slot P.w r j : ℕ) : ℤ) := by rw [q]
  push_cast at q' n ⊢
  rw [n]
  linarith
end

/-! ### The loop -/

theorem frcN_eq {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := by cases v <;> rfl

theorem go_succ {w W s x c M O O2 Z TM HM E D HF ev m on sp cm B S hc : ℕ} (h : go w W s x c M O O2 Z TM HM E D HF ev (m + 1) on sp cm B S hc = true) :
    ∃ T0 T l r : ℕ, T = T0 &&& (TM * on) ∧ l = (T &&& M) - O ∧
      r = ((B &&& (M * on)) + O * S + O * (S &&& M) * on + (E + l * O) * on) - (l * T + hc * on) ∧ O ≤ T &&& M ∧
      l * T + hc * on ≤ (B &&& (M * on)) + O * S + O * (S &&& M) * on + (E + l * O) * on ∧ (r >>> w) &&& (HM * (on >>> w)) = 0 ∧
      D ≤ r &&& M ∧ r &&& M < HF ∧
      go w W s x c M O O2 Z TM HM E D HF ev m (on >>> w) (sp >>> (W - w)) (cm >>> W) ((B - ((T * sp) &&& cm) * T) >>> (W + w)) ((S + T) >>> w) (hc + O2) = true := by
  unfold go at h
  simp only [frcN_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.le_of_ble_eq_true h4,
    Nat.blt_eq.mp h5, h6⟩

theorem go_sound {P : Par} (G : Good P) {s x c Z ev : ℕ} : ∀ (m k on sp cm B S hc : ℕ) (a : ℕ → ℕ → ℤ), m + k = P.n →
    on = packSum P.w m (fun _ => 1) → sp = packSum (P.w * (P.n - 1)) m (fun _ => 1) → cm = (2 ^ P.t - 1) * packSum (P.w * P.n) m (fun _ => 1) →
    hc = 2 ^ P.h + k * (2 ^ (P.t - 1) * 2 ^ (P.t - 1)) → Inv P m k B S a →
    go P.w (P.w * P.n) s x c (2 ^ P.w - 1) (2 ^ (P.t - 1)) (2 ^ (P.t - 1) * 2 ^ (P.t - 1)) Z (2 ^ P.t - 1) (2 ^ P.w - 2 ^ (P.e + 1)) (2 ^ P.e)
      ((P.n + 1) * 2 ^ P.e) (2 ^ (P.w - 1)) ev m on sp cm B S hc = true →
    ∀ v : ℕ → ℝ, ((k : ℝ) + 1) * 2 ^ P.e * ∑ i ∈ range m, v i ^ 2 ≤ qf m (fun i j => (a i j : ℝ)) v
  | 0, k, on, sp, cm, B, S, hc, a, _, _, _, _, _, _, _, v => by simp [qf]
  | m + 1, k, on, sp, cm, B, S, hc, a, hk, hon, hsp, hcm, hhc, I, h, v => by
    obtain ⟨T0, T, l, r, hT, hl, hr, c1, c2, c3, c4, c5, c6⟩ := go_succ h
    have w0 := G.w0
    have mw : ∀ X : ℕ, X &&& (2 ^ P.w - 1) = slot P.w X 0 := fun X => by
      rw [Nat.and_two_pow_sub_one_eq_mod, slot_eq, mul_zero, pow_zero, Nat.div_one]
    have ones1 : ∀ w : ℕ, 0 < w → packSum w (m + 1) (fun _ => 1) / 2 ^ w = packSum w m (fun _ => 1) := fun w hw =>
      packSum_succ_div w m _ (Nat.one_lt_two_pow hw.ne')
    -- the row of the factor
    obtain ⟨t, ht, eT⟩ : ∃ t : ℕ → ℕ, (∀ j, j < m + 1 → t j < 2 ^ P.t) ∧ T = packSum P.w (m + 1) t :=
      ⟨fun j => slot P.w T0 j % 2 ^ P.t, fun j _ => Nat.mod_lt _ (Nat.two_pow_pos _), by rw [hT, hon, and_ones G.tw]⟩
    have ht' : ∀ j, j < m + 1 → t j < 2 ^ P.w := fun j hj => (ht j hj).trans_le (Nat.pow_le_pow_right two_pos G.tw)
    have T00 : T &&& (2 ^ P.w - 1) = t 0 := by rw [mw, eT, slot_packSum _ _ _ ht' 0 (Nat.succ_pos m)]
    rw [T00] at hl c1
    have B0 : B &&& ((2 ^ P.w - 1) * on) = packSum P.w (m + 1) (slot P.w B) := by
      rw [hon, and_ones le_rfl]
      exact packSum_congr _ _ fun j _ => Nat.mod_eq_of_lt (slot_lt _ _ _)
    rw [B0, mw S] at hr c2
    rw [mw] at c4 c5
    -- the tests
    have e := (Nat.add_sub_cancel' c2).symm
    rw [← hr, hhc, hon, eT] at e
    have r1 : r < 2 ^ (P.w * (m + 1)) → ∀ j, j < m → slot P.w r (j + 1) < 2 ^ (P.e + 1) := by
      intro rl j hj
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hon, ones1 _ w0, ← packSum_slot _ _ _ rl, packSum_succ_div _ _ _ (slot_lt _ _ _)] at c3
      exact slots_lt_of_and_hi _ _ _ _ G.e1 (fun j _ => slot_lt _ _ _) c3 j hj
    have row := I.row G hk ht (by rw [hl]; exact Nat.sub_add_cancel c1) e r1 c5
    -- the rest
    have next := I.next G hk ht
    have n1 : P.w * P.n - P.w = P.w * (P.n - 1) := by rw [Nat.mul_sub_one]
    have n0 := G.n2
    have wn : 0 < P.w * (P.n - 1) := Nat.mul_pos w0 (by omega)
    have wn' : 0 < P.w * P.n := Nat.mul_pos w0 (by omega)
    have U : (T * sp) &&& cm = packSum (P.w * P.n) (m + 1) t := by
      rw [eT, hsp, hcm]; exact spread t G.n2 (by omega) ht G.tw G.nt.le
    rw [U, eT, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show P.w * P.n + P.w = P.w * (P.n + 1) by ring] at c6
    have ih := go_sound G m (k + 1) _ _ _ _ _ _ _ (by omega) (by rw [hon, ones1 _ w0]) (by rw [n1, hsp, ones1 _ wn])
      (by rw [hcm, packSum_succ, mul_add, mul_left_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt, zero_add]
          rw [mul_one]
          exact (Nat.sub_lt (Nat.two_pow_pos _) one_pos).trans_le (Nat.pow_le_pow_right two_pos (G.tw.trans (Nat.le_mul_of_pos_right _ (by omega)))))
      (by rw [hhc]; ring) next c6 (fun i => v (i + 1))
    have E0 : (0 : ℝ) ≤ 2 ^ P.e := by positivity
    have E2 : (2 : ℝ) ^ (P.e + 1) = 2 * 2 ^ P.e := by rw [pow_succ, mul_comm]
    have nk : (P.n : ℝ) = m + 1 + k := by rw [← hk]; push_cast; ring
    refine qf_low m (fun i j => (a i j : ℝ)) (fun j => (t j : ℝ) - 2 ^ (P.t - 1)) (fun j => (slot P.w r j : ℝ) - 2 ^ P.e) v E0
      (fun j _ => by rw [I.sym]) ?_ ?_ ?_ ?_ ?_
    · have := (row 0 (Nat.succ_pos m)).2; rw [this]; push_cast; ring
    · intro j hj; have := (row (j + 1) (by omega)).2; rw [this]; push_cast; ring
    · intro j hj
      have q : ((slot P.w r (j + 1) : ℕ) : ℝ) < ((2 ^ (P.e + 1) : ℕ) : ℝ) := by exact_mod_cast (row (j + 1) (by omega)).1 (Nat.succ_pos j)
      push_cast at q; rw [E2] at q
      have q0 : (0 : ℝ) ≤ slot P.w r (j + 1) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    · have q : (((P.n + 1) * 2 ^ P.e : ℕ) : ℝ) ≤ (slot P.w r 0 : ℕ) := by exact_mod_cast c4
      push_cast at q; rw [nk] at q
      linarith
    · refine le_trans (le_of_eq ?_) (ih.trans (le_of_eq ?_))
      · push_cast; ring
      · congr 1; funext i j; push_cast; ring

/-! ### The theorem -/

/-- The entry `(i, j)` of the packed matrix. -/
def ent (P : Par) (A i j : ℕ) : ℤ := (slot P.w A (P.n * min i j + max i j) : ℤ) - 2 ^ P.z

/-- **Soundness of the test**: the packed matrix is definite, with the lower bound `2 ^ e`. -/
theorem pd_sound {P : Par} {A : ℕ} (h : pd P A = true) (v : ℕ → ℝ) :
    2 ^ P.e * ∑ i ∈ range P.n, v i ^ 2 ≤ ∑ i ∈ range P.n, ∑ j ∈ range P.n, (ent P A i j : ℝ) * v i * v j := by
  unfold pd at h
  simp only [frcN_eq, Bool.and_eq_true] at h
  obtain ⟨g, h1, h2⟩ := h
  have G := parOk_good g
  have w0 := G.w0
  have n0 := G.n2
  have wn' : 0 < P.w * P.n := Nat.mul_pos w0 (by omega)
  have wn : 0 < P.w * (P.n - 1) := Nat.mul_pos w0 (by omega)
  have h1 : A &&& ((2 ^ P.w - 2 ^ (P.z + 1)) * ones P.w (P.n * P.n)) = 0 := Nat.eq_of_beq_eq_true h1
  have al : ones P.w (P.n * P.n) = packSum P.w (P.n * P.n) (fun _ => 1) := ones_eq _ _ w0
  -- the lanes of the matrix
  have lane : ∀ q, q < P.n * P.n → slot P.w A q < 2 ^ (P.z + 1) := by
    intro q hq
    have A' : A &&& ((2 ^ P.w - 1) * packSum P.w (P.n * P.n) (fun _ => 1)) = packSum P.w (P.n * P.n) (slot P.w A) := by
      rw [and_ones le_rfl]; exact packSum_congr _ _ fun j _ => Nat.mod_eq_of_lt (slot_lt _ _ _)
    refine slots_lt_of_and_hi P.w (P.z + 1) (P.n * P.n) (slot P.w A) G.z1 (fun j _ => slot_lt _ _ _) ?_ q hq
    rw [← A', ← al, Nat.and_assoc, Nat.and_comm ((2 ^ P.w - 1) * _), ← Nat.and_assoc, h1, Nat.zero_and]
  have Z2 : 2 ^ (P.z + 1) = 2 ^ P.z + 2 ^ P.z := by rw [pow_succ, mul_two]
  have hz : 2 ^ P.z ≤ 2 ^ P.h := (Nat.le_add_left _ _).trans G.h1
  have hw : 2 ^ P.h + 2 ^ P.z ≤ 2 ^ (P.w - 1) := (Nat.le_add_right _ _).trans G.w1
  have ww : 2 ^ (P.w - 1) ≤ 2 ^ P.w := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have B : ∀ q, q < P.n * P.n → slot P.w (A + (2 ^ P.h - 2 ^ P.z) * packSum P.w (P.n * P.n) (fun _ => 1)) q = slot P.w A q + (2 ^ P.h - 2 ^ P.z) := by
    intro q hq
    have hlt : ∀ j, j < P.n * P.n → slot P.w A j + (2 ^ P.h - 2 ^ P.z) < 2 ^ P.w := fun j hj => by have := lane j hj; omega
    have lo := slot_mod P.w (A + (2 ^ P.h - 2 ^ P.z) * packSum P.w (P.n * P.n) (fun _ => 1)) (P.n * P.n) q hq
    have eA : A % 2 ^ (P.w * (P.n * P.n)) = packSum P.w (P.n * P.n) (slot P.w A) := by
      rw [← packSum_slot P.w (P.n * P.n) (A % 2 ^ (P.w * (P.n * P.n))) (Nat.mod_lt _ (Nat.two_pow_pos _))]
      exact packSum_congr _ _ fun j hj => slot_mod _ _ _ _ hj
    rw [← lo, ← Nat.mod_add_mod, eA, ← packSum_add_const, Nat.mod_eq_of_lt (packSum_lt _ _ _ hlt), slot_packSum _ _ _ hlt q hq]
  have idx : ∀ i j, i < P.n → j < P.n → P.n * i + j < P.n * P.n := fun i j hi hj => by
    have : P.n * (i + 1) ≤ P.n * P.n := Nat.mul_le_mul_left _ hi
    rw [mul_add, mul_one] at this; omega
  have cz : ((2 ^ P.h - 2 ^ P.z : ℕ) : ℤ) = 2 ^ P.h - 2 ^ P.z := by rw [Nat.cast_sub hz]; push_cast; rfl
  have s0 : ∀ j, slot P.w 0 j = 0 := fun j => by rw [slot_eq, Nat.zero_div, Nat.zero_mod]
  have I : Inv P P.n 0 (A + (2 ^ P.h - 2 ^ P.z) * packSum P.w (P.n * P.n) (fun _ => 1)) 0 (ent P A) := by
    refine ⟨Nat.two_pow_pos _, fun j _ => by rw [s0]; exact Nat.zero_le _, fun i j hi hj => ?_, fun i j hi hj => ?_, fun i j hij hj => ?_, fun i j => ?_⟩
    · rw [B _ (idx i j hi hj)]
      have := G.h1
      exact (Nat.le_sub_of_add_le this).trans (Nat.le_add_left _ _)
    · rw [B _ (idx i j hi hj)]
      have := lane _ (idx i j hi hj); omega
    · rw [B _ (idx i j (by omega) hj), ent, min_eq_left hij, max_eq_right hij, s0, s0, Nat.cast_add, cz]
      push_cast; ring
    · rw [ent, ent, min_comm, max_comm]
  have hp : mask P.t = 2 ^ P.t - 1 := mask_eq _
  have hpw : mask P.w = 2 ^ P.w - 1 := mask_eq _
  have n1 : P.w * P.n - P.w = P.w * (P.n - 1) := by rw [Nat.mul_sub_one]
  have H := go_sound G P.n 0 _ _ _ _ _ (2 ^ P.h) (ent P A) (by omega) rfl rfl rfl (by rw [zero_mul, add_zero]) I (by
    rw [← ones_eq _ _ w0, ← ones_eq _ _ wn, ← ones_eq _ _ wn', ← n1, ← hp, ← hpw, ← al]
    exact h2) v
  simpa [qf] using H

/-- The entries as a function on `Fin n`. -/
theorem pd_pos {P : Par} {A : ℕ} (h : pd P A = true) {v : ℕ → ℝ} (hv : ∃ i < P.n, v i ≠ 0) :
    0 < ∑ i ∈ range P.n, ∑ j ∈ range P.n, (ent P A i j : ℝ) * v i * v j := by
  obtain ⟨i, hi, h0⟩ := hv
  refine lt_of_lt_of_le ?_ (pd_sound h v)
  refine mul_pos (by positivity) (sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_range.mpr hi, by positivity⟩)
end T21.Pd
