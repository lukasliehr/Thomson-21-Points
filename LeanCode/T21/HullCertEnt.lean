import T21.HullCertLib

/-! # Meaning of the entries of the table with nine labels -/
noncomputable section
namespace T21.HC9
open Finset T21.Hull27 CaseGeometry T21.Cls
open T21.HC1 (Dat Good Base bt fld_eq land_eq bt_lt and2_iff' vg va qa typ)

theorem cod_lt : ∀ k < 16, cod k % 8 < 4 ∧ cod k / 8 < 4 := by decide +kernel
/-- the codes of two sides cancel only if the colours are exchanged -/
theorem cod_swap : ∀ k < 16, ∀ k' < 16, (cod k + cod k') % 4 = 0 → (cod k + cod k') / 8 % 4 = 0 → k' = k / 4 + 4 * (k % 4) := by decide +kernel

/-- The entry `e`: bytes of the key, bounds, and codes. -/
structure Ent (C : Dat) (DT h0 e : ℕ) : Prop where
  ex : ∃ v, Good C (qk DT (bt e 72 8)) (qk DT (bt e 80 8)) (qk DT (bt e 88 8)) v ∧ ∀ l0 l1 l2 : Bool,
    h0 + e / 2 ^ 96 + 131072 * (l0.toNat + l1.toNat + l2.toNat) ≤ v l0 l1 l2 + (l0.toNat * bt e 0 18 + l1.toNat * bt e 24 18 + l2.toNat * bt e 48 18)
  c0 : bt e 18 6 = 2 * cod (qk DT (bt e 72 8) % 16)
  c1 : bt e 42 6 = 2 * cod (qk DT (bt e 80 8) % 16)
  c2 : bt e 66 6 = 2 * cod (qk DT (bt e 88 8) % 16)

/-- the value for three long sides is free -/
def ttt (v : Bool → Bool → Bool → ℕ) (w : ℕ) (a b c : Bool) : ℕ := if (a && b && c) = true then w else v a b c
theorem good_ttt {C : Dat} {q0 q1 q2 : ℕ} {v : Bool → Bool → Bool → ℕ} (h : Good C q0 q1 q2 v) (w : ℕ) : Good C q0 q1 q2 (ttt v w) := by
  intro D Y x y z p m d0 d1 d2 x0 x1 x2 s nl f
  refine h D Y x y z p m d0 d1 d2 x0 x1 x2 s nl ?_
  have : ttt v w (HC1.long Y y z) (HC1.long Y x z) (HC1.long Y x y) = v (HC1.long Y y z) (HC1.long Y x z) (HC1.long Y x y) := by
    unfold ttt; rw [if_neg]; intro e; simp only [Bool.and_eq_true] at e; exact nl ⟨e.1.1, e.1.2, e.2⟩
  rwa [this] at f

theorem mod16 (q : ℕ) : Nat.land q 15 = q % 16 := Nat.and_two_pow_sub_one_eq_mod q 4

theorem cell_sound {C : Dat} {DT h0 r e s0 s1 s2 a b c d f g : ℕ} (G : Good C (qa r s0) (qa r s1) (qa r s2) (vg r 120 a b c d f g))
    (h : cell DT h0 r e s0 s1 s2 a b c d f g = true) : Ent C DT h0 e := by
  obtain ⟨h1, h2⟩ := and2_iff'.mp h
  obtain ⟨k0, h1⟩ := and2_iff'.mp h1
  obtain ⟨k1, h1⟩ := and2_iff'.mp h1
  obtain ⟨k2, h1⟩ := and2_iff'.mp h1
  obtain ⟨m0, h1⟩ := and2_iff'.mp h1
  obtain ⟨m1, m2⟩ := and2_iff'.mp h1
  obtain ⟨b0, h2⟩ := and2_iff'.mp h2
  obtain ⟨b1, h2⟩ := and2_iff'.mp h2
  obtain ⟨b2, h2⟩ := and2_iff'.mp h2
  obtain ⟨b3, h2⟩ := and2_iff'.mp h2
  obtain ⟨b4, h2⟩ := and2_iff'.mp h2
  obtain ⟨b5, b6⟩ := and2_iff'.mp h2
  have k0 := Nat.eq_of_beq_eq_true k0
  have k1 := Nat.eq_of_beq_eq_true k1
  have k2 := Nat.eq_of_beq_eq_true k2
  have m0 := Nat.eq_of_beq_eq_true m0
  have m1 := Nat.eq_of_beq_eq_true m1
  have m2 := Nat.eq_of_beq_eq_true m2
  rw [fld_eq e 72 8 (rfl : 255 = 2 ^ 8 - 1)] at k0; rw [fld_eq e 80 8 (rfl : 255 = 2 ^ 8 - 1)] at k1; rw [fld_eq e 88 8 (rfl : 255 = 2 ^ 8 - 1)] at k2
  rw [← k0, fld_eq e 18 6 (rfl : 63 = 2 ^ 6 - 1), mod16] at m0; rw [← k1, fld_eq e 42 6 (rfl : 63 = 2 ^ 6 - 1), mod16] at m1; rw [← k2, fld_eq e 66 6 (rfl : 63 = 2 ^ 6 - 1), mod16] at m2
  have sh : Nat.shiftRight e 96 = e / 2 ^ 96 := Nat.shiftRight_eq_div_pow e 96
  have n0 : Nat.land e 262143 = bt e 0 18 := land_eq e 18 rfl
  have n1 : Nat.land (Nat.shiftRight e 24) 262143 = bt e 24 18 := fld_eq e 24 18 rfl
  have n2 : Nat.land (Nat.shiftRight e 48) 262143 = bt e 48 18 := fld_eq e 48 18 rfl
  rw [sh] at b0 b1 b2 b3 b4 b5 b6; rw [n0] at b1 b2 b6; rw [n1] at b2 b3 b4; rw [n2] at b4 b5 b6
  have b0 : h0 + e / 2 ^ 96 ≤ va r 120 := Nat.ble_eq.mp b0
  have b1 : h0 + e / 2 ^ 96 + 131072 ≤ va r a + bt e 0 18 := Nat.ble_eq.mp b1
  have b2 : h0 + e / 2 ^ 96 + 262144 ≤ va r b + (bt e 0 18 + bt e 24 18) := Nat.ble_eq.mp b2
  have b3 : h0 + e / 2 ^ 96 + 131072 ≤ va r c + bt e 24 18 := Nat.ble_eq.mp b3
  have b4 : h0 + e / 2 ^ 96 + 262144 ≤ va r d + (bt e 24 18 + bt e 48 18) := Nat.ble_eq.mp b4
  have b5 : h0 + e / 2 ^ 96 + 131072 ≤ va r f + bt e 48 18 := Nat.ble_eq.mp b5
  have b6 : h0 + e / 2 ^ 96 + 262144 ≤ va r g + (bt e 48 18 + bt e 0 18) := Nat.ble_eq.mp b6
  refine ⟨⟨_, by rw [k0, k1, k2]; exact good_ttt G (h0 + e / 2 ^ 96 + 393216), ?_⟩, m0, m1, m2⟩
  generalize e / 2 ^ 96 = x at *; generalize bt e 0 18 = y0 at *; generalize bt e 24 18 = y1 at *; generalize bt e 48 18 = y2 at *
  intro l0 l1 l2
  cases l0 <;> cases l1 <;> cases l2 <;> simp [ttt, vg] <;> omega

theorem cello_sound {C : Dat} {DT h0 s r e : ℕ} (hb : Base C r) (h : cello DT h0 s r e = true) : Ent C DT h0 e := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hb.good6
  match s, h with
  | 0, h => exact cell_sound g0 h
  | 1, h => exact cell_sound g1 h
  | 2, h => exact cell_sound g2 h
  | 3, h => exact cell_sound g3 h
  | 4, h => exact cell_sound g4 h
  | s + 5, h => exact cell_sound g5 h

/-- **Every entry of the table is a consequence of the checks at the nodes.** -/
theorem cells_sound {C : Dat} {DT h0 B nB P O : ℕ} (hb : ∀ i < nB, Base C (typ B i)) :
    ∀ {n j : ℕ}, cells DT h0 B nB P O n j = true → ∀ i, j ≤ i → i < j + n → Ent C DT h0 (entry P i)
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, j, h, i, h1, h2 => by
    obtain ⟨h3, h4⟩ := and2_iff'.mp h
    rcases Nat.lt_or_ge j i with l | l
    · exact cells_sound hb (n := n) (j := j + 1) h4 i l (by omega)
    · obtain rfl : i = j := by omega
      obtain ⟨h5, h6⟩ := and2_iff'.mp h3
      exact cello_sound (hb _ (Nat.ble_eq.mp h5)) h6
end T21.HC9
