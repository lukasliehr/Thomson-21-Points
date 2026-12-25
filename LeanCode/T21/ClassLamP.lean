import T21.ClassLamK
import T21.FaceLane

/-! # The packed part of the class test -/
namespace T21.Ref.Lam
open T21.Face T21.Face.K

/-- `T` is packed from `f`, all lanes are at most `M` -/
def Pk (n T : ℕ) (f : ℕ → ℕ) (M : ℕ) : Prop := T = pack n f ∧ ∀ i < n, f i ≤ M

theorem Pk.add {n T T' M M' : ℕ} {f f' : ℕ → ℕ} (h : Pk n T f M) (h' : Pk n T' f' M') : Pk n (Nat.add T T') (fun i => f i + f' i) (M + M') :=
  ⟨by show T + T' = _; rw [h.1, h'.1, pack_add], fun i hi => Nat.add_le_add (h.2 i hi) (h'.2 i hi)⟩
theorem Pk.mul {n T M : ℕ} {f : ℕ → ℕ} (h : Pk n T f M) (c : ℕ) : Pk n (Nat.mul c T) (fun i => c * f i) (c * M) :=
  ⟨by show c * T = _; rw [h.1, pack_mul], fun i hi => Nat.mul_le_mul_left c (h.2 i hi)⟩
theorem Pk.con {n o : ℕ} (h : Pk n o (fun _ => 1) 1) (c : ℕ) : Pk n (Nat.mul c o) (fun _ => c) c := by
  have := h.mul c; simpa only [mul_one] using this

theorem tb_lane (T i : ℕ) : (lane T i).testBit 63 = T.testBit (64 * i + 63) := by
  show ((T >>> (64 * i)) % 2 ^ 64).testBit 63 = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp

theorem tb_top {n i : ℕ} (hi : i < n) : (pack n fun _ => 9223372036854775808).testBit (64 * i + 63) = true := by
  rw [← tb_lane, lane_pack (fun _ _ => by norm_num) hi]; decide

theorem ge_sound {n P N Mp Mq : ℕ} {p q : ℕ → ℕ} (hP : Pk n P p Mp) (hN : Pk n N q Mq) (h1 : Mp < 9223372036854775808) (h2 : Mq ≤ 9223372036854775808) {i : ℕ}
    (hi : i < n) (h : (ge (pack n fun _ => 9223372036854775808) P N).testBit (64 * i + 63) = true) : q i ≤ p i := by
  have e : P + (pack n fun _ => 9223372036854775808) = N + pack n fun i => p i + 9223372036854775808 - q i := by
    rw [hP.1, hN.1, pack_add, pack_add]
    exact pack_congr fun i hi => by have := hN.2 i hi; omega
  have h : ((P + pack n fun _ => 9223372036854775808) - N).testBit (64 * i + 63) = true := h
  rw [e, Nat.add_sub_cancel_left, ← tb_lane, lane_pack (fun i hi => by have := hP.2 i hi; omega) hi] at h
  have := Nat.ge_two_pow_of_testBit h
  have := hN.2 i hi
  norm_num at *
  omega

/-- the test of one lane with the bound `FP - FN` of the square -/
def Two (FP FN rK u1 u2 u3 u4 u5 tt x8 x9 x10 x11 x12 : ℕ) : Prop :=
  FN + (u1 * x8 + u5 * x12) ≤ FP + u2 * x9 ∨ (x10 ≤ rK ∧ FN + (u1 * x8 + u3 * x10) ≤ FP + (u2 * x9 + (u4 * x11 + tt)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem vecs_sound {n o v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 D e T a1 b2 up un a2 b1 vp vn l1 l0 l2 n2 n3 n0 lp ln m5 m4 m6 m7 q4 q6 mp mq u1 u2 u3 u4 u5 tt rK rE : ℕ}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℕ → ℕ} (ho : Pk n o (fun _ => 1) 1)
    (h0 : Pk n v0 x0 134217728) (h1 : Pk n v1 x1 134217728) (h2 : Pk n v2 x2 134217728) (h3 : Pk n v3 x3 134217728) (h4 : Pk n v4 x4 134217728) (h5 : Pk n v5 x5 134217728)
    (h6 : Pk n v6 x6 134217728) (h7 : Pk n v7 x7 134217728) (h8 : Pk n v8 x8 1073741824) (h9 : Pk n v9 x9 1073741824) (h10 : Pk n v10 x10 1073741824)
    (h11 : Pk n v11 x11 1073741824) (h12 : Pk n v12 x12 1073741824) (h13 : Pk n v13 x13 1073741824)
    (b1' : l1 + l0 + l2 + n2 + n3 + n0 + m5 + m4 + m6 + m7 + q4 + q6 ≤ 4294967296) (b2' : lp + ln + mp + mq ≤ 576460752303423488) (b3 : u1 + u2 + u3 + u4 ≤ 2147483648)
    (b5 : tt + rK + rE ≤ 1152921504606846976)
    (c0 : cd (67108864 * (D - e)) D ≤ 1152921504606846976) (c1 : a1 * e / D ≤ 1073741824) (c2 : up * 67108864 ≤ 576460752303423488) (c3 : cd (a1 * T) D ≤ 1073741825)
    (c4 : cd (a1 * e * 67108864) D ≤ 576460752303423488) (c5 : un * 67108864 ≤ 576460752303423488) (c6 : 67108864 * (D + e) / D ≤ 1152921504606846976)
    (c7 : a2 * e * 67108864 / D ≤ 576460752303423488) (c8 : vn * 67108864 ≤ 576460752303423488) (c9 : cd (a2 * e) D ≤ 1073741825) (c10 : cd (a2 * T) D ≤ 1073741825)
    (c11 : vp * 67108864 ≤ 576460752303423488)
    (H : vecs o (Nat.mul 9223372036854775808 o) v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 D e T a1 b2 up un a2 b1 vp vn l1 l0 l2 n2 n3 n0 lp ln m5 m4 m6 m7 q4 q6 mp mq
      u1 u2 u3 u4 u5 tt rK rE = true) {i : ℕ} (hi : i < n) :
    x13 i ≤ rE ∨ Two 0 0 rK u1 u2 u3 u4 u5 tt (x8 i) (x9 i) (x10 i) (x11 i) (x12 i) ∨
    (cd (67108864 * (D - e)) D ≤ x0 i ∧ cd (a1 * T) D * x2 i + (cd (a1 * T) D + cd (a1 * e * 67108864) D + un * 67108864) ≤ a1 * e / D * x0 i + up * 67108864 ∧
      Two (l1 * x1 i + (l0 * x0 i + (l2 * x2 i + lp))) (n2 * x2 i + (n3 * x3 i + (n0 * x0 i + (ln + n2 + n3 + n0)))) rK u1 u2 u3 u4 u5 tt (x8 i) (x9 i) (x10 i) (x11 i) (x12 i)) ∨
    (x4 i + 1 ≤ 67108864 * (D + e) / D ∧
      cd (a2 * e) D * x4 i + (cd (a2 * T) D * x6 i + (cd (a2 * e) D + cd (a2 * T) D + vp * 67108864)) ≤ a2 * e * 67108864 / D + vn * 67108864 ∧
      Two (m5 * x5 i + (m4 * x4 i + (m6 * x6 i + (m7 * x7 i + mp)))) (q4 * x4 i + (q6 * x6 i + (mq + q4 + q6))) rK u1 u2 u3 u4 u5 tt (x8 i) (x9 i) (x10 i) (x11 i) (x12 i)) := by
  have w1 : u5 ≤ 4294967295 → u1 * 1073741824 + u5 * 1073741824 ≤ 9223372036854775808 := by clear * - b3; omega
  have w2 : u1 * 1073741824 + u3 * 1073741824 ≤ 9223372036854775808 := by clear * - b3; omega
  have w3 : cd (67108864 * (D - e)) D ≤ 9223372036854775808 := c0.trans (by norm_num)
  have w4 : a1 * e / D * 134217728 + up * 67108864 < 9223372036854775808 := by clear * - c1 c2; omega
  have w5 : cd (a1 * T) D * 134217728 + (cd (a1 * T) D + cd (a1 * e * 67108864) D + un * 67108864) ≤ 9223372036854775808 :=
    (show ∀ x y z : ℕ, x ≤ 1073741825 → y ≤ 576460752303423488 → z ≤ 576460752303423488 → x * 134217728 + (x + y + z) ≤ 9223372036854775808 by intros; linarith) _ _ _ c3 c4 c5
  have w6 : 134217728 + 1 ≤ 9223372036854775808 := by norm_num
  have w7 : a2 * e * 67108864 / D + vn * 67108864 < 9223372036854775808 := by clear * - c7 c8; omega
  have w8 : cd (a2 * e) D * 134217728 + (cd (a2 * T) D * 134217728 + (cd (a2 * e) D + cd (a2 * T) D + vp * 67108864)) ≤ 9223372036854775808 :=
    (show ∀ x y z : ℕ, x ≤ 1073741825 → y ≤ 1073741825 → z ≤ 576460752303423488 → x * 134217728 + (y * 134217728 + (x + y + z)) ≤ 9223372036854775808 by intros; linarith) _ _ _ c9 c10 c11
  have w10 : u2 * 1073741824 < 9223372036854775808 := by clear * - b3; omega
  have w11 : u2 * 1073741824 + (u4 * 1073741824 + tt) < 9223372036854775808 := by clear * - b3 b5; omega
  have w12 : l1 * 134217728 + (l0 * 134217728 + (l2 * 134217728 + lp)) ≤ 2305843009213693952 := by clear * - b1' b2'; omega
  have w13 : n2 * 134217728 + (n3 * 134217728 + (n0 * 134217728 + (ln + n2 + n3 + n0))) ≤ 2305843009213693952 := by clear * - b1' b2'; omega
  have w14 : m5 * 134217728 + (m4 * 134217728 + (m6 * 134217728 + (m7 * 134217728 + mp))) ≤ 2305843009213693952 := by clear * - b1' b2'; omega
  have w15 : q4 * 134217728 + (q6 * 134217728 + (mq + q4 + q6)) ≤ 2305843009213693952 := by clear * - b1' b2'; omega
  have w16 : rK < 9223372036854775808 := by clear * - b5; omega
  have w17 : rE < 9223372036854775808 := by clear * - b5; omega
  have w9 : 67108864 * (D + e) / D < 9223372036854775808 := lt_of_le_of_lt c6 (by norm_num)
  have hh : Nat.mul 9223372036854775808 o = pack n fun _ => 9223372036854775808 := (ho.con 9223372036854775808).1
  unfold vecs at H
  rw [hh] at H
  have hLP := (h1.mul l1).add ((h0.mul l0).add ((h2.mul l2).add (ho.con lp)))
  have hLN := (h2.mul n2).add ((h3.mul n3).add ((h0.mul n0).add (ho.con (ln + n2 + n3 + n0))))
  have hUP := (h5.mul m5).add ((h4.mul m4).add ((h6.mul m6).add ((h7.mul m7).add (ho.con mp))))
  have hUN := (h4.mul q4).add ((h6.mul q6).add (ho.con (mq + q4 + q6)))
  have hA1 := (h8.mul u1).add (h12.mul u5)
  have hB1 := h9.mul u2
  have hA2 := (h8.mul u1).add (h10.mul u3)
  have hB2 := (h9.mul u2).add ((h11.mul u4).add (ho.con tt))
  have E := congrArg (fun z => Nat.testBit z (64 * i + 63)) (Nat.eq_of_beq_eq_true H)
  have E : (((pack n fun _ => 9223372036854775808) &&& _ : ℕ)).testBit (64 * i + 63) = (pack n fun _ => 9223372036854775808).testBit (64 * i + 63) := E
  rw [Nat.testBit_and, tb_top hi, Bool.true_and] at E
  have tw : ∀ {FP FN Mp Mn : ℕ} {f g : ℕ → ℕ}, Pk n FP f Mp → Pk n FN g Mn → Mp ≤ 2305843009213693952 → Mn ≤ 2305843009213693952 →
      (two (pack n fun _ => 9223372036854775808) (cond (Nat.ble u5 4294967295) (pack n fun _ => 9223372036854775808) 0) (ge (pack n fun _ => 9223372036854775808) (Nat.mul rK o) v10)
        FP FN (Nat.add (Nat.mul u1 v8) (Nat.mul u5 v12)) (Nat.mul u2 v9) (Nat.add (Nat.mul u1 v8) (Nat.mul u3 v10)) (Nat.add (Nat.mul u2 v9) (Nat.add (Nat.mul u4 v11) (Nat.mul tt o)))).testBit
          (64 * i + 63) = true → Two (f i) (g i) rK u1 u2 u3 u4 u5 tt (x8 i) (x9 i) (x10 i) (x11 i) (x12 i) := by
    intro FP FN Mp Mn f g hf hg m1 m2 t
    have t : ((_ &&& _ : ℕ) ||| (_ &&& _ : ℕ)).testBit (64 * i + 63) = true := t
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at t
    rcases t with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · left
      by_cases hu : Nat.ble u5 4294967295 = true
      · have hu := Nat.le_of_ble_eq_true hu
        exact ge_sound (hf.add hB1) (hg.add hA1) (by clear * - w10 m1 b3; omega) (by clear * - b3 hu m2; omega) hi t2
      · rw [Bool.not_eq_true] at hu; rw [hu] at t1; simp at t1
    · right
      exact ⟨ge_sound (ho.con rK) h10 w16 (by norm_num) hi t1, ge_sound (hf.add hB2) (hg.add hA2) (by clear * - m1 b3 b5; omega) (by clear * - m2 b3; omega) hi t2⟩
  have E : ((_ ||| ((((_ &&& _ : ℕ) ||| (_ &&& _ : ℕ) : ℕ)) ||| ((_ &&& (_ &&& _ : ℕ) : ℕ) ||| (_ &&& (_ &&& _ : ℕ) : ℕ) : ℕ) : ℕ) : ℕ)).testBit (64 * i + 63) = true := E
  rw [Nat.testBit_or, Bool.or_eq_true] at E
  rcases E with E | E
  · exact Or.inl (ge_sound (ho.con rE) h13 w17 (by norm_num) hi E)
  rw [Nat.testBit_or, Bool.or_eq_true] at E
  rcases E with E | E
  · right; left
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at E
    rcases E with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · left
      by_cases hu : Nat.ble u5 4294967295 = true
      · have hu := Nat.le_of_ble_eq_true hu
        have := ge_sound hB1 hA1 w10 (w1 hu) hi t2
        simpa using this
      · rw [Bool.not_eq_true] at hu; rw [hu] at t1; simp at t1
    · right
      refine ⟨ge_sound (ho.con rK) h10 w16 (by norm_num) hi t1, ?_⟩
      have := ge_sound hB2 hA2 w11 w2 hi t2
      simpa using this
  right; right
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at E
  rcases E with ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩
  · left
    exact ⟨ge_sound h0 (ho.con _) (by norm_num) w3 hi t1,
      ge_sound ((h0.mul _).add (ho.con _)) ((h2.mul _).add (ho.con _)) w4
        w5 hi t2,
      tw hLP hLN w12 w13 t3⟩
  · right
    exact ⟨ge_sound (ho.con _) (h4.add ho) w9 w6 hi t1,
      ge_sound (ho.con _) ((h4.mul _).add ((h6.mul _).add (ho.con _))) w7
        w8 hi t2,
      tw hUP hUN w14 w15 t3⟩

/-- the vector of ones -/
theorem ones (n : ℕ) : pack n (fun _ => 1) * 18446744073709551615 + 1 = 18446744073709551616 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; simp only [pack]; ring
theorem ones_div (n : ℕ) : (18446744073709551616 ^ n - 1) / 18446744073709551615 = pack n fun _ => 1 := by
  rw [← ones n, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by norm_num)]
theorem Pk.cut {n M : ℕ} (T : ℕ) (h : ∀ i < n, lane T i ≤ M) : Pk n (Nat.land T (18446744073709551616 ^ n - 1)) (lane T) M := by
  refine ⟨?_, h⟩
  have e : Nat.land T (18446744073709551616 ^ n - 1) = T % 18446744073709551616 ^ n := by
    rw [show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, ← pow_mul]; exact Nat.and_two_pow_sub_one_eq_mod T (64 * n)
  rw [e]
  have b : T % 18446744073709551616 ^ n < 18446744073709551616 ^ n := Nat.mod_lt _ (by positivity)
  rw [← pack_lane b]
  refine pack_congr fun i hi => ?_
  rw [lane_eq, lane_eq, show n = i + (n - i) by omega, pow_add, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
end T21.Ref.Lam
