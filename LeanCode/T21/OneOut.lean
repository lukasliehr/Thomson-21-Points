import T21.OneOutC
import T21.OneCell

/-! # The packed test for pairs that are not edges: meaning

`opp_sound`, `far_sound`: from the tests of `T21/OneKer.lean` to inequalities between a series of degree 7 and `1/ρ` on `[con%, 2]`. -/
noncomputable section
namespace T21.One.K
/-- The series with coefficients `a` for `P_0..P_7` and `-b` for the same polynomials, in the basis of `T21.Face.leg2`. -/
def hl (a b : List Nat) : List Nat := a ++ (List.replicate 27 0 ++ b)
end T21.One.K
namespace T21.One
open Finset Real T21.Face T21.Face.K T21.One.K

/-! ### Kernel functions -/
theorem all12 {f : ℕ → Bool} {n : ℕ} (h : allR (fun i => Nat.ble n i || f i) 12 0 = true) {i : ℕ} (hi : i < n) (hn : n ≤ 4096) : f i = true := by
  have := allR_sound h i (Nat.zero_le _) (by norm_num; omega)
  rcases (Bool.or_eq_true ..).mp this with c | c
  · exact absurd (Nat.le_of_ble_eq_true c) (by omega)
  · exact c
/-- What is used of the tables. -/
structure Good (T : OT) : Prop where
  o : T.o = pack 4091 fun _ => 1
  y : T.y = pack 4091 fun i => 380 * i
  b : T.b < 18446744073709551616 ^ 4091
  bs : ∀ i < 4091, lane T.b i ≤ 36028797018963968
  inv : ∀ i < 4090, ∀ ρ : ℝ, 0 < ρ → 1 - ρ ^ 2 / 2 ∈ Set.Icc (pn i) (pn (i + 1)) →
    lerp (pos (pn i) (pn (i + 1)) (1 - ρ ^ 2 / 2)) ((lane T.b i : ℕ) / 2 ^ 54) ((lane T.b (i + 1) : ℕ) / 2 ^ 54) ≤ ρ⁻¹
  lp : T.vp.length = 8
  ln : T.vn.length = 8
  v : ∀ v ∈ T.vp ++ T.vn, v < 18446744073709551616 ^ 4091 ∧ ∀ i < 4091, lane v i ≤ 1073741824
  leg : ∀ l < 8, ∀ i < 4090, ∀ t ∈ Set.Icc (pn i) (pn (i + 1)),
    1 + Zonal.P l t ≤ lerp (pos (pn i) (pn (i + 1)) t) ((lane (T.vp.getD l 0) i : ℕ) / 2 ^ 28) ((lane (T.vp.getD l 0) (i + 1) : ℕ) / 2 ^ 28) ∧
    1 - Zonal.P l t ≤ lerp (pos (pn i) (pn (i + 1)) t) ((lane (T.vn.getD l 0) i : ℕ) / 2 ^ 28) ((lane (T.vn.getD l 0) (i + 1) : ℕ) / 2 ^ 28)

/-! ### Packed comparison -/
theorem leL_sound {T : OT} (G : Good T) {L c : ℕ} {f : ℕ → ℕ} (hL : L = pack 4091 f) (hf : ∀ i < 4091, f i < 9223372036854775808)
    (hc : c ≤ 4611686018427387904) (h : leL T L c = true) : ∀ i < 4091, f i ≤ lane T.b i + c := by
  have h1 : 9223372036854775808 * T.o = pack 4091 fun _ => 9223372036854775808 := by rw [G.o, pack_mul]
  have h2 : c * T.o = pack 4091 fun _ => c := by rw [G.o, pack_mul]; simp only [mul_one]
  have h := Nat.eq_of_beq_eq_true h
  change Nat.land (9223372036854775808 * T.o) ((T.b + 9223372036854775808 * T.o + c * T.o) - L) = 9223372036854775808 * T.o at h
  rw [h1, h2] at h
  have e : T.b + pack 4091 (fun _ => 9223372036854775808) + pack 4091 (fun _ => c) = L + pack 4091 fun i => lane T.b i + 9223372036854775808 + c - f i := by
    conv_lhs => rw [← pack_lane G.b, pack_add, pack_add]
    rw [hL, pack_add]
    refine pack_congr fun i hi => ?_
    have := hf i hi
    omega
  rw [e, Nat.add_sub_cancel_left] at h
  intro i hi
  have := top_sound (fun i hi => by have := G.bs i hi; omega) h i hi
  have := hf i hi
  omega

theorem dot_pack {n : ℕ} : ∀ (a V : List ℕ), (∀ v ∈ V, v < 18446744073709551616 ^ n) → dot a V = pack n fun i => dot a (V.map fun v => lane v i) := by
  have z : ∀ n, pack n (fun _ => 0) = 0 := fun n => by induction n with
    | zero => rfl
    | succ n ih => simp only [pack, ih]
  intro a
  induction a with
  | nil => intro V _; simp only [dot, z]
  | cons c a ih =>
    intro V hV
    cases V with
    | nil => simp only [dot, List.map_nil, z]
    | cons v V =>
      simp only [dot, List.map_cons, Nat.mul_eq, Nat.add_eq]
      rw [ih V fun v h => hV v (List.mem_cons_of_mem _ h), ← pack_add, ← pack_mul]
      congr 2
      exact (pack_lane (hV v List.mem_cons_self)).symm
theorem dot_le {i : ℕ} : ∀ (a V : List ℕ), (∀ v ∈ V, lane v i ≤ 1073741824) → dot a (V.map fun v => lane v i) ≤ sum a * 1073741824 := by
  intro a
  induction a with
  | nil => intro V _; simp [dot]
  | cons c a ih =>
    intro V hV
    cases V with
    | nil => simp [dot]
    | cons v V =>
      simp only [dot, sum, List.map_cons, Nat.mul_eq, Nat.add_eq]
      have h1 := ih V fun v h => hV v (List.mem_cons_of_mem _ h)
      have h2 := Nat.mul_le_mul_left c (hV v List.mem_cons_self)
      rw [Nat.add_mul]; omega

/-- `∑ a_l g l` -/
def rd : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: a, g => c * g 0 + rd a fun l => g (l + 1)
theorem rd_add (a : List ℕ) (g : ℕ → ℝ) : rd a (fun l => 1 + g l) = (K.sum a : ℕ) + rd a g := by
  induction a generalizing g with
  | nil => simp [rd, K.sum]
  | cons c a ih => simp only [rd, K.sum, Nat.add_eq]; rw [ih]; push_cast; ring
theorem rd_sub (a : List ℕ) (g : ℕ → ℝ) : rd a (fun l => 1 - g l) = (K.sum a : ℕ) - rd a g := by
  induction a generalizing g with
  | nil => simp [rd, K.sum]
  | cons c a ih => simp only [rd, K.sum, Nat.add_eq]; rw [ih]; push_cast; ring
theorem dot_real {i : ℕ} {θ : ℝ} : ∀ (a V : List ℕ) (g : ℕ → ℝ), a.length ≤ V.length →
    (∀ l < V.length, g l ≤ lerp θ ((lane (V.getD l 0) i : ℕ) / 2 ^ 28) ((lane (V.getD l 0) (i + 1) : ℕ) / 2 ^ 28)) →
    rd a g ≤ lerp θ ((dot a (V.map fun v => lane v i) : ℕ) / 2 ^ 28) ((dot a (V.map fun v => lane v (i + 1)) : ℕ) / 2 ^ 28) := by
  intro a
  induction a with
  | nil => intro V g _ _; simp [rd, dot, lerp]
  | cons c a ih =>
    intro V g hl hg
    cases V with
    | nil => simp at hl
    | cons v V =>
      have h0 := mul_le_mul_of_nonneg_left (hg 0 (by simp)) (Nat.cast_nonneg (α := ℝ) c)
      have h1 := ih V (fun l => g (l + 1)) (by simpa using hl) fun l hl => by simpa using hg (l + 1) (by simpa using hl)
      simp only [rd, dot, List.map_cons, Nat.mul_eq, Nat.add_eq, List.getD_cons_zero, lerp] at *
      push_cast
      linarith

/-! ### The series -/
theorem list8 {a : List ℕ} (h : a.length = 8) : ∃ a0 a1 a2 a3 a4 a5 a6 a7, a = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
theorem ser_hl {a b : List ℕ} (ha : a.length = 8) (hb : b.length = 8) (t : ℝ) :
    ser leg2 (hl a b) t * 2 ^ 26 = rd a (fun l => Zonal.P l t) - rd b fun l => Zonal.P l t := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list8 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hb
  simp [ser, hl, sum_range_succ, leg2, rd]
  field_simp
  ring

/-! ### One line -/
theorem cell_ex {ρ : ℝ} (h0 : con% ≤ ρ) (h1 : ρ ≤ 2) : ∃ i < 4090, 1 - ρ ^ 2 / 2 ∈ Set.Icc (pn i) (pn (i + 1)) := by
  set u := (2 - ρ ^ 2 / 2) * 2 ^ 20 / 380 with hu
  have u0 : 0 ≤ u := by have : 0 ≤ 2 - ρ ^ 2 / 2 := by nlinarith
                        positivity
  have u1 : u < 4090 := by rw [hu, div_lt_iff₀ (by norm_num)]; nlinarith
  have e : u * 380 = (2 - ρ ^ 2 / 2) * 2 ^ 20 := by rw [hu]; field_simp
  clear_value u
  have f0 := Nat.floor_le u0
  have f1 := (Nat.lt_floor_add_one u).le
  refine ⟨⌊u⌋₊, (Nat.floor_lt u0).mpr (by exact_mod_cast u1), ?_, ?_⟩
  · unfold pn; push_cast; linarith
  · unfold pn; push_cast; linarith

variable {T : OT} {a b : List ℕ}
/-- The packed series. -/
def dd (T : OT) (a b : List ℕ) : ℕ := dot a T.vp + dot b T.vn
theorem line_sound (G : Good T) (ha : a.length = 8) (hb : b.length = 8) (hs : K.sum a + K.sum b ≤ 2147483648) {u w c : ℕ}
    (hu : u ≤ 1152921504606846976) (hw : w ≤ 274877906944) (hc : c ≤ 1152921504606846976)
    (h : leL T (dd T a b + (u * T.o + w * T.y)) (268435456 * (K.sum a + K.sum b) + c) = true) {ρ : ℝ} (h0 : con% ≤ ρ) (h1 : ρ ≤ 2) :
    ser leg2 (hl a b) (1 - ρ ^ 2 / 2) * 2 ^ 54 + (u + w * (2 ^ 20 * (2 - ρ ^ 2 / 2))) ≤ ρ⁻¹ * 2 ^ 54 + c := by
  obtain ⟨i, hi, ht⟩ := cell_ex h0 h1
  have vp : ∀ v ∈ T.vp, v < 18446744073709551616 ^ 4091 ∧ ∀ i < 4091, lane v i ≤ 1073741824 := fun v h => G.v v (List.mem_append_left _ h)
  have vn : ∀ v ∈ T.vn, v < 18446744073709551616 ^ 4091 ∧ ∀ i < 4091, lane v i ≤ 1073741824 := fun v h => G.v v (List.mem_append_right _ h)
  have L : dd T a b + (u * T.o + w * T.y) = pack 4091 fun i => dot a (T.vp.map fun v => lane v i) + dot b (T.vn.map fun v => lane v i) + (u + w * (380 * i)) := by
    rw [dd, dot_pack a T.vp fun v h => (vp v h).1, dot_pack b T.vn fun v h => (vn v h).1, G.o, G.y, pack_mul, pack_mul, pack_add, pack_add, pack_add]
    simp only [mul_one]
  have D : ∀ i < 4091, dot a (T.vp.map fun v => lane v i) + dot b (T.vn.map fun v => lane v i) ≤ 2305843009213693952 := fun i hi => by
    have h1 := dot_le (i := i) a T.vp fun v h => (vp v h).2 i hi
    have h2 := dot_le (i := i) b T.vn fun v h => (vn v h).2 i hi
    omega
  have key := leL_sound G L (fun i hi => by
    have := D i hi
    have : w * (380 * i) ≤ 274877906944 * (380 * 4090) := Nat.mul_le_mul hw (by omega)
    omega) (by omega) h
  have k0 := key i (by omega)
  have k1 := key (i + 1) (by omega)
  have hp := pos_mem (pn_lt i) ht
  have r1 := dot_real a T.vp (fun l => 1 + Zonal.P l (1 - ρ ^ 2 / 2)) (by rw [ha, G.lp]) fun l hl => (G.leg l (by rwa [G.lp] at hl) i hi _ ht).1
  have r2 := dot_real b T.vn (fun l => 1 - Zonal.P l (1 - ρ ^ 2 / 2)) (by rw [hb, G.ln]) fun l hl => (G.leg l (by rwa [G.ln] at hl) i hi _ ht).2
  rw [rd_add] at r1
  rw [rd_sub] at r2
  have inv := G.inv i hi ρ (by linarith) ht
  have S := ser_hl ha hb (1 - ρ ^ 2 / 2)
  have pt := pos_point (pn_lt i) (1 - ρ ^ 2 / 2)
  generalize pos (pn i) (pn (i + 1)) (1 - ρ ^ 2 / 2) = θ at *
  have k0 := (Nat.cast_le (α := ℝ)).mpr k0
  have k1 := (Nat.cast_le (α := ℝ)).mpr k1
  have m := lerp_mono hp k0 k1
  have y : ∀ i : ℕ, ((380 * i : ℕ) : ℝ) = 2 ^ 20 * (pn i + 1) := fun i => by unfold pn; ring
  simp only [Nat.cast_add, Nat.cast_mul w, Nat.cast_mul 268435456, y] at m
  simp only [lerp] at *
  generalize ser leg2 (hl a b) (1 - ρ ^ 2 / 2) = s at *
  push_cast at m
  have e : (w : ℝ) * (2 ^ 20 * (2 - ρ ^ 2 / 2)) = w * (2 ^ 20 * (((1 - θ) * pn i + θ * pn (i + 1)) + 1)) := by rw [pt]; ring
  rw [e]
  linarith

/-! ### The two tests -/
variable {p : Pr}
/-- Pairs that are neither edges nor opposite to an edge. -/
theorem far_of (G : Good T) (ha : a.length = 8) (hb : b.length = 8) (h : farOK T a b = true) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (con% : ℝ) 2) :
    ser leg2 (hl a b) (1 - ρ ^ 2 / 2) ≤ ρ⁻¹ := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
  have := line_sound G ha hb (Nat.le_of_ble_eq_true h1) (u := 0) (w := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Nat.zero_mul, Nat.add_zero]; exact h2) hρ.1 hρ.2
  push_cast at this
  linarith
theorem opp_nat (h : oppOK T p a b = true) : (K.sum a + K.sum b ≤ 2147483648 ∧ p.k ≤ 4194304 ∧ p.a0 ≤ 8388608 ∧ p.b0 ≤ 4194304 ∧ p.a1 ≤ 8388608 ∧ p.b1 ≤ 4194304) ∧
    leL T (dd T a b) (268435456 * (K.sum a + K.sum b)) = true ∧
    leL T (dd T a b + p.k * (24738004992 * T.o + 32768 * T.y)) (268435456 * (K.sum a + K.sum b) + 68719476736 * p.k) = true ∧
    leL T (dd T a b + (17179869184 * p.a0 * T.o + p.b0 * (32768 * T.y))) (268435456 * (K.sum a + K.sum b) + 68719476736 * p.b0) = true ∧
    leL T (dd T a b + (17179869184 * p.a1 * T.o + p.b1 * (32768 * T.y))) (268435456 * (K.sum a + K.sum b) + 68719476736 * p.b1) = true := by
  simp -implicitDefEqProofs only [oppOK, smallP, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] at h
  exact h
/-- Pairs opposite to an edge. -/
theorem opp_of (G : Good T) (ha : a.length = 8) (hb : b.length = 8) (h : oppOK T p a b = true) : Outer leg2 p (hl a b) := by
  obtain ⟨⟨hs, h1, h2, h3, h4, h5⟩, t0, t1, t2, t3⟩ := opp_nat h
  intro ρ hρ
  have r0 := line_sound G ha hb hs (u := 0) (w := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Nat.zero_mul, Nat.add_zero]; exact t0) hρ.1 hρ.2
  have r1 := line_sound G ha hb hs (u := p.k * 24738004992) (w := p.k * 32768) (c := 68719476736 * p.k) (by omega) (by omega) (by omega)
    (by rw [← t1]; congr 2; ring) hρ.1 hρ.2
  have r2 := line_sound G ha hb hs (u := 17179869184 * p.a0) (w := p.b0 * 32768) (c := 68719476736 * p.b0) (by omega) (by omega) (by omega)
    (by rw [← t2]; congr 2; ring) hρ.1 hρ.2
  have r3 := line_sound G ha hb hs (u := 17179869184 * p.a1) (w := p.b1 * 32768) (c := 68719476736 * p.b1) (by omega) (by omega) (by omega)
    (by rw [← t3]; congr 2; ring) hρ.1 hρ.2
  push_cast at r0 r1 r2 r3
  generalize ser leg2 (hl a b) (1 - ρ ^ 2 / 2) = s at *
  rw [← le_sub_iff_add_le']
  refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))

/-! ### The tables -/
theorem lt_B {x n m : ℕ} (hm : m = 64 * n) (h : Nat.blt x (Nat.pow 2 m) = true) : x < 18446744073709551616 ^ n := by
  subst hm
  rw [show 18446744073709551616 = 2 ^ 64 by norm_num, ← pow_mul]
  exact Nat.le_of_ble_eq_true h
theorem ones_B {x n m : ℕ} (hm : m = 64 * n) (h : Nat.beq (Nat.mul 18446744073709551615 x + 1) (Nat.pow 2 m) = true) : x = pack n fun _ => 1 := by
  subst hm
  refine ones_of ?_
  rw [show 18446744073709551616 = 2 ^ 64 by norm_num, ← pow_mul]
  exact Nat.eq_of_beq_eq_true h
theorem lin_B {x n : ℕ} (hx : x < 18446744073709551616 ^ n) (h : ∀ i < n, lane x i = 380 * i) : x = pack n fun i => 380 * i := by
  conv_lhs => rw [← pack_lane hx]
  exact pack_congr h
theorem col_all {l : ℕ} (hl : l < 8) : colOK (ot.vp.getD l 0) (ot.vn.getD l 0) l = true := by
  interval_cases l
  exacts [col0, col1, col2, col3, col4, col5, col6, col7]
theorem sz {x : ℕ} (h : x ∈ oy :: ob :: (ot.vp ++ ot.vn)) : x < 18446744073709551616 ^ 4091 := by
  have s := List.all_eq_true.mp sz_ok x h
  generalize hm : 261824 = m at s
  exact lt_B (by omega) s
theorem oo_eq : oo = pack 4091 fun _ => 1 := by
  have s := oo_ok
  generalize hm : 261824 = m at s
  exact ones_B (by omega) s
theorem oy_lane {i : ℕ} (hi : i < 4091) : lane oy i = 380 * i := Nat.eq_of_beq_eq_true (all12 oy_ok hi (by norm_num))
theorem ob_lane {i : ℕ} (hi : i < 4091) : lane ob i ≤ 36028797018963968 := by
  have := allR_sound ob_small i (Nat.zero_le _) (by norm_num; omega)
  exact Nat.le_of_ble_eq_true this
theorem ov_lane {v : ℕ} (h : v ∈ ot.vp ++ ot.vn) {i : ℕ} (hi : i < 4091) : lane v i ≤ 1073741824 := by
  have := allR_sound (List.all_eq_true.mp ov_small v h) i (Nat.zero_le _) (by norm_num; omega)
  exact Nat.le_of_ble_eq_true this
theorem good : Good ot where
  o := oo_eq
  y := lin_B (sz List.mem_cons_self) fun i hi => oy_lane hi
  b := sz (List.mem_cons_of_mem _ List.mem_cons_self)
  bs := fun i hi => ob_lane hi
  inv := fun i hi ρ hρ ht => cellB_sound hi (all12 ob_ok hi (by norm_num)) hρ ht
  lp := rfl
  ln := rfl
  v := fun v h => ⟨sz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), fun i hi => ov_lane h hi⟩
  leg := fun l hl i hi t ht => cellV_sound hl hi (all12 (col_all hl) hi (by norm_num)) ht

theorem far_sound (ha : a.length = 8) (hb : b.length = 8) (h : farOK ot a b = true) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (con% : ℝ) 2) :
    ser leg2 (hl a b) (1 - ρ ^ 2 / 2) ≤ ρ⁻¹ := far_of good ha hb h hρ
theorem opp_sound (ha : a.length = 8) (hb : b.length = 8) (h : oppOK ot p a b = true) : Outer leg2 p (hl a b) := opp_of good ha hb h
end T21.One
#print axioms T21.One.far_sound
#print axioms T21.One.opp_sound
