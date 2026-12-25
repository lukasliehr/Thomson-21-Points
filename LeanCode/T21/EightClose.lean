import T21.EightMain
import T21.GenClose

/-! # Every hull degree is at most 7, from the kernel facts of one certificate -/
noncomputable section
namespace T21.C8
open Finset T21.Hull27 T21.Cls CaseGeometry
open scoped Classical

/-- the largest numbers of the letters: no restriction -/
def Kh (h : ℕ) : ℕ := h * 16843009

/-- The kernel facts about the stars. `a8`, `P8`, `k8`: label, potential and value of a corner for degree 8, `a9`, `P9`, `k9` for all
larger degrees; `C.g h` is the gain of a vertex of degree `h`, linear with slope `s` from degree 9 on. -/
structure StarsOK (C : CD) (a8 a9 P8 k8 P9 k9 s : ℕ) : Prop where
  words : ∀ h, 4 ≤ h → h ≤ 7 → words (leaf C.D (C.Lb h) (C.B h) 0 0 h) (Kh h) h 0 0 0 = true
  labs : ∀ h, 4 ≤ h → h ≤ 7 → labs C.D.d C.m C.z (C.g h) (C.B h) C.Q [0, 1, 2, 3] (h - 4) 256 = true
  pot8 : pot C.D.M C.D.A P8 k8 a8 256 = true
  pot9 : pot C.D.M C.D.A P9 k9 a9 256 = true
  q8 : ∀ o < 4, 3 + 4 * o + 16 * a8 ∈ C.Q
  q9 : ∀ o < 4, 3 + 4 * o + 16 * a9 ∈ C.Q
  v8 : 2 * (C.m + wt C.D.d (16 * a8)) * 3141593 + (8 * C.z + C.g 8) * 1000000 ≤ 8 * k8 * 1000000
  v9 : 2 * (C.m + wt C.D.d (16 * a9)) * 3141593 + (9 * C.z + C.g 9) * 1000000 ≤ 9 * k9 * 1000000
  k9 : C.z + s ≤ k9
  big : ∀ h, 9 ≤ h → C.g h = C.g 9 + s * (h - 9)


/-- the word check, one fact for each first letter -/
theorem words_split {f : ℕ → ℕ → Bool} {K n : ℕ} (h0 : words f K n 0 2 1 = true) (h1 : words f K n 1 2 256 = true)
    (h2 : words f K n 2 2 65536 = true) (h3 : words f K n 3 2 16777216 = true) : words f K (n + 1) 0 0 0 = true := by
  have q (d : ℕ) (P C : ℕ) (e : 0 + d <<< 0 = P) (e2 : 0 + 1 <<< (8 * d) = C) (h : words f K n P 2 C = true) : letter (words f K n) K 0 0 0 d = true := by
    rw [letter_eq, e, e2]
    cases Nat.blt (byt 0 d) (byt K d)
    · rfl
    · exact h
  rw [words_succ, q 0 0 1 rfl rfl h0, q 1 1 256 rfl rfl h1, q 2 2 65536 rfl rfl h2, q 3 3 16777216 rfl rfl h3]

variable {T : Atlas} {C : CD} {a8 a9 P8 k8 P9 k9 s : ℕ}

theorem byt_Kh : ∀ h, 4 ≤ h → h ≤ 7 → ∀ d < 4, byt (Kh h) d = h := by
  intro h h4 h7 d hd
  interval_cases h <;> interval_cases d <;> decide

theorem StarsOK.stars (W : StarsOK C a8 a9 P8 k8 P9 k9 s) (r : T.Regular) : Stars T C.D C.Lb C.B := by
  intro v u e h7
  have h4 := nbr_pos r v
  have ok := W.words _ h4 h7
  have z : pack (fun _ => 0) = 0 := rfl
  rw [← z] at ok
  have s := words_sound (T.nbr v).card 0 0 (fun _ => 0) ok (wd T v u) (fun i _ => dc_lt T _) (fun d hd => by
    rw [zero_add, byt_Kh _ h4 h7 d hd]
    exact (card_filter_le _ _).trans_eq (card_range _))
  rw [zero_add, pow_zero, one_mul] at s
  exact leaf_sound (by omega) (fun i _ => dc_lt T _) s

theorem StarsOK.loc (W : StarsOK C a8 a9 P8 k8 P9 k9 s) (r : T.Regular) (pure : T.Pure) : Loc C T (lb T C.Lb a8 a9) := by
  have S := W.stars r
  have h4 v := nbr_pos r v
  have p8 : Pot C.D P8 k8 a8 := pot_sound W.pot8
  have p9 : Pot C.D P9 k9 a9 := pot_sound W.pot9
  have la8 v (h : (T.nbr v).card = 8) : lb T C.Lb a8 a9 v = a8 := by rw [lb, if_neg (by omega), if_pos h]
  have la9 v (h : 9 ≤ (T.nbr v).card) : lb T C.Lb a8 a9 v = a9 := by rw [lb, if_neg (by omega), if_neg (by omega)]
  have d3 v (h : 8 ≤ (T.nbr v).card) : dc T v = 3 := by unfold dc; omega
  have ds v (h : (T.nbr v).card ≤ 7) : dc T v = (T.nbr v).card - 4 := by unfold dc; omega
  have low v (h : (T.nbr v).card ≤ 7) : (∀ o ∈ [0, 1, 2, 3], (T.nbr v).card - 4 + 4 * o + 16 * lb T C.Lb a8 a9 v ∈ C.Q) ∧
      2 * (C.m + wt C.D.d (16 * lb T C.Lb a8 a9 v)) * 3141593 + (((T.nbr v).card - 4 + 4) * C.z + C.g (T.nbr v).card) * 1000000 ≤
        tb (C.B (T.nbr v).card) 32 4294967295 (lb T C.Lb a8 a9 v) * 1000000 := by
    obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := h4 v; omega)
    have e := Atlas.mem_nbr.mp hu
    have a := star_le (a8 := a8) (a9 := a9) r pure S (fun _ _ => false) e h
    have b : ∑ x ∈ T.nbr v, cval T C.D (lb T C.Lb a8 a9) (fun _ _ => false) v x ≤ ∑ _x ∈ T.nbr v, (2 ^ 24 - 1) :=
      sum_le_sum fun x _ => Nat.le_sub_one_of_lt (ent_lt _ _)
    rw [sum_const, smul_eq_mul] at b
    have c : tb (C.B (T.nbr v).card) 32 4294967295 (lb T C.Lb a8 a9 v) < 7 * 2 ^ 24 := by
      have : (T.nbr v).card * (2 ^ 24 - 1) ≤ 7 * (2 ^ 24 - 1) := Nat.mul_le_mul_right _ h
      omega
    refine labs_sound (W.labs _ (h4 v) h) _ ?_ c
    rw [lb, if_pos h]
    split_ifs
    · show _ &&& 255 < _; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
    · norm_num
  refine ⟨fun v o ho => ?_, fun v x e => ?_, fun y v => ?_⟩
  · rcases le_or_gt (T.nbr v).card 7 with h | h
    · rw [ds v h]; exact (low v h).1 o (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · rw [d3 v h]
      rcases Nat.eq_or_lt_of_le h with h | h
      · rw [la8 v h.symm]; exact W.q8 o ho
      · rw [la9 v h]; exact W.q9 o ho
  · rcases le_or_gt (T.nbr v).card 7 with h | h
    · exact win_used r pure S e h
    · rcases Nat.eq_or_lt_of_le h with h | h
      · rw [la8 v h.symm]; exact (p8 _ (win_lt T v x)).1
      · rw [la9 v h]; exact (p9 _ (win_lt T v x)).1
  · rcases le_or_gt (T.nbr v).card 7 with h | h
    · obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := h4 v; omega)
      have a := star_le (a8 := a8) (a9 := a9) r pure S y (Atlas.mem_nbr.mp hu) h
      have b := (low v h).2
      rw [Nat.sub_add_cancel (h4 v)] at b
      exact b.trans (Nat.mul_le_mul_right _ a)
    · rcases Nat.eq_or_lt_of_le h with h | h
      · have a := star_pot r pure p8 (la8 v h.symm) y
        rw [la8 v h.symm, ← h] at *
        exact W.v8.trans (Nat.mul_le_mul_right _ a)
      · have a := star_pot r pure p9 (la9 v h) y
        have b := W.v9
        rw [la9 v h, W.big _ h]
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 9 ≤ (T.nbr v).card from h)
        rw [hj] at a ⊢
        rw [Nat.add_sub_cancel_left]
        have c : j * (C.z + s) ≤ j * k9 := Nat.mul_le_mul_left _ W.k9
        refine le_trans ?_ (Nat.mul_le_mul_right _ a)
        nlinarith

/-- **The sum of the gains of a minimizer is below the bound of the certificate**, for any labels `la`. -/
theorem total_loc {la : Label → ℕ} (h07 : Known) (ok : OK C) {Y : Config} {A : Faceted Y} (L : Loc C A.atlas la) (hY : minimizes Y) (_ : Faceted Y) :
    ((∑ x, C.g (A.atlas.nbr x).card : ℕ) : ℤ) * (2 ^ 30 * 1000000) < C.R := by
  have b := class_bound h07.s07 h07.s11 h07.s15 h07.s16 h07.s19 h07.s23 h07.s24a h07.s24c hY A ok L
  have e := C.R_ge
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  have k := mul_lt_mul_of_pos_left b (show (0 : ℝ) < 2 ^ 30 * 1000000 by norm_num)
  linarith

theorem total (h07 : Known) (ok : OK C) (W : StarsOK C a8 a9 P8 k8 P9 k9 s) {Y : Config} (hY : minimizes Y) (A : Faceted Y) :
    ((∑ x, C.g (A.atlas.nbr x).card : ℕ) : ℤ) * (2 ^ 30 * 1000000) < C.R := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  exact total_loc h07 ok (W.loc (A.regular hY.1 hh cap fac deg) (A.pure_atlas hY.1 hh cap fac)) hY A

/-- the degrees of a minimizer: at least 4, sum 114 -/
theorem degrees (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) :
    (∀ v, 4 ≤ (A.atlas.nbr v).card) ∧ ∑ v, (A.atlas.nbr v).card = 114 := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  exact ⟨deg, (A.sphere_counts hY.1 hh cap fac deg).2⟩

/-- linear lower bound of the gains, with an additional gain `δ` from degree `m` on -/
theorem gain_le {N : Label → ℕ} {g : ℕ → ℕ} {α t δ m : ℕ} (deg : ∀ x, 4 ≤ N x) (cnt : ∑ x, N x = 114)
    (low : ∀ h, 4 ≤ h → α + t * h ≤ g h + 4 * t) (top : ∀ h, 4 ≤ h → m ≤ h → α + t * h + δ ≤ g h + 4 * t) {v : Label} (no : m ≤ N v) :
    21 * α + 30 * t + δ ≤ ∑ x, g (N x) := by
  have s : ∑ x, (α + t * N x) + δ ≤ ∑ x, (g (N x) + 4 * t) := by
    rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ (fun x => g (N x) + 4 * t) (mem_univ v)]
    exact (add_right_comm _ _ _).trans_le (add_le_add (top _ (deg v) no) (sum_le_sum fun x _ => low _ (deg x)))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, cnt, sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at s
  omega

/-- **A certificate for "some degree is at least `m`".** -/
theorem card_lt {α t δ m : ℕ} (ok : OK C) (W : StarsOK C a8 a9 P8 k8 P9 k9 s)
    (low : ∀ h, 4 ≤ h → α + t * h ≤ C.g h + 4 * t) (top : ∀ h, 4 ≤ h → m ≤ h → α + t * h + δ ≤ C.g h + 4 * t)
    (neg : C.R ≤ (21 * α + 30 * t + δ : ℕ) * (2 ^ 30 * 1000000)) (h07 : Known) :
    ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Label), (A.atlas.nbr v).card < m := by
  refine fun Y hY A v => not_le.mp fun no => ?_
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have a := total h07 ok W hY A
  have b : ((21 * α + 30 * t + δ : ℕ) : ℤ) ≤ (∑ x, C.g (A.atlas.nbr x).card : ℕ) := Int.ofNat_le.mpr (gain_le deg cnt low top no)
  exact absurd (neg.trans (mul_le_mul_of_nonneg_right b (by norm_num))) (not_le.mpr a)

/-- the number of vertices of degree `h` -/
def nd {Y : Config} (A : Faceted Y) (h : ℕ) : ℕ := (univ.filter fun v => (A.atlas.nbr v).card = h).card

theorem nd_pos {Y : Config} (A : Faceted Y) {h : ℕ} {v : Label} (e : (A.atlas.nbr v).card = h) : 1 ≤ nd A h :=
  card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, e⟩⟩

theorem sum_num {N : Label → ℕ} (lo : ∀ v, 4 ≤ N v) (hi : ∀ v, N v ≤ 8) (g : ℕ → ℕ) :
    ∑ v, g (N v) = ∑ h ∈ Icc 4 8, (univ.filter fun v => N v = h).card * g h := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 4 8) (g := N) (fun v _ => mem_Icc.mpr ⟨lo v, hi v⟩)]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]

theorem sum_deg {Y : Config} (A : Faceted Y) (lo : ∀ v, 4 ≤ (A.atlas.nbr v).card) (hi : ∀ v, (A.atlas.nbr v).card ≤ 8) (g : ℕ → ℕ) :
    ∑ v, g (A.atlas.nbr v).card = ∑ h ∈ Icc 4 8, nd A h * g h := sum_num (N := fun v => (A.atlas.nbr v).card) lo hi g

theorem Icc48 (f : ℕ → ℕ) : ∑ h ∈ Icc 4 8, f h = f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [show Icc 4 8 = {4, 5, 6, 7, 8} from by decide]
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  ring

/-- no minimizer with largest degree at most 8 has the numbers `Q n4 n7 n8` of vertices of degree 4, 7, 8 -/
def Shut8 (Q : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 8) → ¬ Q (nd A 4) (nd A 7) (nd A 8)

/-- **A certificate for a set of numbers of degrees.** -/
theorem shut {G : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (ok : OK C) (W : StarsOK C a8 a9 P8 k8 P9 k9 s) (neg : C.R ≤ (G : ℤ) * (2 ^ 30 * 1000000))
    (ar : ∀ a b c d e : ℕ, a + b + c + d + e = 21 → a * 4 + b * 5 + c * 6 + d * 7 + e * 8 = 114 → Q a d e →
      G ≤ a * C.g 4 + b * C.g 5 + c * C.g 6 + d * C.g 7 + e * C.g 8) (h07 : Known) : Shut8 Q := by
  intro Y hY A le q
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have a := total h07 ok W hY A
  have e1 := sum_deg A deg le (fun _ => 1)
  have e2 := sum_deg A deg le (fun h => h)
  have e3 := sum_deg A deg le C.g
  rw [Icc48] at e1 e2 e3
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  beta_reduce at e1 e2
  have b := ar (nd A 4) (nd A 5) (nd A 6) (nd A 7) (nd A 8) (by omega) (by omega) q
  have c : G ≤ ∑ x, C.g (A.atlas.nbr x).card := by rw [e3]; exact b
  exact absurd (neg.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr c) (by norm_num))) (not_le.mpr a)
end T21.C8
#print axioms T21.C8.card_lt
#print axioms T21.C8.shut
