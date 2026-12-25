import T21.EightClose

/-! # Certificates for hulls with largest degree 8 and restricted numbers of the letters

All stars, also those of degree 8, are checked word by word; the letters are 0, 1, 2 for the degrees 4, 5, 6 and 3 for 7 and 8. -/
noncomputable section
namespace T21.C8
open Finset T21.Hull27 T21.Cls CaseGeometry
open scoped Classical

/-- the word check, one fact for each first letter, if the letter 3 is not allowed -/
theorem words_split3 {f : ℕ → ℕ → Bool} {K n : ℕ} (h3 : byt K 3 = 0) (h0 : words f K n 0 2 1 = true) (h1 : words f K n 1 2 256 = true)
    (h2 : words f K n 2 2 65536 = true) : words f K (n + 1) 0 0 0 = true := by
  have q (d : ℕ) (P C : ℕ) (e : 0 + d <<< 0 = P) (e2 : 0 + 1 <<< (8 * d) = C) (h : words f K n P 2 C = true) : letter (words f K n) K 0 0 0 d = true := by
    rw [letter_eq, e, e2]
    cases Nat.blt (byt 0 d) (byt K d)
    · rfl
    · exact h
  have q3 : letter (words f K n) K 0 0 0 3 = true := by
    rw [letter_eq, h3]; rfl
  rw [words_succ, q 0 0 1 rfl rfl h0, q 1 1 256 rfl rfl h1, q 2 2 65536 rfl rfl h2, q3]

/-- the same with any set of allowed letters -/
theorem words_splitK {f : ℕ → ℕ → Bool} {K n : ℕ} (h0 : byt K 0 = 0 ∨ words f K n 0 2 1 = true) (h1 : byt K 1 = 0 ∨ words f K n 1 2 256 = true)
    (h2 : byt K 2 = 0 ∨ words f K n 2 2 65536 = true) (h3 : byt K 3 = 0 ∨ words f K n 3 2 16777216 = true) : words f K (n + 1) 0 0 0 = true := by
  have q (d : ℕ) (P C : ℕ) (e : 0 + d <<< 0 = P) (e2 : 0 + 1 <<< (8 * d) = C) (h : byt K d = 0 ∨ words f K n P 2 C = true) : letter (words f K n) K 0 0 0 d = true := by
    rw [letter_eq, e, e2]
    rcases h with h | h
    · rw [h]; rfl
    · cases Nat.blt (byt 0 d) (byt K d)
      · rfl
      · exact h
  rw [words_succ, q 0 0 1 rfl rfl h0, q 1 1 256 rfl rfl h1, q 2 2 65536 rfl rfl h2, q 3 3 16777216 rfl rfl h3]

/-- label of a vertex, from the table of its degree -/
def lc (T : Atlas) (Lb : ℕ → ℕ) (v : Label) : ℕ :=
  if h : ∃ u, T.edge v u then tb (Lb (T.nbr v).card) 8 255 (num (wd T v h.choose) (T.nbr v).card) else 0

def StarsC (T : Atlas) (D : CT) (Lb B : ℕ → ℕ) : Prop :=
  ∀ v u, T.edge v u → Leaf D (Lb (T.nbr v).card) (B (T.nbr v).card) 0 0 (T.nbr v).card (wd T v u)

variable {T : Atlas} {v u : Label} {D : CT} {Lb B : ℕ → ℕ}

theorem lc_lt (v : Label) : lc T Lb v < 256 := by
  unfold lc; split_ifs
  · show _ &&& 255 < _; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
  · norm_num

theorem lc_eq (r : T.Regular) (S : StarsC T D Lb B) (e : T.edge v u) :
    lc T Lb v = tb (Lb (T.nbr v).card) 8 255 (num (wd T v u) (T.nbr v).card) := by
  have ex : ∃ u, T.edge v u := ⟨u, e⟩
  have h4 := nbr_pos r v
  have step (x : Label) (ex : T.edge v x) (i : ℕ) : tb (Lb (T.nbr v).card) 8 255 (num (wd T v (T.ringAt v x i)) (T.nbr v).card) =
      tb (Lb (T.nbr v).card) 8 255 (num (wd T v x) (T.nbr v).card) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ei := Atlas.ringAt_edge r ex i
      have q := (S v _ ei).rot
      rw [rot_num (c := wd T v (T.ringAt v x i)) (by omega) (fun _ _ => dc_lt T _) (congrArg (dc T) (by simpa using Atlas.ringAt_add_card r ei 0))] at q
      rw [← ih, q]
      congr 2; funext j
      show dc T (T.ringAt v (T.ringAt v x (i + 1)) j) = dc T (T.ringAt v (T.ringAt v x i) (j + 1))
      rw [Atlas.ringAt_succ]; rfl
  rw [lc, dif_pos ex]
  obtain ⟨i, hi⟩ := Atlas.ringAt_all r ex.choose_spec e
  rw [← step _ ex.choose_spec i, hi]

theorem starc_le (r : T.Regular) (pure : T.Pure) (S : StarsC T D Lb B) (y : Label → Label → Bool) (e : T.edge v u) :
    tb (B (T.nbr v).card) 32 4294967295 (lc T Lb v) ≤ ∑ x ∈ T.nbr v, cval T D (lc T Lb) y v x := by
  have h := (S v u e).sum (fun i => y v (T.ringAt v u i)) (congrArg (y v) (by simpa using Atlas.ringAt_add_card r e 0))
  rw [← lc_eq r S e, zero_mul, add_zero] at h
  refine h.trans_eq ?_
  rw [sum_ring_nat r e]
  exact sum_congr rfl fun i _ => by rw [win_ring r pure e, cval, Atlas.ringAt_succ]

theorem winc_used (r : T.Regular) (pure : T.Pure) (S : StarsC T D Lb B) {x : Label} (e : T.edge v x) :
    bit D.A (win T v x + 256 * lc T Lb v) = true := by
  have h := (S v x e).bit 0 (by have := nbr_pos r v; omega)
  rwa [← lc_eq r S e, win_ring r pure e] at h

/-- letters of a word: at most as many as vertices with this letter besides the centre -/
theorem cnt_le (r : T.Regular) (e : T.edge v u) (d : ℕ) :
    cnt (wd T v u) (T.nbr v).card d + (if dc T v = d then 1 else 0) ≤ (univ.filter fun x => dc T x = d).card := by
  have a : cnt (wd T v u) (T.nbr v).card d = ((T.nbr v).filter fun x => dc T x = d).card := by
    have im : ((T.nbr v).filter fun x => dc T x = d) = ((range (T.nbr v).card).filter fun i => dc T (T.ringAt v u i) = d).image (T.ringAt v u) := by
      conv_lhs => rw [← Atlas.ringAt_image r e]
      rw [filter_image]
    rw [im, card_image_of_injOn]
    · rfl
    · exact (Atlas.ringAt_injOn r e).mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1)
  rw [a]
  have no : v ∉ T.nbr v := fun h => r.ne (Atlas.mem_nbr.mp h) rfl
  split_ifs with h
  · rw [← card_insert_of_notMem (a := v) (s := (T.nbr v).filter fun x => dc T x = d) (by simp [no])]
    refine card_le_card fun x hx => ?_
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, h⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · rw [add_zero]; exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

/-- The kernel facts about the stars. `O`: the degrees that occur, `n`: largest numbers of vertices with the letters 0, 1, 2, 3,
`K h`: the letters that are allowed in the words of the degree `h`. -/
structure CapOK (C : CD) (O : List ℕ) (n K : ℕ → ℕ) : Prop where
  z : C.z = 0
  small : ∀ h ∈ O, 4 ≤ h ∧ h ≤ 8
  room : ∀ h ∈ O, ∀ e < 4, n e ≤ byt (K h) e + (if min (h - 4) 3 = e then 1 else 0) ∨ h ≤ byt (K h) e
  words : ∀ h ∈ O, words (leaf C.D (C.Lb h) (C.B h) 0 0 h) (K h) h 0 0 0 = true
  labs : ∀ h ∈ O, labs C.D.d C.m 0 (C.g h) (C.B h) C.Q [0, 1, 2, 3] (min (h - 4) 3) 256 = true
  big : ∀ h ∈ O, ∀ a < 256, tb (C.B h) 32 4294967295 a < 7 * 2 ^ 24 ∨ 8 * 2 ^ 24 ≤ tb (C.B h) 32 4294967295 a

variable {C : CD} {O : List ℕ} {n K : ℕ → ℕ}

theorem CapOK.stars (W : CapOK C O n K) (r : T.Regular) (mem : ∀ v, (T.nbr v).card ∈ O)
    (cap : ∀ e < 4, (univ.filter fun x => dc T x = e).card ≤ n e) : StarsC T C.D C.Lb C.B := by
  intro v u e
  have h4 := nbr_pos r v
  have ok := W.words _ (mem v)
  have z : pack (fun _ => 0) = 0 := rfl
  rw [← z] at ok
  have s := words_sound (T.nbr v).card 0 0 (fun _ => 0) ok (wd T v u) (fun i _ => dc_lt T _) (fun d hd => by
    rw [zero_add]
    have l : cnt (wd T v u) (T.nbr v).card d ≤ (T.nbr v).card := (card_filter_le _ _).trans_eq (card_range _)
    rcases W.room _ (mem v) d hd with b | b
    · have a := cnt_le r e d
      have c := cap d hd
      rw [dc] at a; omega
    · omega)
  rw [zero_add, pow_zero, one_mul] at s
  exact leaf_sound (by omega) (fun i _ => dc_lt T _) s

theorem CapOK.loc (W : CapOK C O n K) (r : T.Regular) (pure : T.Pure) (mem : ∀ v, (T.nbr v).card ∈ O)
    (cap : ∀ e < 4, (univ.filter fun x => dc T x = e).card ≤ n e) : Loc C T (lc T C.Lb) := by
  have S := W.stars r mem cap
  have h4 v := nbr_pos r v
  have low v : (∀ o ∈ [0, 1, 2, 3], dc T v + 4 * o + 16 * lc T C.Lb v ∈ C.Q) ∧
      2 * (C.m + wt C.D.d (16 * lc T C.Lb v)) * 3141593 + ((dc T v + 4) * 0 + C.g (T.nbr v).card) * 1000000 ≤
        tb (C.B (T.nbr v).card) 32 4294967295 (lc T C.Lb v) * 1000000 := by
    obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := h4 v; omega)
    have a := starc_le r pure S (fun _ _ => false) (Atlas.mem_nbr.mp hu)
    have b : ∑ x ∈ T.nbr v, cval T C.D (lc T C.Lb) (fun _ _ => false) v x ≤ ∑ _x ∈ T.nbr v, (2 ^ 24 - 1) :=
      sum_le_sum fun x _ => Nat.le_sub_one_of_lt (ent_lt _ _)
    rw [sum_const, smul_eq_mul] at b
    have c : (T.nbr v).card * (2 ^ 24 - 1) ≤ 8 * (2 ^ 24 - 1) := Nat.mul_le_mul_right _ (W.small _ (mem v)).2
    exact labs_sound (W.labs _ (mem v)) _ (lc_lt v) ((W.big _ (mem v) _ (lc_lt v)).resolve_right (by omega))
  refine ⟨fun v o ho => (low v).1 o (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), fun v x e => winc_used r pure S e, fun y v => ?_⟩
  obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := h4 v; omega)
  have a := starc_le r pure S y (Atlas.mem_nbr.mp hu)
  have b := (low v).2
  rw [W.z]
  rw [mul_zero] at b ⊢
  exact b.trans (Nat.mul_le_mul_right _ a)

/-- numbers of the letters, if no degree is larger than 8 -/
theorem letters {Y : Config} (A : Faceted Y) (lo : ∀ v, 4 ≤ (A.atlas.nbr v).card) (hi : ∀ v, (A.atlas.nbr v).card ≤ 8) :
    (univ.filter fun x => dc A.atlas x = 0).card ≤ nd A 4 ∧ (univ.filter fun x => dc A.atlas x = 1).card ≤ nd A 5 ∧
    (univ.filter fun x => dc A.atlas x = 2).card ≤ nd A 6 ∧ (univ.filter fun x => dc A.atlas x = 3).card ≤ nd A 7 + nd A 8 := by
  refine ⟨card_le_card fun x hx => ?_, card_le_card fun x hx => ?_, card_le_card fun x hx => ?_, (card_le_card fun x hx => ?_).trans (card_union_le _ _)⟩ <;>
  · have a := (mem_filter.mp hx).2
    have b := lo x; have c := hi x
    unfold dc at a
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega

/-- **A certificate for a set of numbers of degrees with restricted letters.** -/
theorem shut_cap {G : ℕ} {Q : ℕ → ℕ → ℕ → Prop} (ok : OK C) (W : CapOK C O n K) (neg : C.R ≤ (G : ℤ) * (2 ^ 30 * 1000000))
    (ar : ∀ a b c d e : ℕ, a + b + c + d + e = 21 → a * 4 + b * 5 + c * 6 + d * 7 + e * 8 = 114 → Q a d e →
      ((4 ∈ O ∨ a = 0) ∧ (5 ∈ O ∨ b = 0) ∧ (6 ∈ O ∨ c = 0) ∧ (7 ∈ O ∨ d = 0) ∧ (8 ∈ O ∨ e = 0)) ∧ (a ≤ n 0 ∧ b ≤ n 1 ∧ c ≤ n 2 ∧ d + e ≤ n 3) ∧
      G ≤ a * C.g 4 + b * C.g 5 + c * C.g 6 + d * C.g 7 + e * C.g 8) (h07 : Known) : Shut8 Q := by
  intro Y hY A le q
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have e1 := sum_deg A deg le (fun _ => 1)
  have e2 := sum_deg A deg le (fun h => h)
  have e3 := sum_deg A deg le C.g
  rw [Icc48] at e1 e2 e3
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  beta_reduce at e1 e2
  obtain ⟨⟨o4, o5, o6, o7, o8⟩, ⟨n0, n1, n2, n3⟩, b⟩ := ar (nd A 4) (nd A 5) (nd A 6) (nd A 7) (nd A 8) (by omega) (by omega) q
  obtain ⟨l0, l1, l2, l3⟩ := letters A deg le
  have mem v : (A.atlas.nbr v).card ∈ O := by
    have a := deg v; have c := le v
    have k h (e : (A.atlas.nbr v).card = h) := nd_pos A e
    obtain h | h | h | h | h : (A.atlas.nbr v).card = 4 ∨ (A.atlas.nbr v).card = 5 ∨ (A.atlas.nbr v).card = 6 ∨ (A.atlas.nbr v).card = 7 ∨
      (A.atlas.nbr v).card = 8 := by omega
    all_goals have p := k _ h; rw [h]
    · exact o4.resolve_right (by omega)
    · exact o5.resolve_right (by omega)
    · exact o6.resolve_right (by omega)
    · exact o7.resolve_right (by omega)
    · exact o8.resolve_right (by omega)
  have caps : ∀ e < 4, (univ.filter fun x => dc A.atlas x = e).card ≤ n e := fun e he => by
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact l0.trans n0
    · exact l1.trans n1
    · exact l2.trans n2
    · exact l3.trans n3
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have t := total_loc h07 ok (W.loc r pure mem caps) hY A
  have c : G ≤ ∑ x, C.g (A.atlas.nbr x).card := by rw [e3]; exact b
  exact absurd (neg.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr c) (by norm_num))) (not_le.mpr t)
end T21.C8
#print axioms T21.C8.shut_cap
