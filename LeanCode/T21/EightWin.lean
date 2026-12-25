import T21.EightCap

/-! # Exactly one vertex of degree 8, no vertex of degree 7, with a condition on the neighbours of the vertex of degree 8

The condition `Win = (l, u, L, U, t, v)`: the vertex of degree 8 has between `l` and `u` neighbours of degree 4, the sum of the letters of its neighbours is between
`L` and `U`, and for every vertex of degree 4 the sum of the letters of its neighbours is between `t` and `v`. Words that contradict the condition are left out of the word check (`exW`). -/
noncomputable section
namespace T21.C8
open Finset T21.Hull27 T21.Cls CaseGeometry
open scoped Classical

structure Win where
  l : ℕ
  u : ℕ
  L : ℕ
  U : ℕ
  t : ℕ
  v : ℕ

/-! ### The words that are left out -/
def dg (P i : ℕ) : ℕ := Nat.land (Nat.shiftRight P (Nat.mul 2 i)) 3
/-- the letter `i` is 0 and one of its two neighbours in the cyclic word is 3 -/
def nr1 (h P i : ℕ) : Bool := and (Nat.beq (dg P i) 0) (or (Nat.beq (dg P (Nat.mod (Nat.add i 1) h)) 3) (Nat.beq (dg P (Nat.mod (Nat.add i (Nat.sub h 1)) h)) 3))
def near (h P n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.add ih (Bool.rec (motive := fun _ => ℕ) 0 1 (nr1 h P i))) n
def lsum (C : ℕ) : ℕ := Nat.add (byt C 1) (Nat.add (Nat.mul 2 (byt C 2)) (Nat.mul 3 (byt C 3)))
def ex8 (W : Win) (C : ℕ) : Bool := or (Nat.blt (byt C 0) W.l) (or (Nat.blt W.u (byt C 0)) (or (Nat.blt (lsum C) W.L) (Nat.blt W.U (lsum C))))
def ex4 (b : ℕ) (W : Win) (C : ℕ) : Bool :=
  or (and (Nat.beq W.u 0) (Nat.blt 0 (byt C 3))) (or (and (Nat.ble b W.l) (Nat.beq (byt C 3) 0)) (or (Nat.blt (lsum C) W.t) (Nat.blt W.v (lsum C))))
/-- the word `P` with the numbers of letters `C` cannot be the star of a vertex of degree `h`; `b`: largest number of vertices of degree 4 -/
def exW (b : ℕ) (W : Win) (h P C : ℕ) : Bool := Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (Nat.blt W.u (near h P h)) (Nat.ble h 6)) (ex4 b W C) (Nat.beq h 4)) (ex8 W C) (Nat.beq h 8)

theorem num_digit {c : ℕ → ℕ} {n i : ℕ} (h : ∀ j < n, c j < 4) (hi : i < n) : dg (num c n) i = c i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - i - 1, by omega⟩
  show (num c (i + (m + 1)) >>> (2 * i)) &&& 3 = c i
  rw [num_shift fun j hj => h j (by omega), num_succ', show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  have := h i hi
  simp only [add_zero]; omega

theorem near_eq (h P : ℕ) : ∀ n, near h P n = ((range n).filter fun i => nr1 h P i = true).card
  | 0 => rfl
  | n + 1 => by
    rw [range_add_one, filter_insert]
    show near h P n + (Bool.rec 0 1 (nr1 h P n) : ℕ) = _
    rw [near_eq h P n]
    cases e : nr1 h P n
    · simp
    · rw [if_pos rfl, card_insert_of_notMem (by simp)]

variable {T : Atlas} {v u w : Label}

/-- the numbers of the letters of a word are numbers of neighbours -/
theorem cnt_eq (r : T.Regular) (e : T.edge v u) (d : ℕ) : cnt (wd T v u) (T.nbr v).card d = ((T.nbr v).filter fun x => dc T x = d).card := by
  have im : ((T.nbr v).filter fun x => dc T x = d) = ((range (T.nbr v).card).filter fun i => dc T (T.ringAt v u i) = d).image (T.ringAt v u) := by
    conv_lhs => rw [← Atlas.ringAt_image r e]
    rw [filter_image]
  rw [im, card_image_of_injOn]
  · rfl
  · exact (Atlas.ringAt_injOn r e).mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1)

theorem sum_letters (S : Finset Label) : ∑ x ∈ S, dc T x =
    (S.filter fun x => dc T x = 1).card + (2 * (S.filter fun x => dc T x = 2).card + 3 * (S.filter fun x => dc T x = 3).card) := by
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have := dc_lt T x
  generalize dc T x = a at *
  interval_cases a <;> rfl

/-- meaning of the condition, `w`: the vertex of degree 8, `b`: at most so many vertices of degree 4 -/
structure WinT (T : Atlas) (w : Label) (b : ℕ) (W : Win) : Prop where
  eight : ∀ x, dc T x = 3 ↔ x = w
  four : (univ.filter fun x => dc T x = 0).card ≤ b
  l : W.l ≤ ((T.nbr w).filter fun x => dc T x = 0).card
  u : ((T.nbr w).filter fun x => dc T x = 0).card ≤ W.u
  L : W.L ≤ ∑ x ∈ T.nbr w, dc T x
  U : ∑ x ∈ T.nbr w, dc T x ≤ W.U
  tv : ∀ x, (T.nbr x).card = 4 → W.t ≤ ∑ y ∈ T.nbr x, dc T y ∧ ∑ y ∈ T.nbr x, dc T y ≤ W.v

/-- consecutive neighbours are joined -/
theorem ring_edge (r : T.Regular) (pure : T.Pure) (e : T.edge v u) (i : ℕ) : T.edge (T.ringAt v u i) (T.ringAt v u (i + 1)) := by
  obtain ⟨k, f⟩ := pure _ _ (r.rev (Atlas.ringAt_edge r e i))
  rw [Atlas.ringAt_succ, f.a.next]; exact r.rev f.c.edge

theorem WinT.hex {b : ℕ} {W : Win} (h : WinT T w b W) (r : T.Regular) (pure : T.Pure) (e : T.edge v u) :
    exW b W (T.nbr v).card (num (wd T v u) (T.nbr v).card) (pack fun d => cnt (wd T v u) (T.nbr v).card d) = false := by
  have small d : cnt (wd T v u) (T.nbr v).card d < 256 := by
    have a : cnt (wd T v u) (T.nbr v).card d ≤ (T.nbr v).card := (card_filter_le _ _).trans_eq (card_range _)
    have b : (T.nbr v).card ≤ 21 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have bt d (hd : d < 4) : byt (pack fun d => cnt (wd T v u) (T.nbr v).card d) d = ((T.nbr v).filter fun x => dc T x = d).card := by
    rw [byt_pack (fun d _ => small d) hd, cnt_eq r e]
  have ls : lsum (pack fun d => cnt (wd T v u) (T.nbr v).card d) = ∑ x ∈ T.nbr v, dc T x := by
    rw [sum_letters]
    show byt _ 1 + (2 * byt _ 2 + 3 * byt _ 3) = _
    rw [bt 1 (by norm_num), bt 2 (by norm_num), bt 3 (by norm_num)]
  have h4 := r.degree v
  have nl {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
    cases q : Nat.blt a b
    · rfl
    · have := Nat.ble_eq.mp q; omega
  have dig i (hi : i < (T.nbr v).card) : dg (num (wd T v u) (T.nbr v).card) i = dc T (T.ringAt v u i) := num_digit (fun _ _ => dc_lt T _) hi
  generalize num (wd T v u) (T.nbr v).card = P at *
  by_cases c8 : (T.nbr v).card = 8
  · obtain rfl : v = w := (h.eight v).mp (by unfold dc; omega)
    rw [c8] at bt ls ⊢
    show ex8 W _ = false
    unfold ex8
    rw [ls, bt 0 (by norm_num), nl h.l, nl h.u, nl h.L, nl h.U]; rfl
  by_cases c4 : (T.nbr v).card = 4
  · have dv : dc T v = 0 := by unfold dc; omega
    have tv := h.tv v c4
    rw [c4] at bt ls ⊢
    show ex4 b W _ = false
    unfold ex4
    rw [ls, bt 3 (by norm_num), nl tv.1, nl tv.2]
    have a1 : and (Nat.beq W.u 0) (Nat.blt 0 ((T.nbr v).filter fun x => dc T x = 3).card) = false := by
      cases q : Nat.beq W.u 0
      · rfl
      · have u0 := Nat.eq_of_beq_eq_true q
        refine nl (Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx x3 => ?_)))
        obtain rfl := (h.eight x).mp x3
        have := h.u
        rw [u0] at this
        exact absurd (mem_filter.mpr ⟨Atlas.mem_nbr.mpr (r.rev (Atlas.mem_nbr.mp hx)), dv⟩) (by rw [card_eq_zero.mp (Nat.le_zero.mp this)]; exact notMem_empty _)
    have a2 : and (Nat.ble b W.l) (Nat.beq ((T.nbr v).filter fun x => dc T x = 3).card 0) = false := by
      cases q : Nat.ble b W.l
      · rfl
      · have lb := Nat.le_of_ble_eq_true q
        have all : ((T.nbr w).filter fun x => dc T x = 0) = univ.filter fun x => dc T x = 0 :=
          eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _)) (h.four.trans (lb.trans h.l))
        have mv : v ∈ (T.nbr w).filter fun x => dc T x = 0 := by rw [all]; exact mem_filter.mpr ⟨mem_univ _, dv⟩
        have mw : w ∈ (T.nbr v).filter fun x => dc T x = 3 :=
          mem_filter.mpr ⟨Atlas.mem_nbr.mpr (r.rev (Atlas.mem_nbr.mp (mem_filter.mp mv).1)), (h.eight w).mpr rfl⟩
        have := card_pos.mpr ⟨w, mw⟩
        cases z : Nat.beq ((T.nbr v).filter fun x => dc T x = 3).card 0
        · rfl
        · have := Nat.eq_of_beq_eq_true z; omega
    rw [a1, a2]; rfl
  have e8 : Nat.beq (T.nbr v).card 8 = false := by
    cases q : Nat.beq (T.nbr v).card 8
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true q) c8
  have e4 : Nat.beq (T.nbr v).card 4 = false := by
    cases q : Nat.beq (T.nbr v).card 4
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true q) c4
  unfold exW
  rw [e8, e4]
  show (Bool.rec false (Nat.blt W.u (near (T.nbr v).card P (T.nbr v).card)) (Nat.ble (T.nbr v).card 6) : Bool) = false
  cases q : Nat.ble (T.nbr v).card 6
  · rfl
  refine nl (le_trans ?_ h.u)
  rw [near_eq]
  refine card_le_card_of_injOn (T.ringAt v u) (fun i hi => ?_) ((Atlas.ringAt_injOn r e).mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1))
  obtain ⟨hi, a⟩ := mem_filter.mp (mem_coe.mp hi)
  have hi := mem_range.mp hi
  unfold nr1 at a
  rw [Bool.and_eq_true, Bool.or_eq_true] at a
  obtain ⟨a0, a1⟩ := a
  have a0 := Nat.eq_of_beq_eq_true a0
  rw [dig i hi] at a0
  have pos : 0 < (T.nbr v).card := by omega
  have key : T.edge w (T.ringAt v u i) := by
    rcases a1 with a1 | a1
    · have a1 : dg P ((i + 1) % (T.nbr v).card) = 3 := Nat.eq_of_beq_eq_true a1
      rw [dig _ (Nat.mod_lt _ pos)] at a1
      have a1 : dc T (T.ringAt v u ((i + 1) % (T.nbr v).card)) = 3 := a1
      rw [ring_mod r e] at a1
      have := ring_edge r pure e i
      rw [(h.eight _).mp a1] at this
      exact r.rev this
    · have a1 : dg P ((i + ((T.nbr v).card - 1)) % (T.nbr v).card) = 3 := Nat.eq_of_beq_eq_true a1
      rw [dig _ (Nat.mod_lt _ pos)] at a1
      have a1 : dc T (T.ringAt v u ((i + ((T.nbr v).card - 1)) % (T.nbr v).card)) = 3 := a1
      rw [ring_mod r e] at a1
      have := ring_edge r pure e (i + ((T.nbr v).card - 1))
      rw [(h.eight _).mp a1, show i + ((T.nbr v).card - 1) + 1 = i + (T.nbr v).card by omega, Atlas.ringAt_add_card r e] at this
      exact this
  exact mem_coe.mpr (mem_filter.mpr ⟨Atlas.mem_nbr.mpr key, a0⟩)

/-! ### Certificates -/

/-- The kernel facts about the stars, words with `Ex h P C = true` are left out; otherwise as in `CapOK`. -/
structure WinOK (C : CD) (O : List ℕ) (n K : ℕ → ℕ) (Ex : ℕ → ℕ → ℕ → Bool) : Prop where
  z : C.z = 0
  small : ∀ h ∈ O, 4 ≤ h ∧ h ≤ 8
  room : ∀ h ∈ O, ∀ e < 4, n e ≤ byt (K h) e + (if min (h - 4) 3 = e then 1 else 0) ∨ h ≤ byt (K h) e
  words : ∀ h ∈ O, words (fun P c => or (Ex h P c) (leaf C.D (C.Lb h) (C.B h) 0 0 h P c)) (K h) h 0 0 0 = true
  labs : ∀ h ∈ O, labs C.D.d C.m 0 (C.g h) (C.B h) C.Q [0, 1, 2, 3] (min (h - 4) 3) 256 = true
  big : ∀ h ∈ O, ∀ a < 256, tb (C.B h) 32 4294967295 a < 7 * 2 ^ 24 ∨ 8 * 2 ^ 24 ≤ tb (C.B h) 32 4294967295 a

variable {C : CD} {O : List ℕ} {n K : ℕ → ℕ} {Ex : ℕ → ℕ → ℕ → Bool}

theorem WinOK.stars (W : WinOK C O n K Ex) (r : T.Regular) (mem : ∀ v, (T.nbr v).card ∈ O)
    (cap : ∀ e < 4, (univ.filter fun x => dc T x = e).card ≤ n e)
    (hex : ∀ v u, T.edge v u → Ex (T.nbr v).card (num (wd T v u) (T.nbr v).card) (pack fun d => cnt (wd T v u) (T.nbr v).card d) = false) : StarsC T C.D C.Lb C.B := by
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
  simp only [zero_add, pow_zero, one_mul] at s
  rw [hex v u e, Bool.false_or] at s
  exact leaf_sound (by omega) (fun i _ => dc_lt T _) s

theorem WinOK.loc (W : WinOK C O n K Ex) (r : T.Regular) (pure : T.Pure) (mem : ∀ v, (T.nbr v).card ∈ O)
    (S : StarsC T C.D C.Lb C.B) : Loc C T (lc T C.Lb) := by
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

/-- the condition on the star of the vertex `w` of degree 8 and on the stars of the vertices of degree 4 -/
structure Cond (T : Atlas) (w : Label) (W : Win) : Prop where
  l : W.l ≤ ((T.nbr w).filter fun x => dc T x = 0).card
  u : ((T.nbr w).filter fun x => dc T x = 0).card ≤ W.u
  L : W.L ≤ ∑ x ∈ T.nbr w, dc T x
  U : ∑ x ∈ T.nbr w, dc T x ≤ W.U
  tv : ∀ x, (T.nbr x).card = 4 → W.t ≤ ∑ y ∈ T.nbr x, dc T y ∧ ∑ y ∈ T.nbr x, dc T y ≤ W.v

/-- no minimizer with one vertex `w` of degree 8, no vertex of degree 7 and `a ≤ n4 ≤ b` satisfies the condition -/
def ShutW (a b : ℕ) (W : Win) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 8) → ∀ w, (A.atlas.nbr w).card = 8 →
  nd A 8 = 1 → nd A 7 = 0 → a ≤ nd A 4 → nd A 4 ≤ b → ¬ Cond A.atlas w W

theorem three_iff {Y : Config} (A : Faceted Y) (le : ∀ v, (A.atlas.nbr v).card ≤ 8) {w : Label} (hw : (A.atlas.nbr w).card = 8) (one : nd A 8 = 1) (no : nd A 7 = 0) (x : Label) :
    dc A.atlas x = 3 ↔ x = w := by
  constructor
  · intro h
    have c : (A.atlas.nbr x).card = 7 ∨ (A.atlas.nbr x).card = 8 := by have := le x; unfold dc at h; omega
    rcases c with c | c
    · have := nd_pos A c; omega
    · exact card_le_one.mp one.le x (mem_filter.mpr ⟨mem_univ x, c⟩) w (mem_filter.mpr ⟨mem_univ w, hw⟩)
  · rintro rfl; unfold dc; omega

/-- **A certificate for one vertex of degree 8 with a condition on its star.** -/
theorem shut_win {G a0 b0 : ℕ} {W : Win} (ok : OK C) (V : WinOK C O n K (exW b0 W)) (neg : C.R ≤ (G : ℤ) * (2 ^ 30 * 1000000))
    (ar : ∀ a b c d e : ℕ, a + b + c + d + e = 21 → a * 4 + b * 5 + c * 6 + d * 7 + e * 8 = 114 → (a0 ≤ a ∧ a ≤ b0) ∧ d = 0 ∧ e = 1 →
      ((4 ∈ O ∨ a = 0) ∧ (5 ∈ O ∨ b = 0) ∧ (6 ∈ O ∨ c = 0) ∧ (7 ∈ O ∨ d = 0) ∧ (8 ∈ O ∨ e = 0)) ∧ (a ≤ n 0 ∧ b ≤ n 1 ∧ c ≤ n 2 ∧ d + e ≤ n 3) ∧
      G ≤ a * C.g 4 + b * C.g 5 + c * C.g 6 + d * C.g 7 + e * C.g 8) (h07 : Known) : ShutW a0 b0 W := by
  intro Y hY A le w hw one no lo hi q
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have e1 := sum_deg A deg le (fun _ => 1)
  have e2 := sum_deg A deg le (fun h => h)
  have e3 := sum_deg A deg le C.g
  rw [Icc48] at e1 e2 e3
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  obtain ⟨⟨o4, o5, o6, o7, o8⟩, ⟨n0, n1, n2, n3⟩, b⟩ := ar (nd A 4) (nd A 5) (nd A 6) (nd A 7) (nd A 8) (by omega) (by omega) ⟨⟨lo, hi⟩, no, one⟩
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
  have wt : WinT A.atlas w b0 W := ⟨three_iff A le hw one no, l0.trans hi, q.l, q.u, q.L, q.U, q.tv⟩
  have t := total_loc h07 ok (V.loc r pure mem (V.stars r mem caps fun v u e => wt.hex r pure e)) hY A
  have c : G ≤ ∑ x, C.g (A.atlas.nbr x).card := by rw [e3]; exact b
  exact absurd (neg.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr c) (by norm_num))) (not_le.mpr t)
end T21.C8
#print axioms T21.C8.shut_win
