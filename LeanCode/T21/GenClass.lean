import T21.GenShape

/-! # The search of one class: units, stages, and the list of hulls -/

noncomputable section
open Finset
namespace T21.Gen
open Hull27 Hull27.Atlas

variable {T : Atlas} {s : Label → ℕ} {C C0 : Cls} {u v : Label} {w b HH nH : ℕ} {hs : List ℕ} {E : List End} {N : List ℕ}

/-! ## Finished states -/

/-- the vertex at the place `k` of the list of faces: the places `3 i, 3 i + 1, 3 i + 2` are the face `i` -/
def fv (F k : ℕ) : ℕ := byt F k / 8

/-- `T` is the hull `F`: all its 38 faces are faces of `T` under a labelling. -/
def Fit (T : Atlas) (F : ℕ) : Prop := ∃ φ : ℕ → Label, (∀ x y, 1 ≤ x → x ≤ 21 → 1 ≤ y → y ≤ 21 → φ x = φ y → x = y) ∧
  ∀ i < 38, T.Tri (φ (fv F (3 * i))) (φ (fv F (3 * i + 1))) (φ (fv F (3 * i + 2)))

/-- the labels of a hull are in `1 .. 21` -/
def Labs (F : ℕ) : Prop := ∀ k < 114, ∃ a, 1 ≤ a ∧ a ≤ 21 ∧ byt F k = 8 * a

theorem and_iff {a b : Bool} : and a b = true ↔ a = true ∧ b = true := by simp

theorem eqs_ok : ∀ {l m : List ℕ}, eqs l m = true → l = m
  | [], [], _ => rfl
  | x :: l, y :: m, h => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rw [Nat.eq_of_beq_eq_true h1, eqs_ok h2]
  | [], _ :: _, h => absurd h (by simp [eqs])
  | _ :: _, [], h => absurd h (by simp [eqs])

theorem hullAt_eq (HH k : ℕ) : hullAt HH k = HH / 2 ^ (912 * k) % 2 ^ 912 := by
  unfold hullAt
  rw [show Nat.shiftRight HH (Nat.mul 912 k) = HH / 2 ^ (912 * k) from Nat.shiftRight_eq_div_pow _ _]
  exact land_low _ _

theorem lab1_ok {a : ℕ} (h : lab1 a = true) : ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ a = 8 * p := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  obtain ⟨h2, h3⟩ := and_iff.mp h2
  have h1 := Nat.eq_of_beq_eq_true h1; have h2 := Nat.ble_eq.mp h2; have h3 := Nat.ble_eq.mp h3
  have h1 : a % 8 = 0 := by rw [← h1]; exact (Nat.and_two_pow_sub_one_eq_mod _ 3).symm
  exact ⟨a / 8, by omega, by omega, by omega⟩

theorem perms_ok {P Q : ℕ} : ∀ {n x : ℕ}, perms P Q n (8 * x) = true → ∀ y, x ≤ y → y < x + n →
    ∃ p, 1 ≤ p ∧ p ≤ 21 ∧ byt P y = 8 * p ∧ byt Q p = 8 * y
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, x, h, y, h1, h2 => by
    obtain ⟨h3, h4⟩ := and_iff.mp h
    rcases Nat.lt_or_ge x y with l | l
    · exact perms_ok (n := n) (x := x + 1) h4 y l (by omega)
    · obtain rfl : y = x := by omega
      obtain ⟨a1, a2⟩ := and_iff.mp h3
      rw [by_eq] at a1 a2
      obtain ⟨p, p1, p2, hp⟩ := lab1_ok a1
      have a2 := Nat.eq_of_beq_eq_true a2
      rw [hp, by_eq] at a2
      exact ⟨p, p1, p2, hp, a2⟩

theorem faces_ok {P : ℕ} : ∀ {n F : ℕ}, faces w P n F = true → ∀ i < n,
    Nat.land (Nat.shiftRight w (32 * (Nat.land (Nat.shiftRight P (byt F (3 * i + 1))) 255) + Nat.land (Nat.shiftRight P (byt F (3 * i))) 255)) 255 =
      Nat.land (Nat.shiftRight P (byt F (3 * i + 2))) 255
  | 0, _, _, _, h => by omega
  | n + 1, F, h, i, hi => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    cases i with
    | zero =>
      have := Nat.eq_of_beq_eq_true h1
      rw [land255 F, show Nat.shiftRight F 8 = Nat.shiftRight F (8 * 1) from rfl, show Nat.shiftRight F 16 = Nat.shiftRight F (8 * 2) from rfl, by_eq, by_eq] at this
      rw [mul_zero, zero_add, zero_add, show byt F 0 = F % 256 by simp [byt]]
      exact this
    | succ i =>
      have := faces_ok h2 i (by omega)
      have e : ∀ k, byt (Nat.shiftRight F 24) k = byt F (3 + k) := fun k => by
        rw [show Nat.shiftRight F 24 = Nat.shiftRight F (8 * 3) from rfl, shr, byt_div]
      rw [e, e, e] at this
      rw [show 3 * (i + 1) = 3 + 3 * i by ring, add_assoc, add_assoc]; exact this

theorem facesM_ok {P : ℕ} : ∀ {n F : ℕ}, facesM w P n F = true → ∀ i < n,
    Nat.land (Nat.shiftRight w (32 * (Nat.land (Nat.shiftRight P (byt F (3 * i))) 255) + Nat.land (Nat.shiftRight P (byt F (3 * i + 1))) 255)) 255 =
      Nat.land (Nat.shiftRight P (byt F (3 * i + 2))) 255
  | 0, _, _, _, h => by omega
  | n + 1, F, h, i, hi => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    cases i with
    | zero =>
      have := Nat.eq_of_beq_eq_true h1
      rw [land255 F, show Nat.shiftRight F 8 = Nat.shiftRight F (8 * 1) from rfl, show Nat.shiftRight F 16 = Nat.shiftRight F (8 * 2) from rfl, by_eq, by_eq] at this
      rw [mul_zero, zero_add, zero_add, show byt F 0 = F % 256 by simp [byt]]
      exact this
    | succ i =>
      have := facesM_ok h2 i (by omega)
      have e : ∀ k, byt (Nat.shiftRight F 24) k = byt F (3 + k) := fun k => by
        rw [show Nat.shiftRight F 24 = Nat.shiftRight F (8 * 3) from rfl, shr, byt_div]
      rw [e, e, e] at this
      rw [show 3 * (i + 1) = 3 + 3 * i by ring, add_assoc, add_assoc]; exact this

/-- the labelling of a hull by the labels of a finished state -/
theorem hull_map {ψ : ℕ → Label} (S : Shape T w ψ) {P Q : ℕ} (h1 : perms P Q 21 8 = true) : ∃ φ : ℕ → Label,
    (∀ x y, 1 ≤ x → x ≤ 21 → 1 ≤ y → y ≤ 21 → φ x = φ y → x = y) ∧
    ∀ x y z, 1 ≤ x → x ≤ 21 → 1 ≤ y → y ≤ 21 → 1 ≤ z → z ≤ 21 →
      Nat.land (Nat.shiftRight w (32 * (Nat.land (Nat.shiftRight P (8 * y)) 255) + Nat.land (Nat.shiftRight P (8 * x)) 255)) 255 =
        Nat.land (Nat.shiftRight P (8 * z)) 255 → T.Tri (φ x) (φ y) (φ z) := by
  have pm := perms_ok (n := 21) (x := 1) h1
  refine ⟨fun x => ψ (byt P x / 8), fun x y x1 x2 y1 y2 e => ?_, fun a c d a1 a2 c1 c2 d1 d2 f => ?_⟩
  · obtain ⟨p, p1, p2, e1, e2⟩ := pm x x1 (by omega)
    obtain ⟨q, q1, q2, e3, e4⟩ := pm y y1 (by omega)
    have e : ψ (byt P x / 8) = ψ (byt P y / 8) := e
    rw [e1, e3, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at e
    have := S.inj p q ⟨p1, p2⟩ ⟨q1, q2⟩ e
    subst this; omega
  · obtain ⟨p, p1, p2, e1, -⟩ := pm a a1 (by omega)
    obtain ⟨q, q1, q2, e2, -⟩ := pm c c1 (by omega)
    obtain ⟨r, r1, r2, e3, -⟩ := pm d d1 (by omega)
    rw [by_eq, by_eq, by_eq, e1, e2, e3, show 32 * (8 * q) + 8 * p = 8 * (32 * q + p) by ring, by_eq] at f
    obtain ⟨z, -, e, t⟩ := S.tri p q ⟨p1, p2⟩ ⟨q1, q2⟩ (by omega)
    obtain rfl : z = r := by omega
    simp only [Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num), e1, e2, e3]
    exact t

/-- A finished state that passes the comparison is the hull. -/
theorem hull_ok {ψ : ℕ → Label} (S : Shape T w ψ) {P Q F : ℕ} (hF : Labs F) (h1 : perms P Q 21 8 = true)
    (h2 : faces w P 38 F = true) : Fit T F := by
  obtain ⟨φ, inj, tr⟩ := hull_map S h1
  refine ⟨φ, inj, fun i hi => ?_⟩
  have f := faces_ok h2 i hi
  obtain ⟨a, a1, a2, ea⟩ := hF (3 * i) (by omega)
  obtain ⟨c, c1, c2, ec⟩ := hF (3 * i + 1) (by omega)
  obtain ⟨d, d1, d2, ed⟩ := hF (3 * i + 2) (by omega)
  rw [ea, ec, ed] at f
  simp only [fv, ea, ec, ed, Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num)]
  exact tr a c d a1 a2 c1 c2 d1 d2 f

theorem mir_ok {ψ : ℕ → Label} (r : T.Regular) (S : Shape T w ψ) {P Q F : ℕ} (hF : Labs F) (h1 : perms P Q 21 8 = true)
    (h2 : facesM w P 38 F = true) : Fit (flip T) F := by
  obtain ⟨φ, inj, tr⟩ := hull_map S h1
  refine ⟨φ, inj, fun i hi => ?_⟩
  have f := facesM_ok h2 i hi
  obtain ⟨a, a1, a2, ea⟩ := hF (3 * i) (by omega)
  obtain ⟨c, c1, c2, ec⟩ := hF (3 * i + 1) (by omega)
  obtain ⟨d, d1, d2, ed⟩ := hF (3 * i + 2) (by omega)
  rw [ea, ec, ed] at f
  simp only [fv, ea, ec, ed, Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num)]
  exact tri_flip r (tr c a d c1 c2 a1 a2 d1 d2 f)

/-! ## Units -/

/-- The meaning of an end of a unit -/
def End.Ok (T : Atlas) (s : Label → ℕ) : End → Prop
  | .st w b hs => ¬St T s w b hs
  | .fin _ => True
/-- All ends are closed. -/
def AllOk (T : Atlas) (s : Label → ℕ) : List End → Prop
  | [] => True
  | .st w b hs :: E => ¬St T s w b hs ∧ AllOk T s E
  | .fin _ :: E => AllOk T s E
theorem AllOk.all : ∀ {E : List End}, AllOk T s E → ∀ e ∈ E, e.Ok T s
  | [], _, _, h => absurd h (by simp)
  | .st _ _ _ :: _, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ h.1) fun he => AllOk.all h.2 _ he
  | .fin _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => AllOk.all (E := E) h _ he

variable {J : List ℕ → ℕ → Bool}

theorem hook_ok (X : Ctx T s C) (no : Never J T) (hE : ∀ e ∈ E, e.Ok T s) :
    ∀ i w b hs, hook J E i w b hs = true → ¬St T s w b hs := by
  intro i w b hs h
  have sub : ∀ e ∈ List.drop i E, e.Ok T s := fun e he => hE e (List.mem_of_mem_drop he)
  unfold hook at h
  generalize List.drop i E = D at h sub
  cases D with
  | nil => exact absurd h (by simp)
  | cons e D =>
    have ok := sub e (by simp)
    cases e with
    | st w' b' hs' =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      obtain ⟨h2, h3⟩ := and_iff.mp h2
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eqs_ok h3]; exact ok
    | fin d =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      cases hs with
      | nil => exact fun S => let ⟨φ, F⟩ := St.shape X S; no d w φ h2 F
      | cons _ _ => exact absurd h1 (by simp [isNil])

/-- A unit whose ends are closed is closed. -/
theorem unit_ok (X : Ctx T s C) (K : Slk T s C) (no : Never J T) {L : List ℕ}
    (h : (runs C (hook J E) L (.cons w b hs .nil)).done = true) (hE : AllOk T s E) : ¬St T s w b hs :=
  fun S => runs_sound X K (hook_ok X no hE.all) h (Or.inl S)

/-! ## The hulls of the list -/

def dn (F k : ℕ) : ℕ := 32 * fv F k + fv F (k / 3 * 3 + (k + 1) % 3)

theorem goodHulls_ok : ∀ {n k : ℕ}, goodHulls HH n k = true → ∀ j, k ≤ j → j < k + n → darts 38 (hullAt HH j) 0 = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, k, h, j, h1, h2 => by
    obtain ⟨h3, h4⟩ := and_iff.mp h
    rcases Nat.lt_or_ge k j with l | l
    · exact goodHulls_ok (n := n) (k := k + 1) h4 j l (by omega)
    · obtain rfl : j = k := by omega
      exact h3

theorem darts_labs : ∀ {n F M : ℕ}, darts n F M = true → ∀ k < 3 * n, ∃ a, 1 ≤ a ∧ a ≤ 21 ∧ byt F k = 8 * a
  | 0, _, _, _, _, h => by omega
  | n + 1, F, M, h, k, hk => by
    obtain ⟨h1, h⟩ := and_iff.mp h
    obtain ⟨h2, h⟩ := and_iff.mp h
    obtain ⟨h3, h⟩ := and_iff.mp h
    rw [show Nat.shiftRight F 8 = Nat.shiftRight F (8 * 1) from rfl, by_eq] at h2
    rw [show Nat.shiftRight F 16 = Nat.shiftRight F (8 * 2) from rfl, by_eq] at h3
    rw [land255] at h1
    have h := (and_iff.mp (and_iff.mp (and_iff.mp h).2).2).2
    match k with
    | 0 => exact lab1_ok (by rwa [show byt F 0 = F % 256 by simp [byt]])
    | 1 => exact lab1_ok h2
    | 2 => exact lab1_ok h3
    | k + 3 =>
      have := darts_labs h k (by omega)
      rwa [show Nat.shiftRight F 24 = Nat.shiftRight F (8 * 3) from rfl, shr, byt_div, Nat.add_comm 3 k] at this

theorem goodHulls_labs (h : goodHulls HH nH 0 = true) : ∀ k < nH, Labs (hullAt HH k) := fun k hk j hj =>
  darts_labs (n := 38) (goodHulls_ok h k (Nat.zero_le _) (by omega)) j (by omega)

/-- No hull of the list fits. -/
def NoFit (HH nH : ℕ) (T : Atlas) : Prop := ∀ k < nH, ¬Fit T (hullAt HH k) ∧ ¬Fit (flip T) (hullAt HH k)

theorem hullJ_ok (good : goodHulls HH nH 0 = true) (r : T.Regular) (no : NoFit HH nH T) : Never (hullJ HH nH) T := by
  intro d w φ h S
  have lb := goodHulls_labs good
  match d, h with
  | [m, P, Q, k], h =>
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h2
    have hk : k < nH := Nat.ble_eq.mp h1
    cases c : Nat.beq m 0 <;> rw [c] at h3
    · exact (no k hk).2 (mir_ok r S (lb k hk) h2 h3)
    · exact (no k hk).1 (hull_ok S (lb k hk) h2 h3)
  | [], h => exact absurd h (by simp [hullJ])
  | [_], h => exact absurd h (by simp [hullJ])
  | [_, _], h => exact absurd h (by simp [hullJ])
  | [_, _, _], h => exact absurd h (by simp [hullJ])
  | _ :: _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp [hullJ])

/-! ## Words -/

theorem turned_eq (r : List ℕ) {k : ℕ} (h : k ≤ r.length) : turned r k = r.rotate k := (List.rotate_eq_drop_append_take h).symm

/-- `r` is the word of a star of `T`. -/
def Has (T : Atlas) (r : List ℕ) : Prop := ∃ v u, T.edge v u ∧ T.word v u = r

theorem Has.turn (X : Ctx T s C) {r : List ℕ} {k : ℕ} (h : Has T (r.rotate k)) : Has T r := by
  obtain ⟨v, u, e, h⟩ := h
  have reg := X.ht.toRegular
  by_cases r0 : r = []
  · subst r0; exact ⟨v, u, e, by simpa using h⟩
  have len : 0 < r.length := List.length_pos_iff.mpr r0
  refine ⟨v, T.ringAt v u (r.length - k % r.length), ringAt_edge reg e _, ?_⟩
  rw [word_rotate reg e, h, List.rotate_rotate]
  have m := Nat.mod_lt k len
  have d := Nat.div_add_mod k r.length
  rw [show k + (r.length - k % r.length) = r.length * (k / r.length + 1) by rw [Nat.mul_succ]; omega]
  exact List.rotate_length_mul r _

theorem Has.rev (X : Ctx T s C) {r : List ℕ} (h : Has T r.reverse) : Has (flip T) r := by
  obtain ⟨v, u, e, h⟩ := h
  obtain ⟨x, a⟩ := X.ht.toRegular.pre e
  refine ⟨v, x, X.ht.toRegular.rev a.edge, ?_⟩
  rw [word_flip X.pure X.ht.toRegular (X.ht.toRegular.rev a.edge), a.next, h, List.reverse_reverse]

theorem Has.imgs (X : Ctx T s C) {r l : List ℕ} (hl : l ∈ imgs r) (h : Has T l) : Has T r ∨ Has (flip T) r := by
  unfold Gen.imgs at hl
  obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp hl
  have hk := List.mem_range.mp hk
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [turned_eq _ hk.le] at h; exact Or.inl (h.turn X)
  · rw [List.mem_singleton.mp hl, turned_eq _ (by rw [List.length_reverse]; exact hk.le)] at h
    exact Or.inr ((h.turn X).rev X)

theorem mem_words : ∀ {l : List ℕ}, (∀ d ∈ l, 4 ≤ d ∧ d ≤ 7) → l ∈ words l.length
  | [], _ => by simp [words]
  | d :: l, h => by
    have := mem_words (l := l) fun x hx => h x (by simp [hx])
    obtain ⟨h4, h7⟩ := h d (by simp)
    refine List.mem_flatMap.mpr ⟨l, this, ?_⟩
    simp only [List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false]; omega

theorem word_deg (X : Ctx T s C) (cap : Cap T) (v u : Label) : ∀ d ∈ T.word v u, 4 ≤ d ∧ d ≤ 7 := by
  intro d hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
  exact ⟨four_le X _, cap _⟩
theorem word_length {T : Atlas} (cap : Cap T) (v u : Label) : (T.word v u).length = deg T v := by rw [cap.deg]; simp [Atlas.word]

def cn (N : List ℕ) (k : ℕ) : ℕ := N.getD (k - 4) 0

theorem not_excess (X : Ctx T s C) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) {l : List ℕ} (h : Has T l) : excess N l = false := by
  obtain ⟨v, u, e, rfl⟩ := h
  rw [Bool.eq_false_iff]
  intro k
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp k
  have hd : 4 ≤ d ∧ d ≤ 7 := by simp at hd; omega
  have := star_count X cap e d hd.1 hd.2
  rw [hN d hd.1 hd.2] at this
  have h := Nat.ble_eq.mp h
  unfold cn at this
  omega

theorem entry_eq (t : Tr) (h i : ℕ) : entry t h i = tabVal t 3 h i := rfl

theorem lower_ok {t t0 : Tr} {K : List (List ℕ)} {rh : ℕ} (ok : lower t t0 N K rh = true) {l : List ℕ} (hl : ∀ d ∈ l, 4 ≤ d ∧ d ≤ 7)
    (h4 : 4 ≤ l.length) (h7 : l.length ≤ 7) : tabVal t 3 l.length (wnum l) ≤ tabVal t0 3 l.length (wnum l) ∨ l ∈ K ∨ excess N l = true := by
  have ok := List.all_eq_true.mp ok
  have lt := wnum_lt fun p hp => (hl p hp).2
  have key : ∀ n, 5 ^ l.length ≤ 3125 * n → (l.length, n) ∈ [(4, 1), (5, 1), (6, 5), (7, 25)] →
      tabVal t 3 l.length (wnum l) ≤ tabVal t0 3 l.length (wnum l) ∨ l ∈ K ∨ excess N l = true := by
    intro n hn hm
    have := ok _ hm
    simp only at this
    split_ifs at this with e
    · have := List.all_eq_true.mp this l (by rw [← e]; exact mem_words hl)
      rw [Bool.or_eq_true, Bool.or_eq_true, List.contains_iff_mem] at this
      rcases this with (h | h) | h
      · left; rw [e]; exact Nat.ble_eq.mp h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · left
      have := List.all_eq_true.mp this (wnum l / 3125) (List.mem_range.mpr (by omega))
      have := Nat.eq_of_beq_eq_true this
      unfold tabVal; rw [show l.length % 4 + 4 * 3 + 16 * (wnum l / 3125) = l.length % 4 + 12 + 16 * (wnum l / 3125) by ring, this]
  obtain e | e | e | e : l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 := by omega
  · exact key 1 (by rw [e]; norm_num) (by rw [e]; simp)
  · exact key 1 (by rw [e]; norm_num) (by rw [e]; simp)
  · exact key 5 (by rw [e]; norm_num) (by rw [e]; simp)
  · exact key 25 (by rw [e]; norm_num) (by rw [e]; simp)

theorem complete_ok {t0 : Tr} {B rh : ℕ} {R : List (List ℕ)} (ok : complete t0 B N R rh = true) {l : List ℕ} (hl : ∀ d ∈ l, 4 ≤ d ∧ d ≤ 7)
    (len : l.length = rh) : B < tabVal t0 3 l.length (wnum l) ∨ excess N l = true ∨ ∃ r ∈ R, l ∈ imgs r := by
  have := List.all_eq_true.mp ok l (by rw [← len]; exact mem_words hl)
  rw [Bool.or_eq_true, Bool.or_eq_true] at this
  rcases this with (h | h) | h
  · left; rw [len]; exact Nat.ble_eq.mp h
  · exact Or.inr (Or.inl h)
  · right; right
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    exact ⟨r, hr, List.contains_iff_mem.mp h⟩

/-! ## Stages

At the stage of the word `r` the words of the earlier stages do not occur in `T` or its mirror image. -/

/-- A stage: its word and its table -/
structure Stage where
  r : List ℕ
  C : Cls

/-- The table of a stage is correct, for the earlier words `K`. -/
structure Stage.Ok (C0 : Cls) (N : List ℕ) (rh : ℕ) (K : List (List ℕ)) (S : Stage) : Prop where
  bud : S.C.B = C0.B
  tab : TabOk S.C.t
  low : lower S.C.t C0.t N (K.flatMap imgs) rh = true

/-- No triangulation to which the test never applies has the word of the stage. -/
def Stage.Closed (J : List ℕ → ℕ → Bool) (N : List ℕ) (S : Stage) : Prop := ∀ (T : Atlas) (s : Label → ℕ), Ctx T s S.C → Cap T → Slk T s S.C →
  (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → ¬Has T S.r

theorem Stage.Ok.slk {S : Stage} {K : List (List ℕ)} {rh : ℕ} (O : S.Ok C0 N rh K) (X : Ctx T s C0) (cap : Cap T) (B : Both T s C0.sl)
    (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) (av : ∀ r ∈ K, ¬Has T r ∧ ¬Has (flip T) r) : Ctx T s S.C ∧ Slk T s S.C := by
  refine ⟨⟨X.ht, X.pure, X.conn, X.reg, by rw [O.bud]; exact X.sum⟩, O.tab, fun v u e _ => ?_⟩
  rw [letters_word cap]
  have len := word_length cap v u
  obtain ⟨h4, h7⟩ := X.reg v
  have has : Has T (T.word v u) := ⟨v, u, e, rfl⟩
  have fw := B.fw v u e
  rw [← cap.deg] at fw
  rcases lower_ok O.low (word_deg X cap v u) (by omega) (by omega) with h | h | h
  · rw [len] at h; exact h.trans fw
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
    rcases has.imgs X h with h | h
    · exact absurd h (av r hr).1
    · exact absurd h (av r hr).2
  · rw [not_excess X cap hN has] at h; exact absurd h (by simp)

/-- The stages one after the other -/
theorem stages_ok {rh : ℕ} (X : Ctx T s C0) (cap : Cap T) (B : Both T s C0.sl) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k)
    (no : Never J T) (no2 : Never J (flip T)) : ∀ (L : List Stage) (K : List (List ℕ)),
    (∀ i (h : i < L.length), L[i].Ok C0 N rh (K ++ (L.take i).map Stage.r)) → (∀ S ∈ L, S.Closed J N) →
    (∀ r ∈ K, ¬Has T r ∧ ¬Has (flip T) r) → ∀ S ∈ L, ¬Has T S.r ∧ ¬Has (flip T) S.r
  | [], _, _, _, _ => by simp
  | S :: L, K, ok, cl, av => by
    have O := ok 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] at O
    obtain ⟨X1, K1⟩ := O.slk X cap B hN av
    obtain ⟨X2, K2⟩ := O.slk X.flip cap (Both.flip X B) hN fun r hr => ⟨(av r hr).2, (av r hr).1⟩
    have first : ¬Has T S.r ∧ ¬Has (flip T) S.r :=
      ⟨cl S (by simp) T s X1 cap K1 hN no, cl S (by simp) (flip T) s X2 cap K2 hN no2⟩
    have rest := stages_ok X cap B hN no no2 L (K ++ [S.r]) (fun i h => by
      have := ok (i + 1) (by simp; omega)
      simpa using this) (fun S' h => cl S' (by simp [h])) (fun r hr => by
        rcases List.mem_append.mp hr with h | h
        · exact av r h
        · rw [List.mem_singleton.mp h]; exact first)
    intro S' h
    rcases List.mem_cons.mp h with rfl | h
    · exact first
    · exact rest S' h

/-- The search of a class: the test applies to `T` or to its mirror image. -/
theorem class_ok {rh : ℕ} (X : Ctx T s C0) (cap : Cap T) (B : Both T s C0.sl) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) (L : List Stage)
    (ok : ∀ i (h : i < L.length), L[i].Ok C0 N rh ((L.take i).map Stage.r)) (cl : ∀ S ∈ L, S.Closed J N)
    (cm : complete C0.t C0.B N (L.map Stage.r) rh = true) (r4 : 4 ≤ rh) (r7 : rh ≤ 7) (n0 : 0 < cn N rh)
    (no : Never J T) (no2 : Never J (flip T)) : False := by
  have av := stages_ok X cap B hN no no2 L [] (by simpa using ok) cl (by simp)
  -- a root
  rw [← hN rh r4 r7] at n0
  obtain ⟨v, hv⟩ := card_pos.mp n0
  have hv : deg T v = rh := by simpa using hv
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := four_le X v; omega)
  have e : T.edge v u := mem_nbr.mp hu
  have has : Has T (T.word v u) := ⟨v, u, e, rfl⟩
  have len := word_length cap v u
  rcases complete_ok cm (word_deg X cap v u) (len.trans hv) with h | h | ⟨r, hr, h⟩
  · have h1 := B.fw v u e
    rw [← cap.deg] at h1
    have h2 := (single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans X.sum
    rw [len] at h
    unfold Cls.sl at h1
    omega
  · rw [not_excess X cap hN has] at h; exact absurd h (by simp)
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hr
    have := av S hS
    exact (has.imgs X h).elim this.1 this.2

/-- A stage is closed if its first state is closed. -/
theorem closed_of {S : Stage} (w : ℕ) (hw : encB w (stV S.r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 21)
    (h : ∀ (T : Atlas) (s : Label → ℕ), Ctx T s S.C → Slk T s S.C → Never J T →
      ¬St T s w 0 [hole (List.range' 2 S.r.length)]) : S.Closed J N := by
  intro T s X cap K hN no ⟨v, u, e, hd⟩
  exact h T s X K no (star_st X (cap.lone v) hN e hd hw h28)

/-! ### One vertex of degree 8 as root -/

/-- No triangulation to which the test never applies and whose only vertex of degree more than 7 has degree 8 has the word `r` around this vertex,
if the slack of this vertex is at least `b`. `N` counts this vertex as a vertex of degree 7. -/
def Closed8 (J : List ℕ → ℕ → Bool) (N : List ℕ) (C : Cls) (b : ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas) (s : Label → ℕ), Ctx T s C → Slk T s C →
  (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → ∀ v u, Lone T v → T.edge v u → b ≤ s v → T.word v u ≠ r

theorem closed8_of {C : Cls} {b : ℕ} {r : List ℕ} (l8 : r.length = 8) (w : ℕ) (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 21)
    (h : ∀ (T : Atlas) (s : Label → ℕ), Ctx T s C → Slk T s C → Never J T → ¬St T s w b [hole (List.range' 2 r.length)]) : Closed8 J N C b r :=
  fun T s X K hN no _ _ lone e hb hd => h T s X K no (star_st_from X lone hN e hd hw h28 (Or.inr ⟨l8.ge, hb⟩))

/-- The case that the test is the comparison with a list of hulls -/
theorem list_ok (good : goodHulls HH nH 0 = true) (X : Ctx T s C0) (h : Never (hullJ HH nH) T → Never (hullJ HH nH) (flip T) → False) :
    ∃ k < nH, Fit T (hullAt HH k) ∨ Fit (flip T) (hullAt HH k) := by
  by_contra k
  have no : NoFit HH nH T := by
    intro j hj; constructor <;> intro h <;> exact k ⟨j, hj, by tauto⟩
  exact h (hullJ_ok good X.ht.toRegular no) (hullJ_ok good X.flip.ht.toRegular fun k hk => ⟨(no k hk).2, (no k hk).1⟩)

end T21.Gen
