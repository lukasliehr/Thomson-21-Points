import T21.GenRootK
import T21.GenSum

/-! # The search of a class with one table for all roots -/
noncomputable section
namespace T21.Gen
open Finset T21.Hull27 T21.Hull27.Atlas

/-! ### The list of the words -/
theorem nm4_inj : ∀ (l m : List ℕ) (a b : ℕ), l.length = m.length → (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → (∀ p ∈ m, 4 ≤ p ∧ p ≤ 7) →
    l.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) a = m.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) b → a = b ∧ l = m
  | [], [], _, _, _, _, _, h => ⟨h, rfl⟩
  | p :: l, q :: m, a, b, len, hl, hm, h => by
    obtain ⟨h1, h2⟩ := nm4_inj l m _ _ (by simpa using len) (fun x hx => hl x (by simp [hx])) (fun x hx => hm x (by simp [hx])) h
    have h1 : 4 * a + (p - 4) = 4 * b + (q - 4) := h1
    have := hl p (by simp); have := hm q (by simp)
    exact ⟨by omega, by rw [h2, show p = q by omega]⟩
  | [], _ :: _, _, _, len, _, _, _ => absurd len (by simp)
  | _ :: _, [], _, _, len, _, _, _ => absurd len (by simp)

theorem nm4_foldl (l : List ℕ) : ∀ a, l.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) a = a * 4 ^ l.length + nm4 l := by
  induction l with
  | nil => intro a; simp [nm4]
  | cons p l ih =>
    intro a
    have e : nm4 (p :: l) = l.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) (4 * 0 + (p - 4)) := rfl
    rw [List.foldl_cons, ih, e, ih, List.length_cons, pow_succ]
    show (4 * a + (p - 4)) * _ + _ = _; ring
theorem nm4_lt : ∀ {l : List ℕ}, (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → nm4 l < 4 ^ l.length
  | [], _ => by simp [nm4]
  | p :: l, h => by
    have := nm4_lt (l := l) fun x hx => h x (by simp [hx])
    have := h p (by simp)
    have e : nm4 (p :: l) = l.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) (4 * 0 + (p - 4)) := rfl
    rw [e, nm4_foldl, List.length_cons, pow_succ]
    have : p - 4 ≤ 3 := by omega
    nlinarith [Nat.mul_le_mul_right (4 ^ l.length) this]
/-- turning by one letter -/
theorem nm4_rotate {l : List ℕ} {h : ℕ} (len : l.length = h + 1) (hl : ∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) : nm4 (l.rotate 1) = rot4 (4 ^ h) (nm4 l) := by
  match l, len with
  | p :: l, len =>
    have len : l.length = h := by simpa using len
    have lt := nm4_lt (l := l) fun x hx => hl x (by simp [hx])
    rw [len] at lt
    have e : nm4 (p :: l) = nm4 l + (p - 4) * 4 ^ h := by
      show l.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) (4 * 0 + (p - 4)) = _
      rw [nm4_foldl, len, mul_zero, zero_add, Nat.add_comm]
    have r : nm4 (l ++ [p]) = 4 * nm4 l + (p - 4) := by simp [nm4]
    rw [List.rotate_cons_succ, List.rotate_zero, r, e]
    show _ = 4 * ((nm4 l + (p - 4) * 4 ^ h) % 4 ^ h) + (nm4 l + (p - 4) * 4 ^ h) / 4 ^ h
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]

theorem mark_sound {P : ℕ → Prop} {h : ℕ} {r : List ℕ} (len : r.length = h + 1) (hr : ∀ p ∈ r, 4 ≤ p ∧ p ≤ 7) : ∀ {n j M : ℕ} {k : ℕ → Bool},
    mark (4 ^ h) n (nm4 (r.rotate j)) M k = true → (∀ i < n, P (nm4 (r.rotate (j + i)))) → (∀ i, M.testBit i = true → P i) →
    ∃ M', k M' = true ∧ ∀ i, M'.testBit i = true → P i
  | 0, _, M, k, h, _, hM => ⟨M, h, hM⟩
  | n + 1, j, M, k, H, hl, hM => by
    have H : mark (4 ^ h) n (rot4 (4 ^ h) (nm4 (r.rotate j))) (M ||| 1 <<< nm4 (r.rotate j)) k = true := H
    rw [← nm4_rotate (by rw [List.length_rotate, len]) (fun p hp => hr p (List.mem_rotate.mp hp)), List.rotate_rotate] at H
    refine mark_sound len hr (n := n) H (fun i hi => by have := hl (i + 1) (by omega); rwa [show j + 1 + i = j + (i + 1) by ring]) fun i hi => ?_
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hM i hi
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hi
      rw [← of_decide_eq_true hi]; exact hl 0 (by omega)
theorem marks_sound {P : ℕ → Prop} {h : ℕ} : ∀ {R : List (List ℕ)} {M : ℕ} {k : ℕ → Bool}, marks (h + 1) (4 ^ h) R M k = true →
    (∀ r ∈ R, r.length = h + 1 ∧ (∀ p ∈ r, 4 ≤ p ∧ p ≤ 7) ∧ ∀ x ∈ imgs r, P (nm4 x)) →
    (∀ i, M.testBit i = true → P i) → ∃ M', k M' = true ∧ ∀ i, M'.testBit i = true → P i
  | [], M, k, H, _, hM => ⟨M, H, hM⟩
  | r :: R, M, k, H, hl, hM => by
    obtain ⟨len, hr, im⟩ := hl r (by simp)
    have H : mark (4 ^ h) (h + 1) (nm4 r) M (fun M' => mark (4 ^ h) (h + 1) (nm4 r.reverse) M' fun M'' => marks (h + 1) (4 ^ h) R M'' k) = true := H
    have i1 : ∀ i < h + 1, P (nm4 (r.rotate (0 + i))) := fun i hi => im _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by
      rw [zero_add, ← turned_eq _ (by omega)]; simp⟩)
    have i2 : ∀ i < h + 1, P (nm4 (r.reverse.rotate (0 + i))) := fun i hi => im _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by
      rw [zero_add, ← turned_eq _ (by rw [List.length_reverse]; omega)]; simp⟩)
    obtain ⟨M1, h1, hM1⟩ := mark_sound (j := 0) len hr (by rwa [List.rotate_zero]) i1 hM
    obtain ⟨M2, h2, hM2⟩ := mark_sound (r := r.reverse) (j := 0) (by rw [List.length_reverse, len]) (fun p hp => hr p (List.mem_reverse.mp hp))
      (by rwa [List.rotate_zero]) i2 hM1
    exact marks_sound (R := R) h2 (fun r hr => hl r (by simp [hr])) hM2

theorem allw_sound {f : List ℕ → ℕ → ℕ → Bool} : ∀ (w l : List ℕ) (a b : ℕ), allw f w.length l a b = true → (∀ p ∈ w, 4 ≤ p ∧ p ≤ 7) →
    f (w.reverse ++ l) (w.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) a) (w.foldl (fun a p => p - 3 + 5 * a) b) = true
  | [], l, a, b, h, _ => h
  | p :: w, l, a, b, h, hw => by
    have h : and (allw f w.length (4 :: l) (4 * a) (5 * b + 1)) (and (allw f w.length (5 :: l) (4 * a + 1) (5 * b + 2))
      (and (allw f w.length (6 :: l) (4 * a + 2) (5 * b + 3)) (allw f w.length (7 :: l) (4 * a + 3) (5 * b + 4)))) = true := h
    obtain ⟨h0, h⟩ := and_iff.mp h
    obtain ⟨h1, h⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h
    have k : allw f w.length (p :: l) (4 * a + (p - 4)) (p - 3 + 5 * b) = true := by
      have := hw p (by simp)
      obtain e | e | e | e : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      all_goals subst e; rw [Nat.add_comm _ (5 * b)]; assumption
    have := allw_sound w _ _ _ k fun x hx => hw x (by simp [hx])
    simpa using this

theorem mem_imgs {r x : List ℕ} (h : x ∈ imgs r) : x.length = r.length ∧ ∀ p ∈ x, p ∈ r := by
  obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp h
  have hk := List.mem_range.mp hk
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [turned_eq _ hk.le]; exact ⟨List.length_rotate .., fun p hp => List.mem_rotate.mp hp⟩
  · rw [List.mem_singleton.mp hx, turned_eq _ (by rw [List.length_reverse]; exact hk.le)]
    exact ⟨by simp, fun p hp => by simpa using hp⟩

theorem excess_reverse (N l : List ℕ) : excess N l.reverse = excess N l := by simp [excess]

theorem cover_ok {t0 : Tr} {B rh : ℕ} {N : List ℕ} {R : List (List ℕ)} (ok : cover t0 B N R rh = true) (h4 : 4 ≤ rh) {l : List ℕ} (hl : ∀ d ∈ l, 4 ≤ d ∧ d ≤ 7)
    (len : l.length = rh) : B < tabVal t0 3 l.length (wnum l) ∨ excess N l = true ∨ ∃ r ∈ R, l ∈ imgs r := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ rh by omega)
  obtain ⟨g, m⟩ := and_iff.mp ok
  have gr (r) (hr : r ∈ R) : r.length = h + 1 ∧ ∀ p ∈ r, 4 ≤ p ∧ p ≤ 7 := by
    obtain ⟨g1, g2⟩ := and_iff.mp (List.all_eq_true.mp g r hr)
    refine ⟨Nat.eq_of_beq_eq_true g1, fun p hp => ?_⟩
    have := and_iff.mp (List.all_eq_true.mp g2 p hp)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  obtain ⟨M, H, hM⟩ := marks_sound (P := fun i => ∃ r ∈ R, ∃ x ∈ imgs r, nm4 x = i) m (fun r hr => ⟨(gr r hr).1, (gr r hr).2, fun x hx => ⟨r, hr, x, hx, rfl⟩⟩) (by simp)
  have k := allw_sound l [] 0 0 (by rw [len]; exact H) hl
  rw [List.append_nil, excess_reverse, Bool.or_eq_true, Bool.or_eq_true] at k
  rcases k with k | k | k
  · right; right
    have b : M.testBit (nm4 l) = true := by
      have := Nat.eq_of_beq_eq_true k
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]; exact this
    obtain ⟨r, hr, x, hx, e⟩ := hM _ b
    obtain ⟨x1, x2⟩ := mem_imgs hx
    have xl : ∀ p ∈ x, 4 ≤ p ∧ p ≤ 7 := fun p hp => (gr r hr).2 p (x2 p hp)
    obtain ⟨-, e⟩ := nm4_inj x l 0 0 (by rw [x1, len]; exact (gr r hr).1) xl hl e
    exact ⟨r, hr, e ▸ hx⟩
  · left; rw [len]; exact Nat.ble_eq.mp k
  · exact Or.inr (Or.inl k)

/-! ### First states -/
theorem encR_ok {w w0 : ℕ} {r r0 : List ℕ} {q : ℕ → ℕ} (h0 : encB w0 (stV r0 q) = true) (len : r.length = r0.length) (h : encR w w0 (spec (stV r q)) = true) :
    encB w (stV r q) = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  have h := List.all_eq_true.mp h a ha
  have h0 := List.all_eq_true.mp h0 a ha
  have ha := List.mem_range.mp ha
  cases e : or (Nat.beq a 0) (Nat.beq a 23)
  · rw [e] at h
    have h := Nat.eq_of_beq_eq_true h
    have a0 : a ≠ 0 := by rintro rfl; cases e
    have a30 : a ≠ 23 := by rintro rfl; cases e
    refine List.all_eq_true.mpr fun c hc => ?_
    have h0 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp h0 c hc)
    have hc := List.mem_range.mp hc
    have b : byt w (32 * a + c) = byt w0 (32 * a + c) := by
      rw [← row_byt w a (show c ≤ 31 by omega), ← row_byt w0 a (show c ≤ 31 by omega)]
      exact congrArg (fun x => Nat.land (Nat.shiftRight x (8 * c)) 255) h
    rw [by_eq] at h0
    rw [by_eq, b, h0]
    have : spec (stV r0 q) a c = spec (stV r q) a c := by
      simp only [spec, stV, if_neg a0, if_neg a30, len]; congr!
    rw [this]; exact Nat.beq_refl _
  · rw [e] at h; exact h

/-! ### The class -/
variable {T : Atlas} {s : Label → ℕ} {C0 : Cls} {N : List ℕ} {J : List ℕ → ℕ → Bool}
/-- no triangulation with the table of the class has the word `r` -/
def Shuts (J : List ℕ → ℕ → Bool) (N : List ℕ) (C0 : Cls) (R : List (List ℕ)) : Prop := ∀ r ∈ R, (⟨r, C0⟩ : Stage).Closed J N
theorem Shuts.nil : Shuts J N C0 [] := fun _ h => absurd h (by simp)
theorem Shuts.cons {r : List ℕ} {R : List (List ℕ)} (h : (⟨r, C0⟩ : Stage).Closed J N) (H : Shuts J N C0 R) : Shuts J N C0 (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact H x hx
theorem Shuts.append {R S : List (List ℕ)} (h : Shuts J N C0 R) (k : Shuts J N C0 S) : Shuts J N C0 (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

/-- **The search of a class with one table for all roots.** -/
theorem roots_ok {rh : ℕ} {R : List (List ℕ)} (tab : TabOk C0.t) (cl : Shuts J N C0 R) (cm : cover C0.t C0.B N R rh = true) (r4 : 4 ≤ rh) (r7 : rh ≤ 7)
    (n0 : 0 < cn N rh) : Search J C0 N := by
  intro T s I no no2
  have X := I.ctx
  have B := I.both
  have cap := I.cap
  have K : ∀ {T : Atlas}, Cap T → Both T s C0.sl → Slk T s C0 := fun cap B => ⟨tab, fun v u e _ => by rw [letters_word cap, cap.deg]; exact B.fw v u e⟩
  rw [← I.cnt rh r4 r7] at n0
  obtain ⟨v, hv⟩ := card_pos.mp n0
  have hv : deg T v = rh := by simpa using hv
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := four_le X v; omega)
  have e : T.edge v u := mem_nbr.mp hu
  have has : Has T (T.word v u) := ⟨v, u, e, rfl⟩
  have len := word_length cap v u
  rcases cover_ok cm r4 (word_deg X cap v u) (len.trans hv) with h | h | ⟨r, hr, h⟩
  · have h1 := B.fw v u e
    rw [← cap.deg] at h1
    have h2 := (single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans X.sum
    rw [len] at h
    unfold Cls.sl at h1
    omega
  · rw [not_excess X cap I.cnt has] at h; exact absurd h (by simp)
  · rcases has.imgs X h with h | h
    · exact cl r hr T s X cap (K cap B) I.cnt no h
    · exact cl r hr (flip T) s X.flip I.flip.cap (K I.flip.cap (Both.flip X B)) I.flip.cnt no2 h
end T21.Gen
#print axioms T21.Gen.roots_ok
