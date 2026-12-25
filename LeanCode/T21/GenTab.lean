import T21.GenRun
import T21.GenCheck
import CAP.Core.PackedLemmas

/-! # The check of a slack table is sound: `tabChk t = true` gives `TabOk t` -/

namespace T21.Gen
open CAP Finset

@[simp] theorem force_eq (e : ℕ) (f : ℕ → Bool) : force e f = f e := rfl

/-- entry with 16 bits -/
def lane (A i : ℕ) : ℕ := A / 2 ^ (16 * i) % 65536

theorem lane_lt (A i : ℕ) : lane A i < 65536 := Nat.mod_lt _ (by norm_num)
theorem land65535 (x : ℕ) : Nat.land x 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16

theorem slot_land (w A B j : ℕ) : slot w (Nat.land A B) j = Nat.land (slot w A j) (slot w B j) := by
  rw [slot_eq, slot_eq, slot_eq]
  show (A &&& B) / _ % _ = (_ &&& _)
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem lane_slot (A i : ℕ) : lane A i = slot 16 A i := by rw [slot_eq, lane]; norm_num
theorem lane_land {A M i : ℕ} (h : lane M i = 65535) : lane (Nat.land A M) i = lane A i := by
  rw [lane_slot, slot_land, ← lane_slot, ← lane_slot, h, land65535, Nat.mod_eq_of_lt (lane_lt _ _)]
theorem lane_shift (A k i : ℕ) : lane (Nat.shiftRight A (16 * k)) i = lane A (i + k) := by
  unfold lane
  rw [show Nat.shiftRight A (16 * k) = A / 2 ^ (16 * k) from Nat.shiftRight_eq_div_pow _ _, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

/-! ## Comparing in lanes -/

theorem half_ok {m X Y : ℕ} (h : half (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) X Y = true) {j : ℕ} (hj : j < m) :
    lane X (2 * j) ≤ lane Y (2 * j) := by
  have key : ∀ Z, Nat.land Z (packSum 32 m fun _ => 65535) = packSum 32 m fun j => lane Z (2 * j) := fun Z => by
    have lt : Nat.land Z (packSum 32 m fun _ => 65535) < 2 ^ (32 * m) :=
      lt_of_le_of_lt Nat.and_le_right (packSum_lt 32 m _ fun _ _ => by norm_num)
    rw [← packSum_slot 32 m _ lt]
    refine packSum_congr _ _ fun j hj => ?_
    rw [slot_land, slot_packSum 32 m _ (fun _ _ => by norm_num) j hj, land65535, slot_eq, lane, show 16 * (2 * j) = 32 * j by ring]
    exact Nat.mod_mod_of_dvd _ (by norm_num)
  have h := Nat.eq_of_beq_eq_true h
  rw [key, key] at h
  have e1 : Nat.sub (Nat.add (packSum 32 m fun j => lane Y (2 * j)) (packSum 32 m fun _ => 65536)) (packSum 32 m fun j => lane X (2 * j)) =
      packSum 32 m fun j => lane Y (2 * j) + 65536 - lane X (2 * j) := by
    show packSum _ _ _ + packSum _ _ _ - _ = _
    rw [← packSum_add, packSum_sub]
    intro j _; have := lane_lt X (2 * j); omega
  have small : ∀ j < m, lane Y (2 * j) + 65536 - lane X (2 * j) < 2 ^ 32 := fun j _ => by have := lane_lt Y (2 * j); omega
  rw [e1] at h
  have h : (packSum 32 m fun j => lane Y (2 * j) + 65536 - lane X (2 * j)) &&& (packSum 32 m fun _ => 65536) = _ := h
  rw [packSum_and 32 m _ _ small (fun _ _ => by norm_num)] at h
  have := packSum_injective 32 m _ _ (fun j hj => lt_of_le_of_lt Nat.and_le_left (small j hj)) (fun _ _ => by norm_num) h j hj
  have le : (lane Y (2 * j) + 65536 - lane X (2 * j)) &&& 65536 ≤ lane Y (2 * j) + 65536 - lane X (2 * j) := Nat.and_le_left
  have := lane_lt X (2 * j)
  omega

theorem le16_ok {m X Y : ℕ} (h : le16 (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) X Y = true) {i : ℕ} (hi : i < 2 * m) :
    lane X i ≤ lane Y i := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · exact half_ok h1 (by omega)
  · have := half_ok h2 (j := j) (by omega)
    rwa [show 16 = 16 * 1 by norm_num, lane_shift, lane_shift] at this

/-! ## Masks -/

theorem wnum_foldl (l : List ℕ) : ∀ a, l.foldl (fun a p => p - 3 + 5 * a) a = a * 5 ^ l.length + wnum l := by
  induction l with
  | nil => intro a; simp [wnum]
  | cons p l ih =>
    intro a
    have e : wnum (p :: l) = l.foldl (fun a p => p - 3 + 5 * a) (p - 3 + 5 * 0) := rfl
    rw [List.foldl_cons, ih, e, ih, List.length_cons, pow_succ]; ring
theorem wnum_cons (p : ℕ) (l : List ℕ) : wnum (p :: l) = (p - 3) * 5 ^ l.length + wnum l := by
  have e : wnum (p :: l) = l.foldl (fun a p => p - 3 + 5 * a) (p - 3 + 5 * 0) := rfl
  rw [e, wnum_foldl]; ring
theorem wnum_append (l m : List ℕ) : wnum (l ++ m) = wnum l * 5 ^ m.length + wnum m := by
  rw [wnum, List.foldl_append, wnum_foldl]; rfl
theorem wnum_lt {l : List ℕ} (h : ∀ p ∈ l, p ≤ 7) : wnum l < 5 ^ l.length := by
  induction l with
  | nil => simp [wnum]
  | cons p l ih =>
    have := ih fun q hq => h q (by simp [hq])
    have := h p (by simp)
    have : (p - 3) * 5 ^ l.length ≤ 4 * 5 ^ l.length := Nat.mul_le_mul_right _ (by omega)
    rw [wnum_cons, List.length_cons, pow_succ]; omega

/-- The digits of the word are in the sets `S`. -/
def Adm (S : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | p :: l => p ≤ 7 ∧ S l.length / 2 ^ (p - 3) % 2 = 1 ∧ Adm S l

theorem Adm.le {S : ℕ → ℕ} : ∀ {l : List ℕ}, Adm S l → ∀ p ∈ l, p ≤ 7
  | [], _, _, h => absurd h (by simp)
  | q :: l, h, p, hp => (List.mem_cons.mp hp).elim (fun e => e ▸ h.1) fun hp => Adm.le h.2.2 p hp

theorem spread_eq (s w : ℕ) : spread s w = packSum w 5 fun d => s / 2 ^ d % 2 := by
  have o : ∀ x, Nat.land x 1 = x % 2 := fun x => Nat.and_two_pow_sub_one_eq_mod x 1
  have r : ∀ k, Nat.shiftRight s k = s / 2 ^ k := fun k => Nat.shiftRight_eq_div_pow s k
  have l : ∀ x k, Nat.shiftLeft x k = x * 2 ^ k := fun x k => Nat.shiftLeft_eq x k
  unfold spread
  rw [o, o, o, o, o, r, r, r, r, l, l, l, l]
  show s % 2 + _ * 2 ^ w + _ * 2 ^ (2 * w) + _ * 2 ^ (3 * w) + _ * 2 ^ (4 * w) = _
  simp only [packSum, sum_range_succ, range_zero, sum_empty, mul_zero, pow_zero, mul_one, Nat.div_one, zero_add]
  rw [mul_comm 2 w, mul_comm 3 w, mul_comm 4 w]

theorem msk_succ (S : ℕ → ℕ) (n : ℕ) : msk S (n + 1) = packSum (16 * 5 ^ n) 5 fun d => msk S n * (S n / 2 ^ d % 2) := by
  show msk S n * spread (S n) (16 * 5 ^ n) = _
  rw [spread_eq, packSum_mul]
theorem msk_lt (S : ℕ → ℕ) : ∀ n, msk S n < 2 ^ (16 * 5 ^ n)
  | 0 => by show 65535 < _; norm_num
  | n + 1 => by
    rw [msk_succ, show 16 * 5 ^ (n + 1) = 16 * 5 ^ n * 5 by ring]
    refine packSum_lt _ _ _ fun d _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (show _ ≤ 1 by omega)) ?_
    rw [mul_one]; exact msk_lt S n

theorem lane_msk {S : ℕ → ℕ} : ∀ {l : List ℕ}, Adm S l → lane (msk S l.length) (wnum l) = 65535
  | [], _ => by show 65535 / 2 ^ (16 * 0) % 65536 = 65535; norm_num
  | p :: l, h => by
    have ih := lane_msk h.2.2
    have lt := wnum_lt h.2.2.le
    have bd := msk_lt S l.length
    have sm : ∀ d < 5, msk S l.length * (S l.length / 2 ^ d % 2) < 2 ^ (16 * 5 ^ l.length) := fun d _ =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (show _ ≤ 1 by omega)) (by rw [mul_one]; exact bd)
    have hs := slot_packSum (16 * 5 ^ l.length) 5 _ sm (p - 3) (by have := h.1; omega)
    rw [h.2.1, mul_one, slot_eq] at hs
    rw [List.length_cons, msk_succ, wnum_cons]
    generalize packSum _ _ _ = Z at hs ⊢
    rw [← ih, lane, lane, ← hs]
    obtain ⟨g, hg⟩ : ∃ g, 5 ^ l.length = wnum l + 1 + g := ⟨5 ^ l.length - wnum l - 1, by omega⟩
    rw [show 16 * 5 ^ l.length = 16 * wnum l + (16 + 16 * g) by rw [hg]; ring, pow_add 2 (16 * wnum l) (16 + 16 * g),
      Nat.mod_mul_right_div_self, pow_add 2 16, show (2 : ℕ) ^ 16 = 65536 by norm_num, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul, ← pow_add]
    congr 3
    generalize p - 3 = q
    rw [show 16 * wnum l + (16 + 16 * g) = 16 * 5 ^ l.length by rw [hg]; ring]; ring

/-! ## The rows of one degree -/

theorem land_low (x k : ℕ) : Nat.land x (Nat.shiftLeft 1 k - 1) = x % 2 ^ k := by
  rw [show Nat.shiftLeft 1 k = 1 * 2 ^ k from Nat.shiftLeft_eq _ _, one_mul]
  exact Nat.and_two_pow_sub_one_eq_mod x _
theorem lets_le {st : ℕ} {ps ds : List ℕ} (F : List.Forall₂ (Lets st) ps ds) : (∀ p ∈ ps, p ≤ 7) ∧ ∀ d ∈ ds, 4 ≤ d ∧ d ≤ 7 := by
  induction F with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨h4, h7, h⟩ := h
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · exact ih.1 q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨h4, h7⟩
      · exact ih.2 q hq

theorem cat_eq (g : ℕ → ℕ) (k n : ℕ) : cat g k n = packSum 50000 n fun j => g (k + 16 * j) % 2 ^ 50000 := by
  induction n with
  | zero => simp [cat]
  | succ n ih =>
    have e : cat g k (n + 1) = cat g k n + Nat.shiftLeft (Nat.land (g (k + 16 * n)) (Nat.shiftLeft 1 50000 - 1)) (50000 * n) := rfl
    rw [e, ih, land_low, show ∀ x k, Nat.shiftLeft x k = x * 2 ^ k from fun x k => Nat.shiftLeft_eq x k]
    simp only [packSum, sum_range_succ]

theorem lane_cat {g : ℕ → ℕ} {k n i : ℕ} (hi : i < 3125 * n) :
    lane (cat g k n) i = g (k + 16 * (i / 3125)) / 256 ^ (2 * (i % 3125)) % 65536 := by
  have hs := slot_packSum 50000 n (fun j => g (k + 16 * j) % 2 ^ 50000) (fun _ _ => Nat.mod_lt _ (by positivity)) (i / 3125) (by omega)
  rw [← cat_eq, slot_eq] at hs
  have hs : _ = g (k + 16 * (i / 3125)) % 2 ^ 50000 := hs
  rw [show 256 ^ (2 * (i % 3125)) = 2 ^ (16 * (i % 3125)) by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; ring]
  generalize g (k + 16 * (i / 3125)) = G at hs ⊢
  generalize cat g k n = Z at hs ⊢
  have m := Nat.mod_lt i (show 0 < 3125 by norm_num)
  have d := Nat.div_add_mod i 3125
  generalize i / 3125 = a at *
  generalize i % 3125 = b at *
  subst d
  obtain ⟨c, hc⟩ : ∃ c, 50000 = 16 * b + (16 + c) := ⟨50000 - 16 * b - 16, by omega⟩
  have cut : ∀ U : ℕ, U % 2 ^ 50000 / 2 ^ (16 * b) % 65536 = U / 2 ^ (16 * b) % 65536 := fun U => by
    rw [show (2 : ℕ) ^ 50000 = 2 ^ (16 * b) * (2 ^ 16 * 2 ^ c) by rw [← pow_add, ← pow_add, ← hc], Nat.mod_mul_right_div_self,
      show (2 : ℕ) ^ 16 = 65536 by norm_num, Nat.mod_mul_right_mod]
  rw [← cut G, ← hs, cut, lane, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

/-! ## One letter -/

theorem places_get {E H A h st : ℕ} : ∀ {n j}, places E H A h st n = true → j < n → cmps E H A (msk (zer j) h) j st = true
  | 0, _, _, h => absurd h (by omega)
  | n + 1, j, h, hj => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact places_get h2 h
    · exact h1

variable {m h st : ℕ} {t : Tr}

theorem adm_zer {pre ps : List ℕ} {j : ℕ} (hpre : ∀ p ∈ pre, p ≤ 7) (hps : ∀ p ∈ ps, p ≤ 7) (e : ps.length = j) :
    Adm (zer j) (pre ++ 0 :: ps) := by
  have all : ∀ k ≤ 4, 31 / 2 ^ k % 2 = 1 := by decide
  have z1 : ∀ n, n ≠ j → zer j n = 31 := fun n hn => by unfold zer; rw [nbeq, decide_eq_false hn]
  have z0 : zer j j = 1 := by unfold zer; rw [nbeq, decide_eq_true rfl]
  have low : ∀ l : List ℕ, (∀ p ∈ l, p ≤ 7) → l.length ≤ j → Adm (zer j) l := by
    intro l; induction l with
    | nil => intro _ _; trivial
    | cons p l ih =>
      intro h le
      simp only [List.length_cons] at le
      have := h p (by simp)
      exact ⟨this, by rw [z1 _ (by omega)]; exact all _ (by omega), ih (fun q hq => h q (by simp [hq])) (by omega)⟩
  induction pre with
  | nil => exact ⟨by norm_num, by rw [e, z0]; rfl, low _ hps e.le⟩
  | cons p l ih =>
    have := hpre p (by simp)
    refine ⟨this, ?_, ih fun q hq => hpre q (by simp [hq])⟩
    show zer j (l ++ 0 :: ps).length / _ % 2 = 1
    rw [z1 _ (by simp; omega)]; exact all _ (by omega)

theorem cmpd_ok {A d j : ℕ} {pre ps : List ℕ}
    (h : cmpd (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) A (msk (zer j) (pre ++ 0 :: ps).length) j d = true)
    (hpre : ∀ p ∈ pre, p ≤ 7) (hps : ∀ p ∈ ps, p ≤ 7) (e : ps.length = j) (hm : 5 ^ (pre ++ 0 :: ps).length ≤ 2 * m) :
    lane A (wnum (pre ++ 0 :: ps)) ≤ lane A (wnum (pre ++ (d + 3) :: ps)) := by
  have a := adm_zer hpre hps e
  have M := lane_msk a
  have := le16_ok h ((wnum_lt a.le).trans_le hm)
  rw [lane_land M, lane_land M, show Nat.mul 16 (Nat.mul d (Nat.pow 5 j)) = 16 * (d * 5 ^ j) from rfl, lane_shift] at this
  refine this.trans_eq (congrArg _ ?_)
  rw [wnum_append, wnum_append, wnum_cons, wnum_cons, List.length_cons, List.length_cons, e, Nat.add_sub_cancel]; ring

/-- the entries of status `st` grow when the unknown letters are filled one after the other -/
theorem fill_word {A : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i = lane A i) (h2m : 5 ^ h ≤ 2 * m)
    (hc : places (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) A h st h = true) {ps ds : List ℕ} (F : List.Forall₂ (Lets st) ps ds) :
    ∀ pre : List ℕ, (∀ p ∈ pre, p ≤ 7) → (pre ++ ps).length = h → f (wnum (pre ++ ps)) ≤ f (wnum (pre ++ ds)) := by
  induction F with
  | nil => intro pre _ _; exact le_rfl
  | @cons p d ps ds hp F ih =>
    intro pre hpre len
    obtain ⟨d4, d7, hp⟩ := hp
    have hps := (lets_le F).1
    have rest := ih (pre ++ [d]) (by intro q hq; rcases List.mem_append.mp hq with h | h; exacts [hpre q h, by simp at h; omega])
      (by simpa using len)
    simp only [List.append_assoc, List.singleton_append] at rest
    refine le_trans ?_ rest
    rcases hp with rfl | ⟨rfl, s4, s7⟩
    · exact le_rfl
    · rw [hf, hf]
      have j := places_get hc (j := ps.length) (by simp at len; omega)
      rw [← len] at j
      obtain ⟨c5, j⟩ := (Bool.and_eq_true _ _).mp j
      obtain ⟨c6, j⟩ := (Bool.and_eq_true _ _).mp j
      obtain ⟨c4, c7⟩ := (Bool.and_eq_true _ _).mp j
      have lm : 5 ^ (pre ++ 0 :: ps).length ≤ 2 * m := by rw [len]; exact h2m
      obtain rfl | rfl | rfl | rfl : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      · refine cmpd_ok (d := 1) (((Bool.or_eq_true _ _).mp c4).resolve_left fun k => ?_) hpre hps rfl lm
        have k := Nat.eq_of_beq_eq_true k
        rcases s4 rfl with rfl | rfl <;> exact absurd k (by decide)
      · exact cmpd_ok (d := 2) c5 hpre hps rfl lm
      · exact cmpd_ok (d := 3) c6 hpre hps rfl lm
      · refine cmpd_ok (d := 4) (((Bool.or_eq_true _ _).mp c7).resolve_left fun k => ?_) hpre hps rfl lm
        have k := Nat.ble_eq.mp k
        have := s7 rfl; omega

theorem ones_div' (m : ℕ) : Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 m)) 1) 4294967295 = packSum 32 m fun _ => 1 := by
  rw [← ones_eq 32 m (by norm_num)]
  show (1 <<< (32 * m) - 1) / 4294967295 = (1 <<< (32 * m) - 1) / mask 32
  rw [mask_eq]; norm_num

theorem tabH_ok {n : ℕ} (hn : 5 ^ h ≤ 3125 * n) (hm : 5 ^ h ≤ 2 * m) (ok : tabH t h n m = true) (hst : st ≤ 3) {ps ds : List ℕ}
    (len : ds.length = h) (F : List.Forall₂ (Lets st) ps ds) : tabVal t st h (wnum ps) ≤ tabVal t 3 h (wnum ds) := by
  have ok : tabH1 t h n m (packSum 32 m fun _ => 1) = true := by
    unfold tabH at ok; rwa [force_eq, ones_div'] at ok
  unfold tabH1 at ok
  have mul1 : ∀ c, Nat.mul (packSum 32 m fun _ => 1) c = packSum 32 m fun _ => c := fun c => by
    show _ * c = _; rw [packSum_const 32 m c, mul_comm]
  rw [force_eq, force_eq, force_eq, force_eq, mul1, mul1] at ok
  have dl := (lets_le F).2
  have val : ∀ st i, i < 5 ^ h → tabVal t st h i = lane (cat t.get (h % 4 + 4 * st) n) i := fun st i hi => by
    rw [lane_cat (hi.trans_le hn)]; rfl
  have s : tabSt t h n st (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) (msk (fun _ => 30) h) (cat t.get (h % 4 + 4 * 3) n) = true := by
    obtain ⟨h0, ok⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨h1, ok⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp ok
    obtain rfl | rfl | rfl | rfl : st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 := by omega
    exacts [h0, h1, h2, h3]
  obtain ⟨s1, s2⟩ := (Bool.and_eq_true _ _).mp s
  have pl : ∀ l : List ℕ, (∀ p ∈ l, p ≤ 7) → l.length = h → wnum l < 5 ^ h := fun l h1 h2 => by rw [← h2]; exact wnum_lt h1
  have hps := (lets_le F).1
  have ld := pl ds (fun p hp => (dl p hp).2) len
  rw [val _ _ (pl ps hps (F.length_eq.trans len)), val _ _ ld]
  refine (fill_word (f := lane (cat t.get (h % 4 + 4 * st) n)) (fun _ => rfl) hm s2 F [] (by simp) (by rw [List.nil_append, F.length_eq, len])).trans ?_
  have ad : ∀ l : List ℕ, (∀ d ∈ l, 4 ≤ d ∧ d ≤ 7) → Adm (fun _ => 30) l := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons p l ih =>
      intro h
      obtain ⟨h4, h7⟩ := h p (by simp)
      refine ⟨h7, ?_, ih fun q hq => h q (by simp [hq])⟩
      show 30 / 2 ^ (p - 3) % 2 = 1
      interval_cases p <;> rfl
  have M := lane_msk (ad ds dl)
  rw [len] at M
  have := le16_ok s1 (ld.trans_le hm)
  rw [lane_land M, lane_land M] at this
  exact this

theorem tabChk_ok (ok : tabChk t = true) : TabOk t := by
  obtain ⟨h4, ok⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨h5, ok⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨h6, h7⟩ := (Bool.and_eq_true _ _).mp ok
  intro st hst ps ds l4 l7 F
  obtain l | l | l | l : ds.length = 4 ∨ ds.length = 5 ∨ ds.length = 6 ∨ ds.length = 7 := by omega
  all_goals rw [l]
  · exact tabH_ok (by norm_num) (by norm_num) h4 hst l F
  · exact tabH_ok (by norm_num) (by norm_num) h5 hst l F
  · exact tabH_ok (by norm_num) (by norm_num) h6 hst l F
  · exact tabH_ok (by norm_num) (by norm_num) h7 hst l F

end T21.Gen
