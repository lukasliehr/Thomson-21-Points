import T21.GenWRoot

/-! # A search with a coarser unit than the certificate

The table `C0` of the search is in units of `q` units of the certificate table `CK`, rounded down. The slacks of the search are the slacks of the
certificate divided by `q`, rounded down. -/

noncomputable section
namespace T21.GenW
open T21.Gen CAP
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry
open scoped Classical


theorem scale_word {q : ℕ} {C0 CK : Gen.Cls} (h : scaleOK q C0 CK = true) {l : List ℕ} (h4 : 4 ≤ l.length) (h7 : l.length ≤ 7) (hl : ∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) :
    CK.B < tabVal CK.t 3 l.length (wnum l) ∨ q * tabVal C0.t 3 l.length (wnum l) ≤ tabVal CK.t 3 l.length (wnum l) := by
  obtain ⟨-, h⟩ := and_iff.mp h
  obtain ⟨-, h⟩ := and_iff.mp h
  obtain ⟨w4, h⟩ := and_iff.mp h
  obtain ⟨w5, h⟩ := and_iff.mp h
  obtain ⟨w6, w7⟩ := and_iff.mp h
  have key : ∀ h, l.length = h → walk (scaleW q C0 CK (192 + 8 * h)) h 0 0 = true → scaleW q C0 CK (192 + 8 * l.length) (wnum l) (0 + l.count 7) = true := by
    rintro h rfl k
    exact walk_ok l 0 0 hl k
  have k : scaleW q C0 CK (192 + 8 * l.length) (wnum l) (0 + l.count 7) = true := by
    obtain e | e | e | e : l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 := by omega
    exacts [key 4 e w4, key 5 e w5, key 6 e w6, key 7 e w7]
  unfold scaleW at k
  rw [force_eq, show Nat.mul 8 (wnum l) = 8 * wnum l from rfl, ent3_eq _ h4 h7, ent3_eq _ h4 h7, Bool.or_eq_true] at k
  exact k.imp Nat.ble_eq.mp Nat.ble_eq.mp

theorem scale_input {T : Atlas} {s : Label → ℕ} {q : ℕ} {C0 CK : Gen.Cls} {N : List ℕ} (h : scaleOK q C0 CK = true) (I : Input T s CK N) :
    Input T (fun v => s v / q) C0 N := by
  have q0 : 1 ≤ q := Nat.le_of_ble_eq_true (and_iff.mp h).1
  have hB : CK.B < q * (C0.B + 1) := Nat.ble_eq.mp (and_iff.mp (and_iff.mp h).2).1
  have X := I.ctx
  have key : ∀ v (l : List ℕ), l.length = deg T v → (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → CK.sl (deg T v) l ≤ s v → C0.sl (deg T v) l ≤ s v / q := by
    intro v l len hl le
    have k := scale_word h (l := l) (by rw [len]; exact (X.reg v).1) (by rw [len]; exact (X.reg v).2) hl
    rw [len] at k
    unfold Gen.Cls.sl at le ⊢
    have := (single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans I.sum
    rcases k with k | k
    · omega
    · rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]; exact k.trans le
  refine ⟨I.sphere, I.pure, I.conn, I.reg, I.num, ?_, fun v u e => ?_, fun v u e => ?_⟩
  rotate_left
  · rw [← I.cap.deg]
    exact key v _ (word_length I.cap v u) (word_deg X I.cap v u) (by rw [I.cap.deg]; exact I.fw v u e)
  · rw [← I.cap.deg]
    exact key v _ (by rw [List.length_reverse]; exact word_length I.cap v u) (fun p hp => word_deg X I.cap v u p (List.mem_reverse.mp hp)) (by rw [I.cap.deg]; exact I.bw v u e)
  have a : q * ∑ v, s v / q ≤ ∑ v, s v := by rw [mul_sum]; exact sum_le_sum fun v _ => Nat.mul_div_le _ _
  have b := (a.trans I.sum).trans_lt hB
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left b)

/-- **A searched class**: the certificate gives the table `CK`, the search uses `C0`. -/
theorem search_scaled (h07 : Known) {H : ℕ → ℕ → Bool} {HH nH n5 n6 a b q : ℕ} {n K : ℕ → ℕ} {C : T21.Cls.CD} {O : List ℕ} {C0 CK : Gen.Cls} {D : List Gen.Cls}
    (h : SearchV D (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) C0 [a, n5, n6, b]) (good : goodHulls HH nH 0 = true)
    (S : Slack C O n K a b CK.B CK.t) (sc : scaleOK q C0 CK = true) (e1 : n5 = n 1) (e2 : n6 = n 2) (no : None9 H)
    (val : ∀ E ∈ D, ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b → Valid A.atlas E) :
    Among HH nH a b := fun Y hY A h7 ha hb => by
  subst e1 e2
  exact flip2 _ _ (scale_input sc (S.input h07 hY A h7 ha hb)) h good (fun E hE => val E hE Y hY A h7 ha hb) (no Y hY A (fun v => (h7 v).trans (by norm_num)))
end T21.GenW
#print axioms T21.GenW.search_scaled
