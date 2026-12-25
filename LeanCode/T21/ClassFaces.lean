import T21.ClassFace
import T21.ClassStar

/-! # Meaning of the lists of faces of a class certificate -/
noncomputable section
namespace T21.Cls
open T21.Face.K (Fa)

/-! ### The lists -/
def fS (T : CT) (f : ℕ) : Fa := faS T (c0 f) (c1 f) (c2 f)
def fL (T : CT) (f : ℕ) : List Fa := [faL T (c0 f) (c1 f) (c2 f), faL T (c1 f) (c2 f) (c0 f), faL T (c2 f) (c0 f) (c1 f)]

theorem all3_eq (T : CT) (f : ℕ) (g) : all3 T f g = g (wt T.d (c0 f)) (wt T.d (c1 f)) (wt T.d (c2 f)) (vx T.X (c0 f)) (vx T.X (c1 f)) (vx T.X (c2 f))
    (ch T.M (adr (c0 f) (c2 f) (c1 f))) (ch T.M (adr (c1 f) (c0 f) (c2 f))) (ch T.M (adr (c2 f) (c1 f) (c0 f))) := rfl

theorem mkS_eq (T : CT) : ∀ (l : List ℕ) (k : List Fa → Bool), mkS T l k = k (l.map (fS T))
  | [], _ => rfl
  | f :: l, k => (mkS_eq T l fun L => k (fS T f :: L) :)
theorem mkL_eq (T : CT) : ∀ (l : List ℕ) (k : List Fa → Bool), mkL T l k = k (l.flatMap (fL T))
  | [], _ => rfl
  | f :: l, k => (mkL_eq T l fun L => k (fL T f ++ L) :)

/-! ### Completeness -/
theorem pop_sound {c : ℕ} {L : List ℕ} {k : List ℕ → Bool} (h : pop c L k = true) : ∃ L', L = c :: L' ∧ k L' = true := by
  match L, h with
  | [], h => cases h
  | x :: t, h =>
    have h : Bool.rec false (k t) (Nat.beq x c) = true := h
    cases e : Nat.beq x c
    · rw [e] at h; cases h
    · rw [e] at h; exact ⟨t, by rw [Nat.eq_of_beq_eq_true e], h⟩

theorem loop3_sound {A q0 q1 : ℕ} : ∀ {Q L : List ℕ} {k : List ℕ → Bool}, loop3 A q0 q1 Q L k = true →
    ∃ L', L' <:+ L ∧ k L' = true ∧ ∀ q2 ∈ Q, use A q0 q1 q2 = true → code q0 q1 q2 ∈ L
  | [], L, k, h => ⟨L, List.suffix_rfl, h, by simp⟩
  | q :: Q, L, k, h => by
    have h : Bool.rec (loop3 A q0 q1 Q L k) (pop (code q0 q1 q) L fun L' => loop3 A q0 q1 Q L' k) (use A q0 q1 q) = true := h
    cases e : use A q0 q1 q
    · rw [e] at h; replace h : loop3 A q0 q1 Q L k = true := h
      obtain ⟨L', s, hk, H⟩ := loop3_sound (Q := Q) h
      refine ⟨L', s, hk, fun q2 m u => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · rw [e] at u; cases u
      · exact H q2 m u
    · rw [e] at h; replace h : pop (code q0 q1 q) L (fun L' => loop3 A q0 q1 Q L' k) = true := h
      obtain ⟨L1, e1, h1⟩ := pop_sound h
      subst e1
      obtain ⟨L', s, hk, H⟩ := loop3_sound (Q := Q) h1
      refine ⟨L', s.trans (List.suffix_cons _ _), hk, fun q2 m u => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (H q2 m u)

theorem loop2_sound {A q0 : ℕ} : ∀ {Q L : List ℕ} {k : List ℕ → Bool}, Q.Pairwise (· < ·) → loop2 A q0 Q L k = true →
    ∃ L', L' <:+ L ∧ k L' = true ∧ ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≤ q2 → use A q0 q1 q2 = true → code q0 q1 q2 ∈ L
  | [], L, k, _, h => ⟨L, List.suffix_rfl, h, by simp⟩
  | q :: Q, L, k, p, h => by
    have h : loop3 A q0 q (q :: Q) L (fun L' => loop2 A q0 Q L' k) = true := h
    obtain ⟨L1, s1, h, H1⟩ := loop3_sound h
    obtain ⟨L', s, hk, H⟩ := loop2_sound (List.pairwise_cons.mp p).2 h
    refine ⟨L', s.trans s1, hk, fun q1 m1 q2 m2 le u => ?_⟩
    rcases List.mem_cons.mp m1 with e1 | n1
    · subst e1; exact H1 q2 m2 u
    · rcases List.mem_cons.mp m2 with e2 | n2
      · exact absurd ((List.pairwise_cons.mp p).1 q1 n1) (not_lt.mpr (e2 ▸ le))
      · exact s1.subset (H q1 n1 q2 n2 le u)

theorem loop1_sound {A : ℕ} : ∀ {Q L : List ℕ} {k : List ℕ → Bool}, Q.Pairwise (· < ·) → loop1 A Q L k = true →
    ∀ q0 ∈ Q, ∀ q1 ∈ Q, ∀ q2 ∈ Q, q0 ≤ q1 → q1 ≤ q2 → use A q0 q1 q2 = true → code q0 q1 q2 ∈ L
  | [], L, k, _, h => by simp
  | q :: Q, L, k, p, h => by
    have h : loop2 A q (q :: Q) L (fun L' => loop1 A Q L' k) = true := h
    obtain ⟨L1, s1, h, H1⟩ := loop2_sound p h
    have H := loop1_sound (List.pairwise_cons.mp p).2 h
    have lt := (List.pairwise_cons.mp p).1
    intro q0 m0 q1 m1 q2 m2 l1 l2 u
    rcases List.mem_cons.mp m0 with e0 | n0
    · subst e0; exact H1 q1 m1 q2 m2 l2 u
    · rcases List.mem_cons.mp m1 with e1 | n1
      · exact absurd (lt q0 n0) (not_lt.mpr (e1 ▸ l1))
      · rcases List.mem_cons.mp m2 with e2 | n2
        · exact absurd (lt q1 n1) (not_lt.mpr (e2 ▸ l2))
        · exact s1.subset (H q0 n0 q1 n1 q2 n2 l1 l2 u)

theorem code_c {q0 q1 q2 : ℕ} (h0 : q0 < 4096) (h1 : q1 < 4096) : c0 (code q0 q1 q2) = q0 ∧ c1 (code q0 q1 q2) = q1 ∧ c2 (code q0 q1 q2) = q2 := by
  have e : code q0 q1 q2 = q0 + (4096 * q1 + 16777216 * q2) := rfl
  have l (x : ℕ) : x &&& 4095 = x % 4096 := by rw [show (4095 : ℕ) = 2 ^ 12 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, ?_, ?_⟩
  · show _ &&& 4095 = _; rw [l, e]; omega
  · show (_ >>> 12) &&& 4095 = _; rw [l, e, Nat.shiftRight_eq_div_pow]; omega
  · show _ >>> 24 = _; rw [e, Nat.shiftRight_eq_div_pow]; omega

end T21.Cls
