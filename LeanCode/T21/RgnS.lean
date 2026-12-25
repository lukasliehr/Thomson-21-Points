import T21.RgnK
import T21.ClassLamL

/-! # The lists of tested classes are sound for the regions -/
namespace T21.Ref.Lam
open T21.Ref.Cell

theorem rnd88 (a : ℕ) : Nat.shiftRight (Nat.shiftLeft (Nat.shiftRight a 88) 88) 88 = Nat.shiftRight a 88 := by
  change ((a >>> 88) <<< 88) >>> 88 = a >>> 88
  rw [Nat.shiftLeft_shiftRight]

theorem clsK_rnd (V : TV) (c s1 s2 E t a b : ℕ) :
    clsK V c s1 s2 E t (Nat.shiftLeft (Nat.shiftRight a 88) 88) (Nat.shiftLeft (Nat.shiftRight b 88) 88) = clsK V c s1 s2 E t a b := by
  unfold clsK; rw [rnd88, rnd88]

theorem mem_all {V : TV} {c s1 s2 E t a b : ℕ} : ∀ {L : List Cl}, allR V L = true → memK L c s1 s2 E t a b = true →
    clsK V c s1 s2 E t (Nat.shiftLeft a 88) (Nat.shiftLeft b 88) = true
  | [], _, g => by simp [memK] at g
  | x :: L, h, g => by
    have h : (clsK V x.c x.s1 x.s2 x.E x.t (Nat.shiftLeft x.a 88) (Nat.shiftLeft x.b 88) && allR V L) = true := h
    rw [Bool.and_eq_true] at h
    rw [memK, Bool.or_eq_true] at g
    rcases g with g | g
    · simp only [Bool.and_eq_true] at g
      obtain ⟨g1, ⟨⟨⟨⟨g2, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := g
      have := h.1
      rwa [Nat.eq_of_beq_eq_true g1, Nat.eq_of_beq_eq_true g2, Nat.eq_of_beq_eq_true g3, Nat.eq_of_beq_eq_true g4, Nat.eq_of_beq_eq_true g5, Nat.eq_of_beq_eq_true g6, Nat.eq_of_beq_eq_true g7] at this
    · exact mem_all h.2 g

theorem any_all {V : TV} {c s1 s2 E t a b : ℕ} : ∀ {M : List (List Cl)}, (∀ L ∈ M, allR V L = true) → anyK M c s1 s2 E t a b = true →
    clsK V c s1 s2 E t (Nat.shiftLeft a 88) (Nat.shiftLeft b 88) = true
  | [], _, g => by simp [anyK] at g
  | L :: M, h, g => by
    rw [anyK, Bool.or_eq_true] at g
    rcases g with g | g
    · exact mem_all (h L List.mem_cons_self) g
    · exact any_all (fun L hL => h L (List.mem_cons_of_mem _ hL)) g

/-- **Lists of tested classes serve as a test.** -/
theorem lstK_ok {V : TV} (hV : ClsOk (clsK V)) {M : List (List Cl)} (h : ∀ L ∈ M, allR V L = true) : ClsOk (lstK M) := by
  intro c s1 s2 E t a b g
  have g : anyK M c s1 s2 E t (Nat.shiftRight a 88) (Nat.shiftRight b 88) = true := by simpa only [lstK, T21.Pd.frcN_eq] using g
  have := any_all h g
  rw [clsK_rnd] at this
  exact hV _ _ _ _ _ _ _ this
end T21.Ref.Lam
