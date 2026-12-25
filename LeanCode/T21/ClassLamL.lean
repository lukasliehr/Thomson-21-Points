import T21.ClassLamLK
import T21.CellRegS

/-! # Lists of tested classes: soundness of the search -/
namespace T21.Ref.Lam
open T21.Ref.Cell

theorem memK_ok {V : TV} (hV : ClsOk (clsK V)) : ∀ {L : List Cl}, allK V L = true → ClsOk (memK L)
  | [], _ => by intro c s1 s2 E t a b h; simp [memK] at h
  | x :: L, h => by
    rw [allK, Bool.and_eq_true] at h
    intro c s1 s2 E t a b g
    rw [memK, Bool.or_eq_true] at g
    rcases g with g | g
    · simp only [Bool.and_eq_true] at g
      obtain ⟨g1, ⟨⟨⟨⟨g2, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := g
      have := hV _ _ _ _ _ _ _ h.1
      rwa [Nat.eq_of_beq_eq_true g1, Nat.eq_of_beq_eq_true g2, Nat.eq_of_beq_eq_true g3, Nat.eq_of_beq_eq_true g4, Nat.eq_of_beq_eq_true g5, Nat.eq_of_beq_eq_true g6, Nat.eq_of_beq_eq_true g7] at this
    · exact memK_ok hV h.2 c s1 s2 E t a b g
theorem anyK_ok : ∀ {M : List (List Cl)}, (∀ L ∈ M, ClsOk (memK L)) → ClsOk (anyK M)
  | [], _ => by intro c s1 s2 E t a b h; simp [anyK] at h
  | L :: M, h => by
    intro c s1 s2 E t a b g
    rw [anyK, Bool.or_eq_true] at g
    rcases g with g | g
    · exact h L List.mem_cons_self c s1 s2 E t a b g
    · exact anyK_ok (fun L hL => h L (List.mem_cons_of_mem _ hL)) c s1 s2 E t a b g
end T21.Ref.Lam
