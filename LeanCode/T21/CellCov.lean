import T21.CellCovK
import T21.Lib
namespace T21.Ref.Cell.K
def InBox (lo hi : Ends) (y : Fin 3 → ℝ) : Prop :=
 ∀ i, (lo i : ℝ) ≤ y i + 2^47 ∧ y i + 2^47 ≤ hi i

private theorem subBox_correct {lo hi l} (hc : subBox lo hi l = true) :
    ∀ i, lanes l.1 i ≤ lo i ∧ hi i ≤ lanes l.2 i := by
 simp only [subBox, Bool.and_eq_true, Nat.ble_eq] at hc
 intro i
 fin_cases i <;> tauto

private theorem covAux_sound {L : List BoxPair} (t : CovTree) {lo hi y}
    (hc : covAux L t lo hi = true) (hy : InBox lo hi y) :
    ∃ l ∈ L, InBox (lanes l.1) (lanes l.2) y := by
 induction t generalizing lo hi with
 | tip i =>
   simp only [covAux] at hc
   split at hc
   next l he =>
     refine ⟨l, List.mem_of_getElem? he, fun j => ?_⟩
     obtain ⟨a,b⟩ := subBox_correct hc j
     exact ⟨(Nat.cast_le.mpr a).trans (hy j).1, (hy j).2.trans (Nat.cast_le.mpr b)⟩
   next => contradiction
 | cut a m u v ih jh =>
   change (covAux L u lo (upd hi a m) && covAux L v (upd lo a m) hi) = true at hc
   obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
   by_cases h : y a + 2^47 ≤ m
   · apply ih hu
     intro i
     by_cases e : i = a
     · subst i; exact ⟨(hy a).1, by simpa [upd] using h⟩
     · simpa [upd,e] using hy i
   · apply jh hv
     intro i
     by_cases e : i = a
     · subst i; exact ⟨by simpa [upd] using (le_of_not_ge h), (hy a).2⟩
     · simpa [upd,e] using hy i

theorem cover_sound {L : List BoxPair} {lo hi t} (hc : covK lo hi L t = true)
    {y : Fin 3 → ℝ} (hy : InBox (lanes lo) (lanes hi) y) :
    ∃ l ∈ L, InBox (lanes l.1) (lanes l.2) y :=
 covAux_sound t hc hy
#print axioms cover_sound
end T21.Ref.Cell.K
namespace T21.Ref.Cell.K
theorem covData_sound (t : CovData) {lo hi y} (hc : covDataK t lo hi = true) (hy : InBox lo hi y) :
    ∃ l ∈ t.leaves, InBox (lanes l.1) (lanes l.2) y := by
 induction t generalizing lo hi with
 | tip l =>
   refine ⟨l,by simp [CovData.leaves],fun j => ?_⟩
   obtain ⟨a,b⟩ := subBox_correct hc j
   exact ⟨(Nat.cast_le.mpr a).trans (hy j).1, (hy j).2.trans (Nat.cast_le.mpr b)⟩
 | cut a m u v ih jh =>
   change (covDataK u lo (upd hi a m) && covDataK v (upd lo a m) hi) = true at hc
   obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
   by_cases h : y a + 2^47 ≤ m
   · obtain ⟨l,hl,hy'⟩ := ih hu (show InBox lo (upd hi a m) y by
       intro i; by_cases e : i=a
       · subst i; exact ⟨(hy a).1,by simpa [upd] using h⟩
       · simpa [upd,e] using hy i)
     exact ⟨l,List.mem_append_left _ hl,hy'⟩
   · obtain ⟨l,hl,hy'⟩ := jh hv (show InBox (upd lo a m) hi y by
       intro i; by_cases e : i=a
       · subst i; exact ⟨by simpa [upd] using (le_of_not_ge h),(hy a).2⟩
       · simpa [upd,e] using hy i)
     exact ⟨l,List.mem_append_right _ hl,hy'⟩
#print axioms covData_sound
end T21.Ref.Cell.K
