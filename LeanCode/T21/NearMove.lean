import T21.NearCov
import T21.NearKer4

/-! # Pieces moved by automorphisms of the hull -/
noncomputable section
namespace T21.Near
open T21.One T21.One.K CaseGeometry T21.Cov T21.Cov.K T21.Near.K

theorem au_edge {r : ℕ} {R : RW} (ok : Ok r R) {m : Au} (h : auK R m = true) : ∃ g : Equiv.Perm Label, (∀ i j : Label, ad R (g i) (g j) = ad R i j) ∧
    (∀ a b : ℕ, a < 21 → gg m a = b → lb27 b = g (lb27 a)) ∧ ∀ {s : ℕ → ℕ} {Y : Config} {σ : Equiv.Perm Label}, ∀ k < 57,
      Cell (s (ge m k)) Y (σ (lb27 (R.es.getD (ge m k) e00).y)) (σ (lb27 (R.es.getD (ge m k) e00).z)) →
      Cell (s (ge m k)) Y (σ (g (lb27 (R.es.getD k e00).y))) (σ (g (lb27 (R.es.getD k e00).z))) := by
  obtain ⟨g, gv, ga⟩ := au_perm h
  have lb : ∀ a b : ℕ, a < 21 → gg m a = b → lb27 b = g (lb27 a) := by
    intro a b ha e
    have l := (g (lb27 a)).isLt
    have v := gv (lb27 a)
    rw [val_lb27 ha, e] at v
    rw [v] at l
    exact Fin.ext (by rw [val_lb27 l, v])
  refine ⟨g, ga, lb, fun {s Y σ} k hk cc => ?_⟩
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨-, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨-, t2⟩ := Bool.and_eq_true_iff.mp (allN_all h3 k hk)
  obtain ⟨by', bz, _⟩ := ok.es k hk
  have by' := by'.trans bz
  rcases Bool.or_eq_true_iff.mp t2 with t2 | t2
  · obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp t2
    rw [lb _ _ by' (Nat.eq_of_beq_eq_true e1), lb _ _ bz (Nat.eq_of_beq_eq_true e2)] at cc
    exact cc
  · obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp t2
    rw [lb _ _ by' (Nat.eq_of_beq_eq_true e1), lb _ _ bz (Nat.eq_of_beq_eq_true e2)] at cc
    exact cc.symm

theorem mvL_sum {m : Au} {g : Equiv.Perm Label} (lb : ∀ a b : ℕ, a < 21 → gg m a = b → lb27 b = g (lb27 a)) {Y : Config} {σ : Equiv.Perm Label} :
    ∀ {P Q : List Pa}, mvL m P Q = true → (∀ q ∈ Q, q.i < 21 ∧ q.j < q.i) ∧
      (Q.map fun q => pv q (product Y (σ (lb27 q.j)) (σ (lb27 q.i)))).sum = (P.map fun q => pv q (product Y (σ (g (lb27 q.j))) (σ (g (lb27 q.i))))).sum
  | [], [], _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | p :: P, q :: Q, h => by
    simp only [mvL, mvP, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨a, b⟩, c, d⟩, e⟩, ⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩, h⟩ := h
    obtain ⟨V, S⟩ := mvL_sum lb h
    have a := Nat.blt_eq.mp a; have b := Nat.blt_eq.mp b; have c := Nat.blt_eq.mp c; have d := Nat.blt_eq.mp d
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, a⟩
      · exact V x hx
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, S]
      have e' : product Y (σ (lb27 q.j)) (σ (lb27 q.i)) = product Y (σ (g (lb27 p.j))) (σ (g (lb27 p.i))) := by
        rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [lb _ _ d (Nat.eq_of_beq_eq_true e1), lb _ _ (c.trans d) (Nat.eq_of_beq_eq_true e2)]
        · rw [lb _ _ d (Nat.eq_of_beq_eq_true e1), lb _ _ (c.trans d) (Nat.eq_of_beq_eq_true e2)]; exact real_inner_comm ..
      have e2 : pv q = pv p := by
        funext t
        simp only [pv, Nat.eq_of_beq_eq_true a0, Nat.eq_of_beq_eq_true b0, Nat.eq_of_beq_eq_true a1, Nat.eq_of_beq_eq_true b1, Nat.eq_of_beq_eq_true a2, Nat.eq_of_beq_eq_true b2]
      rw [e', e2]
  | [], _ :: _, h => by simp [mvL] at h
  | _ :: _, [], h => by simp [mvL] at h

theorem mvC_mem {m : Au} : ∀ {C D : List Cnd}, mvC m C D = true → ∀ d ∈ D, ∃ c ∈ C, mvL m c.ps d.ps = true ∧ d.g = c.g ∧ d.g' = c.g'
  | [], [], _, d, hd => absurd hd List.not_mem_nil
  | c :: C, d :: D, h, x, hx => by
    simp only [mvC, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨c, List.mem_cons_self .., h.1.1, Nat.eq_of_beq_eq_true h.1.2.1, Nat.eq_of_beq_eq_true h.1.2.2⟩
    · obtain ⟨c', a, b⟩ := mvC_mem h.2 x hx; exact ⟨c', List.mem_cons_of_mem _ a, b⟩
  | [], _ :: _, h, _, _ => by simp [mvC] at h
  | _ :: _, [], h, _, _ => by simp [mvC] at h

theorem mvK_sound {r : ℕ} {R : RW} (ok : Ok r R) {m : Au} (hm : auK R m = true) {P Q : NP} (hP : NearP R P) (h : mvK m P Q = true) :
    NearP R Q ∧ ∀ c ∈ Q.cs, ∀ q ∈ c.ps, q.i < 21 ∧ q.j < q.i := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨g, ga, lb, C⟩ := au_edge ok hm
  constructor
  · intro Y hY A σ fit cl d hd
    obtain ⟨c, hc, a, e1, e2⟩ := mvC_mem h2 d hd
    have gl : ∀ k < 57, ge m k < 57 := fun k hk => by
      obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp hm
      obtain ⟨-, h3⟩ := Bool.and_eq_true_iff.mp h
      exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (allN_all h3 k hk)).1
    have := hP Y hY A (g.trans σ) (fit_auto fit ga) (fun k hk => by
      have t := Nat.eq_of_beq_eq_true (allN_sound h1 k hk)
      have := C (s := sta Q.st) (Y := Y) (σ := σ) k hk (cl _ (gl k hk))
      rw [t] at this; exact this) c hc
    rw [(mvL_sum lb a).2, e1, e2]; exact this
  · intro d hd
    obtain ⟨c, -, a, -⟩ := mvC_mem h2 d hd
    exact (mvL_sum (Y := fun _ => 0) (σ := Equiv.refl _) lb a).1

/-- **The moved pieces of a list.** -/
theorem PcOK.move {r : ℕ} {R : RW} (ok : Ok r R) {M : List Au} (hM : ∀ m ∈ M, auK R m = true) {L : List NP} (hL : PcOK R L) :
    ∀ {I : List (ℕ × ℕ)} {Qs : List NP}, mvsK L M I Qs = true → PcOK R Qs
  | [], [], _ => fun _ h => absurd h List.not_mem_nil
  | a :: I, Q :: Qs, h => by
    simp only [mvsK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨p1, p2⟩, h⟩, t⟩ := h
    have p1 := Nat.blt_eq.mp p1; have p2 := Nat.blt_eq.mp p2
    rw [List.getD_eq_getElem _ _ p1, List.getD_eq_getElem _ _ p2] at h
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact mvK_sound ok (hM _ (List.getElem_mem p2)) (hL _ (List.getElem_mem p1)).1 h
    · exact PcOK.move ok hM hL t X hX
  | [], _ :: _, h => by simp [mvsK] at h
  | _ :: _, [], h => by simp [mvsK] at h
end T21.Near
#print axioms T21.Near.PcOK.move
