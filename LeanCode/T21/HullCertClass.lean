import T21.HullCertUse9
import T21.HullCertPFree

/-! # From lists of hulls to a class

A search without a table gives `Among HH nH a b`: the hull of a minimizer of the class is one of the hulls `0 .. nH - 1` of `HH`. Here the numbers of this list are
excluded in groups, each group by its own kernel checks: with a table of nine labels (`Gen.None9.list`), with priced certificates (`HC1.no_hulls`, `HC1.hull_tree`),
by a 3-cycle that is not a face (`cyc_list`). `Among.lists` joins the groups. No table is needed for the search, so a new table does not change the search. -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry T21.Gen
open T21.Cls hiding byt lab1 byt_lt force_eq

/-! ### A table of nine labels and a list of hulls -/
/-- the test `H` for the hull `k` of the list `HH` with the data `i` of the list `DD` (912 bits each) -/
def hullT (H : ℕ → ℕ → Bool) (HH DD i k : ℕ) : Bool := T21.Cls.force (block 912 HH k) fun F => T21.Cls.force (block 912 DD i) fun D => H F D
/-- **The hulls with the numbers `l` of the list `HH` are impossible.** -/
theorem _root_.T21.Gen.None9.list {H : ℕ → ℕ → Bool} (no : None9 H) {HH nH DD i : ℕ} {l : List ℕ} (good : goodHulls HH nH 0 = true) (lt : (l.all fun k => Nat.blt k nH) = true)
    (h : allL (hullT H HH DD) l i = true) : ∀ k ∈ l, NoHull (hullAt HH k) := by
  intro k hk
  obtain ⟨j, e⟩ := allL_ex h k hk
  unfold hullT at e
  rw [T21.Cls.force_eq, T21.Cls.force_eq, block_hullAt] at e
  exact no.noHull e (goodHulls_ok good k (Nat.zero_le _) (by have := Nat.blt_eq.mp (List.all_eq_true.mp lt k hk); omega))

/-- the hulls `a, …, a + n - 1` with a bit in the mask `G` pass the test `H`; `DD`: data (912 bits each), the first for the hull `o` -/
def nineG (H : ℕ → ℕ → Bool) (HH DD G o n a : ℕ) : Bool := allN (fun k => Bool.rec true (hullT H HH DD (k - o) k) (bitN G k)) n a
/-- **The hulls of the mask `G` are impossible** (between `a` and `a + n`). -/
theorem _root_.T21.Gen.None9.mask {H : ℕ → ℕ → Bool} (no : None9 H) {HH nH DD G o n a : ℕ} (good : goodHulls HH nH 0 = true) (le : a + n ≤ nH)
    (h : nineG H HH DD G o n a = true) : ∀ k, a ≤ k → k < a + n → G.testBit k = true → NoHull (hullAt HH k) := by
  intro k h1 h2 hk
  have e := allN_ex h k h1 h2
  simp only [bitN_eq, hk] at e
  unfold hullT at e
  rw [T21.Cls.force_eq, T21.Cls.force_eq, block_hullAt] at e
  exact no.noHull e (goodHulls_ok good k (Nat.zero_le _) (by omega))

/-! ### 3-cycles -/
/-- The darts `y1, y2, y3` of `F` are a cycle `a b c`, the dart `y4` is `b a`, and `c` is neither the third vertex at `y1` nor at `y4`. -/
def cyc3 (F y1 y2 y3 y4 : ℕ) : Bool :=
  Nat.blt y1 114 && (Nat.blt y2 114 && (Nat.blt y3 114 && (Nat.blt y4 114 && (Nat.beq (fv F (nx y1)) (fv F y2) && (Nat.beq (fv F (nx y2)) (fv F y3) &&
    (Nat.beq (fv F (nx y3)) (fv F y1) && (Nat.beq (fv F y4) (fv F y2) && (Nat.beq (fv F (nx y4)) (fv F y1) &&
      (!Nat.beq (fv F (nx (nx y1))) (fv F y3) && !Nat.beq (fv F (nx (nx y4))) (fv F y3))))))))))

/-- every 3-cycle of the hull of a minimizer is a face -/
theorem noHull_cyc (h07 : Known) {F y1 y2 y3 y4 : ℕ} (g : darts 38 F 0 = true) (h : cyc3 F y1 y2 y3 y4 = true) : NoHull F := by
  have D := darts_of g
  unfold cyc3 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq_true_eq] at h
  obtain ⟨l1, l2, l3, l4, e1, e2, e3, e4, e5, n1, n2⟩ := h
  have e1 := Nat.eq_of_beq_eq_true e1; have e2 := Nat.eq_of_beq_eq_true e2; have e3 := Nat.eq_of_beq_eq_true e3
  have e4 := Nat.eq_of_beq_eq_true e4; have e5 := Nat.eq_of_beq_eq_true e5
  have n1 : fv F (nx (nx y1)) ≠ fv F y3 := Nat.ne_of_beq_eq_false n1
  have n2 : fv F (nx (nx y4)) ≠ fv F y3 := Nat.ne_of_beq_eq_false n2
  intro Y hY A _ fit
  have key : ∀ T : Atlas, (T = A.atlas ∨ T = flip A.atlas) → ¬ Fit T F := by
    rintro T hT ⟨φ, inj, tri⟩
    have L := lay_of inj tri
    obtain ⟨R, -, -⟩ := tri_facts h07 hY A hT
    have t1 := L.tri y1 l1; have t2 := L.tri y2 l2; have t3 := L.tri y3 l3; have t4 := L.tri y4 l4
    have B (y : ℕ) (hy : y < 114) := D.1 y hy
    have ne {y z : ℕ} (hy : y < 114) (hz : z < 114) (n : fv F y ≠ fv F z) : φ (fv F y) ≠ φ (fv F z) := fun e =>
      n (L.inj _ _ (B y hy).1 (B y hy).2.1 (B z hz).1 (B z hz).2.1 e)
    have d1 := ne (nx_lt (nx_lt l1)) l3 n1
    have d2 := ne (nx_lt (nx_lt l4)) l3 n2
    rw [e1] at t1; rw [e2] at t2; rw [e3] at t3; rw [e4, e5] at t4
    rcases R.clique _ _ _ t1.a.edge t2.a.edge t3.a.edge with t | t
    · exact d1 (t1.a.next.symm.trans t.a.next)
    · exact d2 (t4.a.next.symm.trans t.rot.a.next)
  exact fit.elim (key _ (.inl rfl)) (key _ (.inr rfl))

/-- hulls `(k, y1, y2, y3, y4)` with a 3-cycle that is not a face -/
theorem cyc_list (h07 : Known) {HH nH : ℕ} {l : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (good : goodHulls HH nH 0 = true)
    (h : (l.all fun p => Nat.blt p.1 nH && cyc3 (hullAt HH p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) = true) : ∀ k ∈ l.map Prod.fst, NoHull (hullAt HH k) := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h p hp)
  exact noHull_cyc h07 (goodHulls_ok good p.1 (Nat.zero_le _) (by have := Nat.blt_eq.mp a; omega)) b

/-! ### A class -/
/-- **The class is finished** when every number below `nH` is in the list `l`, and every hull of `l` is a row or impossible. -/
theorem _root_.T21.Gen.Among.lists (h07 : Known) {FL : List ℕ} {HH nH a b : ℕ} (h : Among HH nH a b) {l : List ℕ} (c : covers nH l = true)
    (each : ∀ k ∈ l, (∃ r ∈ FL, ∃ m, rowChk (hullAt HH k) r m = true) ∨ NoHull (hullAt HH k)) : Done FL fun x y => x = a ∧ y = b :=
  h.done h07 fun k hk => (coversA_ok c k hk).elim (fun e => absurd e (by simp)) (each k)
/-- **The class is finished** when every number below `nH` has a bit in `G` or is in the list `l`; the hulls of `G` are impossible, those of `l` are rows or impossible. -/
theorem _root_.T21.Gen.Among.split (h07 : Known) {FL : List ℕ} {HH nH a b : ℕ} (h : Among HH nH a b) {l : List ℕ} {G : ℕ} (c : coversA nH l G = true)
    (nine : ∀ k < nH, G.testBit k = true → NoHull (hullAt HH k))
    (each : ∀ k ∈ l, (∃ r ∈ FL, ∃ m, rowChk (hullAt HH k) r m = true) ∨ NoHull (hullAt HH k)) : Done FL fun x y => x = a ∧ y = b :=
  h.done h07 fun k hk => (coversA_ok c k hk).elim (fun e => .inr (nine k hk e)) (each k)
theorem or_app {FL : List ℕ} {HH : ℕ} {l l' : List ℕ} (h : ∀ k ∈ l, (∃ r ∈ FL, ∃ m, rowChk (hullAt HH k) r m = true) ∨ NoHull (hullAt HH k))
    (h' : ∀ k ∈ l', (∃ r ∈ FL, ∃ m, rowChk (hullAt HH k) r m = true) ∨ NoHull (hullAt HH k)) :
    ∀ k ∈ l ++ l', (∃ r ∈ FL, ∃ m, rowChk (hullAt HH k) r m = true) ∨ NoHull (hullAt HH k) := fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)
theorem or_no {FL : List ℕ} {HH : ℕ} {l : List ℕ} (h : ∀ k ∈ l, NoHull (hullAt HH k)) :
    ∀ k ∈ l, (∃ r ∈ FL, ∃ m, rowChk (hullAt HH k) r m = true) ∨ NoHull (hullAt HH k) := fun k hk => .inr (h k hk)
end T21.HC1
#print axioms T21.Gen.None9.list
#print axioms T21.HC1.cyc_list
#print axioms T21.Gen.Among.lists
#print axioms T21.Gen.None9.mask
#print axioms T21.Gen.Among.split
