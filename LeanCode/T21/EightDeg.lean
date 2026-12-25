import T21.EightOne

/-! # Every hull degree of a minimizer is at most 7: the statement and its parts

`srch8` lists the classes `(n4, n7)` with one vertex of degree 8 that are searched; all others are excluded by certificates. The list may be
changed freely: `sdeg` holds for every list. -/
namespace T21.C8
open T21.CaseGeometry

theorem shut_mono {P Q : ℕ → ℕ → ℕ → Prop} (h : ∀ x y z, Q x y z → P x y z) (H : Shut8 P) : Shut8 Q := fun Y hY A le q => H Y hY A le (h _ _ _ q)

/-- What is needed for `sdeg`, for a list `L` of classes that are searched. -/
structure Parts (L : List (ℕ × ℕ)) : Prop where
  /-- certificate: no vertex has degree 9 or more -/
  nine : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Label), (A.atlas.nbr v).card < 9
  /-- certificate: not two vertices of degree 8 -/
  two : Shut8 fun _ _ z => 2 ≤ z
  /-- certificates: one vertex of degree 8, all classes outside the list -/
  cert : Shut8 fun x y z => z = 1 ∧ (x, y) ∉ L
  /-- searches: one vertex of degree 8, a class of the list -/
  search : ∀ p ∈ L, Shut8 fun x y z => z = 1 ∧ (x, y) = p

/-- the hypothesis of the plan in `T21/GenHull.lean` -/
theorem sdeg {L : List (ℕ × ℕ)} (H : Parts L) : T21.Gen.SDeg := by
  intro Y hY A v
  by_contra no
  have le v : (A.atlas.nbr v).card ≤ 8 := Nat.le_of_lt_succ (H.nine Y hY A v)
  have v8 : (A.atlas.nbr v).card = 8 := by have := le v; omega
  have p := nd_pos A v8
  have q : nd A 8 = 1 := by
    by_contra h
    exact H.two Y hY A le (show 2 ≤ nd A 8 by omega)
  by_cases g : (nd A 4, nd A 7) ∈ L
  · exact H.search _ g Y hY A le ⟨q, rfl⟩
  · exact H.cert Y hY A le ⟨q, g⟩

/-- every pair `(n4, n7)` is in a rectangle of `L` or in the list `S`, or `n5 = 14 - 2 n4 + n7` or `n6 = 13 + n4 - 2 n7` would be negative -/
def coverL (L : List (ℕ × ℕ × ℕ × ℕ)) (S : List (ℕ × ℕ)) : Bool :=
  (List.range 14).all fun x => (List.range 14).all fun y => Nat.blt (14 + y) (2 * x) || (Nat.blt (6 + x) (2 * y) || (L.any (inR x y) || S.any fun p => Nat.beq p.1 x && Nat.beq p.2 y))

/-- the rectangles exclude everything outside the list -/
theorem cert_of (h07 : Known) {L : List (ℕ × ℕ × ℕ × ℕ)} {S : List (ℕ × ℕ)} (ok : coverL L S = true) (one : ∀ r ∈ L, Shut8 (Rect r)) :
    Shut8 fun x y z => z = 1 ∧ (x, y) ∉ S := by
  rintro Y hY A le ⟨q, no⟩
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have e1 := sum_deg A deg le (fun _ => 1)
  have e2 := sum_deg A deg le (fun h => h)
  rw [Icc48] at e1 e2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  have c := List.all_eq_true.mp (List.all_eq_true.mp ok (nd A 4) (List.mem_range.mpr (by omega))) (nd A 7) (List.mem_range.mpr (by omega))
  have lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.ble_eq.mp h
  have be {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at c
  rcases c with c | c | c | c
  · have := lt c; omega
  · have := lt c; omega
  · obtain ⟨r, hr, c⟩ := List.any_eq_true.mp c
    unfold inR at c
    simp only [Bool.and_eq_true] at c
    exact one r hr Y hY A le ⟨⟨be c.1, be c.2.1⟩, ⟨be c.2.2.1, be c.2.2.2⟩, q⟩
  · obtain ⟨⟨a, b⟩, hp, c⟩ := List.any_eq_true.mp c
    rw [Bool.and_eq_true] at c
    refine no ?_
    rw [← Nat.eq_of_beq_eq_true c.1, ← Nat.eq_of_beq_eq_true c.2]
    exact hp

/-- the classes with one vertex of degree 8 that no certificate excludes -/
def srch8 : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]
end T21.C8
#print axioms T21.C8.sdeg
