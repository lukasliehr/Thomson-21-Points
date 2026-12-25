import T21.GenSum

/-! # From a hull of the search to a row of the final list -/
noncomputable section
namespace T21.Gen
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry

/-- next place in a face -/
def succ3 (k : ℕ) : ℕ := if k % 3 = 2 then k - 2 else k + 1
/-- The list `l` has the label in the hull `F` of every vertex of the row `r`: every edge of `r` belongs to a face of `F` that is a face of `r`. -/
def rowChk (F r : ℕ) (l : List ℕ) : Bool :=
  (List.finRange 21).all fun j => (List.finRange 21).any (fun i => adjacent r i j) && (Nat.ble 1 (l.getD j 0) && (Nat.ble (l.getD j 0) 21 &&
    (List.finRange 21).all fun i => (Nat.beq i j || !Nat.beq (l.getD i 0) (l.getD j 0)) && (!adjacent r i j ||
      (List.range 114).any fun k => Nat.beq (fv F k) (l.getD i 0) && (Nat.beq (fv F (succ3 k)) (l.getD j 0) &&
        (List.finRange 21).any fun y => Nat.beq (fv F (succ3 (succ3 k))) (l.getD y 0) && adjacent r y j))))

theorem Fit.tri {T : Atlas} {F : ℕ} {φ : ℕ → Label} (h : ∀ i < 38, T.Tri (φ (fv F (3 * i))) (φ (fv F (3 * i + 1))) (φ (fv F (3 * i + 2)))) {k : ℕ} (hk : k < 114) :
    T.Tri (φ (fv F k)) (φ (fv F (succ3 k))) (φ (fv F (succ3 (succ3 k)))) := by
  have t := h (k / 3) (by omega)
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with e | e | e
  · rw [show succ3 k = 3 * (k / 3) + 1 by unfold succ3; rw [if_neg (by omega)]; omega, show succ3 (3 * (k / 3) + 1) = 3 * (k / 3) + 2 by unfold succ3; rw [if_neg (by omega)]]
    rwa [show 3 * (k / 3) = k by omega] at t ⊢
  · rw [show succ3 k = 3 * (k / 3) + 2 by unfold succ3; rw [if_neg (by omega)]; omega, show succ3 (3 * (k / 3) + 2) = 3 * (k / 3) by unfold succ3; rw [if_pos (by omega)]; omega]
    have := t.rot
    rwa [show 3 * (k / 3) + 1 = k by omega] at this
  · rw [show succ3 k = 3 * (k / 3) by unfold succ3; rw [if_pos e]; omega, show succ3 (3 * (k / 3)) = 3 * (k / 3) + 1 by unfold succ3; rw [if_neg (by omega)]]
    have := t.rot.rot
    rwa [show 3 * (k / 3) + 2 = k by omega] at this

/-- **The graph of `T` is the row `r`.** -/
theorem fit_row {T : Atlas} {F r : ℕ} {l : List ℕ} (R : T.Regular) (h : Fit T F) (c : rowChk F r l = true) :
    ∃ σ : Equiv.Perm Label, ∀ i j, T.edge (σ i) (σ j) ↔ adjacent r i j = true := by
  obtain ⟨φ, inj, tri⟩ := h
  have c j := List.all_eq_true.mp c j (List.mem_finRange j)
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, true_implies, Bool.not_eq_true',
    List.mem_range] at c
  have lo j : 1 ≤ l.getD (j : Label) 0 := Nat.le_of_ble_eq_true (c j).2.1
  have hi j : l.getD (j : Label) 0 ≤ 21 := Nat.le_of_ble_eq_true (c j).2.2.1
  let s : Label → Label := fun j => φ (l.getD j 0)
  have si : Function.Injective s := fun i j e => by
    have e := inj _ _ (lo i) (hi i) (lo j) (hi j) e
    rcases ((c j).2.2.2 i).1 with h | h
    · exact Fin.ext (Nat.eq_of_beq_eq_true h)
    · rw [e, Nat.beq_refl] at h; cases h
  -- an edge of the row lies in a face
  have face (i j : Label) (e : adjacent r i j = true) : ∃ y, T.Tri (s i) (s j) (s y) ∧ adjacent r y j = true := by
    rcases ((c j).2.2.2 i).2 with h | ⟨k, hk, h1, h2, y, h3, h4⟩
    · rw [e] at h; cases h
    · have t := Fit.tri tri hk
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3] at t
      exact ⟨y, t, h4⟩
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp si), fun i j => ⟨fun e => ?_, fun e => (face i j e).choose_spec.1.a.edge⟩⟩
  obtain ⟨i0, h0⟩ := (c j).1
  obtain ⟨i', e', h'⟩ := R.cycle (s j) (fun x => ∃ i, x = s i ∧ adjacent r i j = true) (by
    rintro x - ⟨i, rfl, h⟩
    obtain ⟨y, t, hy⟩ := face i j h
    exact ⟨y, t.a.next, hy⟩) (s i0) (face i0 j h0).choose_spec.1.a.edge ⟨i0, rfl, h0⟩ (s i) e
  rwa [si e']

/-- The hull `A` is the row `r` after a relabelling; the same as `T21.IsRow` in `T21/Rows.lean`, which this file does not need. -/
def IsRow {Y : Config} (A : Faceted Y) (r : ℕ) : Prop :=
  ∃ σ : Equiv.Perm Label, ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j

/-- The same for the hull of a configuration, with the orientation of the hull or the other one. -/
theorem isRow_of {Y : Config} {A : Faceted Y} {F r : ℕ} {l : List ℕ} (R : A.atlas.Regular) (P : A.atlas.Pure)
    (h : Fit A.atlas F ∨ Fit (flip A.atlas) F) (c : rowChk F r l = true) : IsRow A r := by
  have k : ∃ σ : Equiv.Perm Label, ∀ i j, A.atlas.edge (σ i) (σ j) ↔ adjacent r i j = true := by
    rcases h with h | h
    · exact fit_row R h c
    · exact fit_row (T := flip A.atlas) (flip_regular R P) h c
  obtain ⟨σ, h⟩ := k
  exact ⟨σ, fun i j => Bool.eq_iff_iff.mpr (h i j)⟩

end T21.Gen
#print axioms T21.Gen.isRow_of
