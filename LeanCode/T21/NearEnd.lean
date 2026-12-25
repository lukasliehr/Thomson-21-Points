import T21.NearTr
import T21.NearBox
import T21.GenHull
import T21.HullCertPRow

/-! # Hulls near the optimum: the bounds of a table give the box, or the hull is impossible -/
noncomputable section
namespace T21.Near
open T21.One T21.One.K CaseGeometry T21.Cov T21.Cov.K T21.Near.K

/-- **A minimizer with the hull `r` is in the box `B`.** -/
theorem box_end {r b : ℕ} {R : RW} (ok : Ok r R) (hb : b = 0) {K : TB} (hT : Tab R b K) {m : Au} {B : List (ℕ × ℕ)} (H : boxK K m B = true) : SNear (InBox B) r := by
  rintro Y hY A ⟨σ, a⟩
  have T := hT Y hY A σ (fun i j => (a i j).trans (ok.row i j)) (hb ▸ Sh.zero R Y _)
  have h (i : ℕ) (hi : i < 21) := Bool.and_eq_true_iff.mp (allN_sound H i hi)
  have lt (i : ℕ) (hi : i < 21) : gg m i < 21 := Nat.blt_eq.mp (h i hi).1
  have k (i : ℕ) (hi : i < 21) (j : ℕ) (hj : j < i) := Bool.and_eq_true_iff.mp (allN_sound (h i hi).2 j hj)
  let f : Label → Label := fun i => ⟨gg m i, lt i i.isLt⟩
  have ne (i : ℕ) (hi : i < 21) (j : ℕ) (hj : j < i) : gg m i ≠ gg m j := fun e => by
    have := (k i hi j hj).1
    rw [e, Nat.beq_refl] at this; exact Bool.false_ne_true this
  have inj : Function.Injective f := by
    intro i j e
    have e : gg m i = gg m j := congrArg Fin.val e
    rcases lt_trichotomy i.val j.val with c | c | c
    · exact absurd e.symm (ne j j.isLt i c)
    · exact Fin.ext c
    · exact absurd e (ne i i.isLt j c)
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).trans σ, fun i j hij => ?_⟩
  have g (i : Label) : lb27 (gg m i) = f i := Fin.ext (val_lb27 (lt i i.isLt))
  show _ ≤ 1000000 * (1 + product Y (σ (f i)) (σ (f j))) ∧ 1000000 * (1 + product Y (σ (f i)) (σ (f j))) ≤ _
  have q := (k j j.isLt i hij).2
  simp only [Bool.and_eq_true] at q
  have q1 : ((B.getD (pno i j) (0, 0)).1 : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true q.1)
  have q2 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true q.2)
  rw [← g i, ← g j]
  rcases lt_or_gt_of_ne (ne j j.isLt i hij) with c | c
  · have e1 : max (gg m j) (gg m i) = gg m i := max_eq_right c.le
    have e2 : min (gg m j) (gg m i) = gg m j := min_eq_left c.le
    have t := T (gg m i) (lt i i.isLt) (gg m j) c
    refine ⟨q1.trans ?_, le_trans ?_ q2⟩
    · change ((lw K (max (gg m j) (gg m i)) (min (gg m j) (gg m i)) : ℕ) : ℝ) ≤ _; rw [e1, e2]; exact t.1
    · change _ ≤ ((up K (max (gg m j) (gg m i)) (min (gg m j) (gg m i)) : ℕ) : ℝ); rw [e1, e2]; exact t.2
  · have e1 : max (gg m j) (gg m i) = gg m j := max_eq_left c.le
    have e2 : min (gg m j) (gg m i) = gg m i := min_eq_right c.le
    have t := T (gg m j) (lt j j.isLt) (gg m i) c
    have com : product Y (σ (lb27 (gg m j))) (σ (lb27 (gg m i))) = product Y (σ (lb27 (gg m i))) (σ (lb27 (gg m j))) := real_inner_comm ..
    rw [com] at t
    refine ⟨q1.trans ?_, le_trans ?_ q2⟩
    · change ((lw K (max (gg m j) (gg m i)) (min (gg m j) (gg m i)) : ℕ) : ℝ) ≤ _; rw [e1, e2]; exact t.1
    · change _ ≤ ((up K (max (gg m j) (gg m i)) (min (gg m j) (gg m i)) : ℕ) : ℝ); rw [e1, e2]; exact t.2

/-- The hull `r` is impossible. -/
theorem out_end {r b : ℕ} {R : RW} (ok : Ok r R) (hb : b = 0) (h : ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → ¬ Sh R b Y σ) : Out r := by
  rintro Y hY A ⟨σ, a⟩
  exact h Y hY A σ (fun i j => (a i j).trans (ok.row i j)) (hb ▸ Sh.zero R Y _)
/-- The same with the result of a tree of certificates: the edges with a bit in `b` are not long. -/
theorem out_list {r b : ℕ} {R : RW} (ok : Ok r R) {es : List (Label × Label)} (H : HC1.RowList r es [(0, b)])
    (he : ∀ k < 57, es[k]? = some (lb27 (R.es.getD k e00).y, lb27 (R.es.getD k e00).z))
    (h : ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → ¬ Sh R b Y σ) : Out r := by
  intro Y hY A a
  obtain ⟨σ, a, p, hp, q⟩ := H Y hY A a
  obtain rfl := List.mem_singleton.mp hp
  exact h Y hY A σ (fun i j => (a i j).trans (ok.row i j)) fun k hk hb => (q k _ _ (he k hk)).2 hb

theorem noHull_of (kn : Known) {F r : ℕ} {l : List ℕ} (c : Gen.rowChk F r l = true) (h : Out r) : Gen.NoHull F := by
  intro Y hY A _ fit
  obtain ⟨R, pure, -⟩ := HC1.tri_facts kn hY A (T := A.atlas) (.inl rfl)
  exact h Y hY A (Gen.isRow_of R pure fit c)
end T21.Near
#print axioms T21.Near.box_end
#print axioms T21.Near.out_list
#print axioms T21.Near.noHull_of
