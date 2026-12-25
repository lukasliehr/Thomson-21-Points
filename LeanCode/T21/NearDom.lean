import T21.NearEnd
import T21.NearKer2

/-! # A minimizer with a given hull is in one of finitely many boxes -/
noncomputable section
namespace T21.Near
open T21.One T21.One.K CaseGeometry T21.Cov T21.Cov.K T21.Near.K

/-- The bounds of the table put `Y` into the box `B`, after the relabelling `m`. -/
theorem box_of {K : TB} {Y : Config} {σ : Equiv.Perm Label} (T : TabAt K Y σ) {m : Au} {B : List (ℕ × ℕ)} (H : boxK K m B = true) : ∃ τ : Equiv.Perm Label, InBox B (Y ∘ τ) := by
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

/-- The bounds `lo`, `hi` for one labelled configuration. -/
theorem TabAt.cut_hi {lo hi i j v : ℕ} {Y : Config} {σ : Equiv.Perm Label} (h : TabAt ⟨lo, hi⟩ Y σ) (hi' : i < 21) (hj : j < i) (hv : v < 2 ^ 32)
    (c : 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ≤ v) : TabAt ⟨lo, K.pt hi (pix i j) v⟩ Y σ := by
  intro a ha b hb
  obtain ⟨p, q⟩ := h a ha b hb
  refine ⟨p, ?_⟩
  change _ ≤ ((fld (K.pt hi (pix i j) v) (pix a b) : ℕ) : ℝ)
  rw [pt_fld _ _ hv (pix_eq a ha b hb).1]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := (pix_eq a ha b hb).2 i hi' j hj e; exact c
  · exact q
theorem TabAt.cut_lo {lo hi i j v : ℕ} {Y : Config} {σ : Equiv.Perm Label} (h : TabAt ⟨lo, hi⟩ Y σ) (hi' : i < 21) (hj : j < i) (hv : v < 2 ^ 32)
    (c : (v : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j)))) : TabAt ⟨K.pt lo (pix i j) v, hi⟩ Y σ := by
  intro a ha b hb
  obtain ⟨p, q⟩ := h a ha b hb
  refine ⟨?_, q⟩
  change ((fld (K.pt lo (pix i j) v) (pix a b) : ℕ) : ℝ) ≤ _
  rw [pt_fld _ _ hv (pix_eq a ha b hb).1]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := (pix_eq a ha b hb).2 i hi' j hj e; exact c
  · exact p

/-- `Y` is in one of the boxes. -/
def InBoxes (Bs : List (List (ℕ × ℕ))) (Y : Config) : Prop := ∃ B ∈ Bs, InBox B Y
theorem cvB_sound {Bs : List (List (ℕ × ℕ))} {Y : Config} {σ : Equiv.Perm Label} : ∀ {t : Bt} {lo hi : ℕ}, cvB Bs t lo hi = true → TabAt ⟨lo, hi⟩ Y σ →
    ∃ τ : Equiv.Perm Label, InBoxes Bs (Y ∘ τ)
  | .lf k m, lo, hi, H, T => by
    simp only [cvB, Bool.and_eq_true] at H
    obtain ⟨τ, h⟩ := box_of T H.1
    refine ⟨τ, _, ?_, h⟩
    have l := Nat.blt_eq.mp H.2
    rw [List.getD_eq_getElem _ _ l]; exact List.getElem_mem l
  | .nd i j v x y, lo, hi, H, T => by
    simp only [cvB, Bool.and_eq_true, T21.Face.force_eq] at H
    obtain ⟨⟨⟨a, b⟩, c⟩, h1, h2⟩ := H
    have a := Nat.blt_eq.mp a; have b := Nat.blt_eq.mp b; have c : v < 2 ^ 32 := Nat.blt_eq.mp c
    rcases le_total (1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j)))) (v : ℝ) with g | g
    · exact cvB_sound h1 (T.cut_hi a b c g)
    · exact cvB_sound h2 (T.cut_lo a b c g)

/-- **A minimizer with the hull `r` is in one of the boxes, after a relabelling.** -/
theorem boxes_end {r b : ℕ} {R : RW} (ok : Ok r R) (hb : b = 0) {K : TB} (hT : Tab R b K) {Bs : List (List (ℕ × ℕ))} {t : Bt} (H : cvB Bs t K.lo K.hi = true) :
    SNear (InBoxes Bs) r := by
  rintro Y hY A ⟨σ, a⟩
  exact cvB_sound H (hT Y hY A σ (fun i j => (a i j).trans (ok.row i j)) (hb ▸ Sh.zero R Y _))

end T21.Near
#print axioms T21.Near.boxes_end
