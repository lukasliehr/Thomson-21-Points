import T21.OnePieceD

/-! # The data of a piece satisfy the hypotheses of the one-hull inequality -/
noncomputable section
namespace T21.One
open Finset T21.Face T21.Face.K T21.One.K CaseGeometry

/-- number of the edge between two labels of the row -/
def ixx (R : RW) (i j : Label) : ℕ := idx (min i j).val (max i j).val R.es 0
theorem ixx_comm (R : RW) (i j : Label) : ixx R i j = ixx R j i := by unfold ixx; rw [min_comm, max_comm]
def eg (R : RW) (i j : Label) : Ed := R.es.getD (ixx R i j) e00
theorem eg_comm (R : RW) (i j : Label) : eg R i j = eg R j i := by unfold eg; rw [ixx_comm]

theorem edge_info {R : RW} (rf : RowF R) (sy : ∀ i j : Label, ad R i j = ad R j i) {i j : Label} (ne : i ≠ j) (h : ad R i j = true) :
    ixx R i j < 57 ∧ (eg R i j).y = (min i j).val ∧ (eg R i j).z = (max i j).val ∧
      ∀ x : Label, ad R x i = true → ad R x j = true → x.val = (eg R i j).x ∨ x.val = (eg R i j).x' := by
  have key : ∀ {i j : Label}, i < j → ad R i j = true → ixx R i j < 57 ∧ (eg R i j).y = (min i j).val ∧ (eg R i j).z = (max i j).val ∧
      ∀ x : Label, ad R x i = true → ad R x j = true → x.val = (eg R i j).x ∨ x.val = (eg R i j).x' := by
    intro i j l h
    unfold eg ixx
    rw [min_eq_left l.le, max_eq_right l.le]
    obtain ⟨a, b, c, d⟩ := rf.es j.val j.isLt i.val l (by rw [sy]; exact h)
    exact ⟨a, b, c, fun x h1 h2 => d x.val x.isLt h1 h2⟩
  rcases lt_or_gt_of_ne ne with l | l
  · exact key l h
  · obtain ⟨a, b, c, d⟩ := key l (by rw [sy]; exact h)
    rw [ixx_comm, eg_comm, min_comm, max_comm]
    exact ⟨a, b, c, fun x h1 h2 => d x h2 h1⟩

/-- The certificate as data for the one-hull inequality; `τ` gives the label of the row. -/
def mkC (R : RW) (P : PC) (w X : ℕ) (τ : Equiv.Perm Label) (f : Finset Label → ℝ) : HC where
  p := P.p
  m := P.m
  d := fun v => fld P.d (τ v).val
  X := fun x y z => blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1)
  f := f
  H := fun y z => Hs P.h (τ y) (τ z)
  BS := fun y z => lsB 40 (bS P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val))
  BL := fun y z => lsB 21 (bL P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val))

/-- What is known for one configuration. -/
structure Ctx (R : RW) (t : List ℕ) (P : PC) (w X : ℕ) {Y : Config} (A : Faceted Y) (τ : Equiv.Perm Label) : Prop where
  hw : w = 2 ^ 3904
  rf : RowF R
  pf : PcF R t P w X
  adj : ∀ x y, adjacent A.mask x y = ad R (τ x) (τ y)
  cell : ∀ y z, A.Edge y z → Cell (sta P.st (ixx R (τ y) (τ z))) Y y z

section
variable {R : RW} {t : List ℕ} {P : PC} {w X : ℕ} {Y : Config} {A : Faceted Y} {τ : Equiv.Perm Label}

theorem Ctx.sy (c : Ctx R t P w X A τ) (i j : Label) : ad R i j = ad R j i := by
  have h := A.mask_sym (τ.symm i) (τ.symm j)
  rwa [c.adj, c.adj, τ.apply_symm_apply, τ.apply_symm_apply] at h
theorem edge_ne {y z : Label} (e : A.Edge y z) : y ≠ z := ((A.edge y z).mp e).1
theorem Ctx.info (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) :
    ixx R (τ y) (τ z) < 57 ∧ (eg R (τ y) (τ z)).y = (min (τ y) (τ z)).val ∧ (eg R (τ y) (τ z)).z = (max (τ y) (τ z)).val ∧
      ∀ x : Label, A.Edge x y → A.Edge x z → (τ x).val = (eg R (τ y) (τ z)).x ∨ (τ x).val = (eg R (τ y) (τ z)).x' := by
  obtain ⟨a, b, d, f⟩ := edge_info c.rf c.sy (fun h => edge_ne e (τ.injective h)) ((c.adj y z).symm.trans e)
  exact ⟨a, b, d, fun x h1 h2 => f (τ x) ((c.adj x y).symm.trans h1) ((c.adj x z).symm.trans h2)⟩
theorem Ctx.wf (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) : Wf (sta P.st (ixx R (τ y) (τ z))) := c.pf.wf _ (c.info e).1
/-- the facts about the vectors and series of an edge -/
theorem Ctx.ed (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) :
    EdF P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)
      (sta P.st (ixx R (τ y) (τ z))) (blk w X (2 * ixx R (τ y) (τ z))) (blk w X (2 * ixx R (τ y) (τ z) + 1)) := by
  obtain ⟨a, b, d, -⟩ := c.info e
  have := c.pf.ed _ a
  unfold EdX at this
  change EdF P.p (la (P.h.getD (eg R (τ y) (τ z)).z 0) (eg R (τ y) (τ z)).y) (lb (P.h.getD (eg R (τ y) (τ z)).z 0) (eg R (τ y) (τ z)).y) _ _ _ at this
  rwa [b, d] at this

/-- The two faces at an edge have the two different places. -/
theorem Ctx.two (c : Ctx R t P w X A τ) {x x' y z : Label} (xx : x ≠ x') (t1 : {y, z, x} ∈ A.tiles) (t2 : {y, z, x'} ∈ A.tiles) :
    A.Edge y z ∧ (((τ x).val = (eg R (τ y) (τ z)).x ∧ (τ x').val = (eg R (τ y) (τ z)).x') ∨
      ((τ x).val = (eg R (τ y) (τ z)).x' ∧ (τ x').val = (eg R (τ y) (τ z)).x)) := by
  have E : ∀ {x : Label}, {y, z, x} ∈ A.tiles → A.Edge y z ∧ A.Edge x y ∧ A.Edge x z := fun {x} t => by
    obtain ⟨a, b, d⟩ := tile_ne A t
    have tr := A.tile_triangle a b d t
    exact ⟨tr.2.2.2.1, tr.2.2.2.2.2, (A.mask_sym ..).trans tr.2.2.2.2.1⟩
  obtain ⟨e, a, b⟩ := E t1
  obtain ⟨-, a', b'⟩ := E t2
  have I := (c.info e).2.2.2
  have ne : (τ x).val ≠ (τ x').val := fun h => xx (τ.injective (Fin.ext h))
  refine ⟨e, ?_⟩
  rcases I x a b with h | h <;> rcases I x' a' b' with h' | h'
  · exact absurd (h.trans h'.symm) ne
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) ne

theorem hs_def (h : List ℕ) (i j : Label) : Hs h i j = hl (la (h.getD (max i j).val 0) (min i j).val) (lb (h.getD (max i j).val 0) (min i j).val) := rfl
theorem mm_pair {i j : Label} {a b : ℕ} (h : (i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a)) : (max i j).val = max a b ∧ (min i j).val = min a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases le_total i j with l | l <;>
    simp only [max_eq_right l, max_eq_left l, min_eq_left l, min_eq_right l] <;> (have l : _ ≤ _ := Fin.le_def.mp l; omega)

variable (h07 : S07) (h11 : S11) (h15 : S15) (h19 : S19) (hY : minimizes Y) (c : Ctx R t P w X A τ)
include h07 h15 h19 hY c
theorem Ctx.locS {y z : Label} (e : A.Edge y z) (h : chord Y y z ≤ con%) : ∃ i, i + 1 < 40 ∧ live (sta P.st (ixx R (τ y) (τ z))) (21 + i) ∧
    live (sta P.st (ixx R (τ y) (τ z))) (21 + (i + 1)) ∧ product Y y z ∈ Set.Icc (pt axS i) (pt axS (i + 1)) := by
  have b := (in_box h07 h15 h19 hY A e).2 h
  have W := c.wf e
  rcases c.cell y z e with ⟨-, g, l, r⟩ | ⟨g, -⟩
  · generalize sta P.st (ixx R (τ y) (τ z)) = s at *
    obtain ⟨w1, w2⟩ := W
    have lo : pt axS (loS s - 21) ≤ product Y y z := by
      by_cases q : 21 < loS s
      · rw [← nod_S q.le]; exact l q
      · rw [show loS s - 21 = 0 by omega]; exact b.1
    have hi : product Y y z ≤ pt axS (hiS s - 21) := by
      by_cases q : hiS s < 60
      · rw [← nod_S g.le]; exact r q
      · rw [show hiS s - 21 = 39 by omega]; exact b.2
    obtain ⟨i, hi, l0, l1, m⟩ := cell_range (L := axS) (by omega) (by rw [lenS]; omega) lo hi
    exact ⟨i, by rwa [lenS] at hi, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, m⟩
  · exact absurd h (not_le.mpr g)
theorem Ctx.locL {y z : Label} (e : A.Edge y z) (h : con% < chord Y y z) : ∃ i, i + 1 < 21 ∧ live (sta P.st (ixx R (τ y) (τ z))) i ∧
    live (sta P.st (ixx R (τ y) (τ z))) (i + 1) ∧ product Y y z ∈ Set.Icc (pt axL i) (pt axL (i + 1)) := by
  have b := (in_box h07 h15 h19 hY A e).1 h
  have W := c.wf e
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, l, r⟩
  · exact absurd h (not_lt.mpr g)
  · generalize sta P.st (ixx R (τ y) (τ z)) = s at *
    obtain ⟨w1, w2⟩ := W
    have lo : pt axL (loS s) ≤ product Y y z := by
      by_cases q : 0 < loS s
      · rw [← nod_L (by omega)]; exact l q
      · rw [show loS s = 0 by omega]; exact b.1
    have hi : product Y y z ≤ pt axL (min (hiS s) 20) := by
      by_cases q : hiS s < 20
      · rw [min_eq_left q.le, ← nod_L (by omega)]; exact r q
      · rw [min_eq_right (by omega)]; exact b.2
    obtain ⟨i, hi, l0, l1, m⟩ := cell_range (L := axL) (by omega) (by rw [lenL]; omega) lo hi
    exact ⟨i, by rwa [lenL] at hi, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, m⟩
end
end T21.One
#print axioms T21.One.Ctx.two
#print axioms T21.One.Ctx.ed
#print axioms T21.One.Ctx.locS
#print axioms T21.One.mm_pair
