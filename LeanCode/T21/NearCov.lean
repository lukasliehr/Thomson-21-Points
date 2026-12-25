import T21.NearDom
import T21.NearKer3

/-! # A minimizer with a given hull is in one of finitely many boxes: cover with cells and local chains -/
noncomputable section
namespace T21.Near
open T21.One T21.One.K CaseGeometry T21.Cov T21.Cov.K T21.Near.K

/-- Every minimizer with the hull `R` and the bounds `K` is in one of the boxes, after a relabelling. -/
def Cel (R : RW) (Bs : List (List (ℕ × ℕ))) (K : TB) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → TabAt K Y σ → ∃ τ : Equiv.Perm Label, InBoxes Bs (Y ∘ τ)

theorem inT_sound {R : RW} {Y : Config} {A : Faceted Y} {σ : Equiv.Perm Label} (fit : Fits R A σ) {m : Au} (hM : auK R m = true) {K C : TB} (h : inT K m C = true)
    (T : TabAt K Y σ) : ∃ g : Equiv.Perm Label, Fits R A (g.trans σ) ∧ TabAt C Y (g.trans σ) := by
  obtain ⟨g, gv, ga⟩ := au_perm hM
  refine ⟨g, fit_auto fit ga, fun i hi j hj => ?_⟩
  have q := allN_all (allN_all h i hi) j hj
  rw [Bool.and_eq_true] at q
  have q1 := Nat.le_of_ble_eq_true q.1; have q2 := Nat.le_of_ble_eq_true q.2
  have hj' := hj.trans hi
  rw [Equiv.trans_apply, Equiv.trans_apply]
  have e1 : g (lb27 i) = lb27 (gg m i) := Fin.ext (by
    rw [gv, val_lb27 hi, val_lb27]; have := (g (lb27 i)).isLt; rwa [gv, val_lb27 hi] at this)
  have e2 : g (lb27 j) = lb27 (gg m j) := Fin.ext (by
    rw [gv, val_lb27 hj', val_lb27]; have := (g (lb27 j)).isLt; rwa [gv, val_lb27 hj'] at this)
  have l1 : gg m i < 21 := by have := (g (lb27 i)).isLt; rwa [gv, val_lb27 hi] at this
  have l2 : gg m j < 21 := by have := (g (lb27 j)).isLt; rwa [gv, val_lb27 hj'] at this
  have ne : gg m i ≠ gg m j := fun h => by
    have := g.injective (Fin.ext (by rw [e1, e2, h]) : g (lb27 i) = g (lb27 j))
    have := congrArg Fin.val this
    rw [val_lb27 hi, val_lb27 hj'] at this; omega
  rw [e1, e2]
  have t := T (max (gg m i) (gg m j)) (max_lt l1 l2) (min (gg m i) (gg m j)) (by omega)
  have s : product Y (σ (lb27 (max (gg m i) (gg m j)))) (σ (lb27 (min (gg m i) (gg m j)))) = product Y (σ (lb27 (gg m i))) (σ (lb27 (gg m j))) := by
    rcases le_total (gg m i) (gg m j) with l | l
    · rw [max_eq_right l, min_eq_left l]; exact real_inner_comm ..
    · rw [max_eq_left l, min_eq_right l]
  rw [s] at t
  exact ⟨(Nat.cast_le.mpr q1).trans t.1, t.2.trans (Nat.cast_le.mpr q2)⟩


/-- one claim of a cell -/
theorem step_sound {R : RW} {L : List NP} (hL : PcOK R L) {Y : Config} (hY : minimizes Y) {A : Faceted Y} {σ : Equiv.Perm Label} (fit : Fits R A σ) {c : Cl} {lo hi : ℕ}
    (H : (Nat.blt c.f.b 4294967296 && clK R L ⟨lo, hi⟩ c) = true) (T : TabAt ⟨lo, hi⟩ Y σ) {k : ℕ → ℕ → Bool} :
    c.f.i ≠ 0 ∧ (upF c.f lo hi k = true → ∃ lo' hi', k lo' hi' = true ∧ TabAt ⟨lo', hi'⟩ Y σ) := by
  rw [Bool.and_eq_true] at H
  obtain ⟨b, h⟩ := H
  have F := clK_sound hL h Y hY A σ fit T
  have b : c.f.b < 2 ^ 32 := Nat.blt_eq.mp b
  have ij : c.f.i = 0 ∨ (c.f.i < 21 ∧ c.f.j < c.f.i) := by
    simp only [clK, Bool.and_eq_true, Bool.or_eq_true] at h
    exact h.1.imp Nat.eq_of_beq_eq_true fun g => ⟨Nat.blt_eq.mp g.1, Nat.blt_eq.mp g.2⟩
  obtain ⟨n0, F⟩ := F
  refine ⟨n0, fun H => ?_⟩
  rcases ij with e | ⟨hi', hj⟩
  · exact absurd e n0
  unfold upF at H
  cases s : c.f.s
  · rw [s, cond_false, T21.Face.force_eq] at H
    rw [s, if_neg (by decide)] at F
    exact ⟨_, _, H, T.cut_lo hi' hj b F⟩
  · rw [s, cond_true, T21.Face.force_eq] at H
    rw [s, if_pos rfl] at F
    exact ⟨_, _, H, T.cut_hi hi' hj b F⟩

theorem cvL_sound {R : RW} {L : List NP} (hL : PcOK R L) {Bs : List (List (ℕ × ℕ))} {Cs : List TB} (hC : ∀ K ∈ Cs, Cel R Bs K) {Y : Config} (hY : minimizes Y) {A : Faceted Y}
    {σ : Equiv.Perm Label} (fit : Fits R A σ) :
    ∀ {t : Ct} {lo hi : ℕ}, cvL R L Bs Cs t lo hi = true → TabAt ⟨lo, hi⟩ Y σ → ∃ τ : Equiv.Perm Label, InBoxes Bs (Y ∘ τ)
  | .lf k m, lo, hi, H, T => by
    simp only [cvL, Bool.and_eq_true] at H
    obtain ⟨τ, h⟩ := box_of T H.1
    refine ⟨τ, _, ?_, h⟩
    have l := Nat.blt_eq.mp H.2
    rw [List.getD_eq_getElem _ _ l]; exact List.getElem_mem l
  | .su k m, lo, hi, H, T => by
    simp only [cvL, Bool.and_eq_true] at H
    have l := Nat.blt_eq.mp H.2
    obtain ⟨g, f, T⟩ := inT_sound fit H.1.1 H.1.2 T
    refine hC _ ?_ Y hY A (g.trans σ) f T |>.imp fun τ h => h
    rw [List.getD_eq_getElem _ _ l]; exact List.getElem_mem l
  | .nd i j v x y, lo, hi, H, T => by
    simp only [cvL, Bool.and_eq_true, T21.Face.force_eq] at H
    obtain ⟨⟨⟨a, b⟩, c⟩, h1, h2⟩ := H
    have a := Nat.blt_eq.mp a; have b := Nat.blt_eq.mp b; have c : v < 2 ^ 32 := Nat.blt_eq.mp c
    rcases le_total (1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j)))) (v : ℝ) with g | g
    · exact cvL_sound hL hC hY fit h1 (T.cut_hi a b c g)
    · exact cvL_sound hL hC hY fit h2 (T.cut_lo a b c g)
  | .cl c x, lo, hi, H, T => by
    rw [cvL, Bool.and_eq_true, Bool.or_eq_true] at H
    obtain ⟨n0, F⟩ := step_sound hL hY fit H.1 T (k := fun l h => cvL R L Bs Cs x l h)
    rcases H.2 with e | H
    · exact absurd (Nat.eq_of_beq_eq_true e) n0
    · obtain ⟨_, _, H, T⟩ := F H
      exact cvL_sound hL hC hY fit H T

theorem chC_sound {R : RW} {L : List NP} (hL : PcOK R L) {K' : TB} {Y : Config} (hY : minimizes Y) {A : Faceted Y} {σ : Equiv.Perm Label} (fit : Fits R A σ) :
    ∀ {C : List Cl} {lo hi : ℕ}, chC R L K' C lo hi = true → TabAt ⟨lo, hi⟩ Y σ → TabAt K' Y σ
  | [], lo, hi, H, T => by
    simp only [chC, Bool.and_eq_true] at H
    rw [Nat.eq_of_beq_eq_true H.1, Nat.eq_of_beq_eq_true H.2] at T
    exact T
  | c :: C, lo, hi, H, T => by
    rw [chC, Bool.and_eq_true] at H
    obtain ⟨_, _, H, T⟩ := (step_sound hL hY fit H.1 T (k := fun l h => chC R L K' C l h)).2 H.2
    exact chC_sound hL hY fit H T

/-- A cell is covered by boxes and other cells. -/
theorem Cel.cover {R : RW} {L : List NP} (hL : PcOK R L) {Bs : List (List (ℕ × ℕ))} {Cs : List TB} (hC : ∀ K ∈ Cs, Cel R Bs K) {K : TB} {t : Ct}
    (H : cvL R L Bs Cs t K.lo K.hi = true) : Cel R Bs K := fun _ hY _ _ fit T => cvL_sound hL hC hY fit H T
/-- A chain of claims makes a cell smaller. -/
theorem Cel.step {R : RW} {L : List NP} (hL : PcOK R L) {Bs : List (List (ℕ × ℕ))} {K K' : TB} {C : List Cl} (H : chC R L K' C K.lo K.hi = true) (h : Cel R Bs K') : Cel R Bs K :=
  fun Y hY A σ fit T => h Y hY A σ fit (chC_sound hL hY fit H T)
theorem Cel.nil {R : RW} {Bs : List (List (ℕ × ℕ))} : ∀ K ∈ ([] : List TB), Cel R Bs K := fun _ h => absurd h List.not_mem_nil
theorem Cel.cons {R : RW} {Bs : List (List (ℕ × ℕ))} {K : TB} {Cs : List TB} (a : Cel R Bs K) (b : ∀ K ∈ Cs, Cel R Bs K) : ∀ C ∈ K :: Cs, Cel R Bs C := by
  intro C h
  rcases List.mem_cons.mp h with rfl | h
  · exact a
  · exact b C h

/-- **A minimizer with the hull `r` is in one of the boxes, after a relabelling.** -/
theorem cover_end {r b : ℕ} {R : RW} (ok : Ok r R) (hb : b = 0) {K : TB} (hT : Tab R b K) {Bs : List (List (ℕ × ℕ))} (h : Cel R Bs K) : SNear (InBoxes Bs) r := by
  rintro Y hY A ⟨σ, a⟩
  have fit : Fits R A σ := fun i j => (a i j).trans (ok.row i j)
  exact h Y hY A σ fit (hT Y hY A σ fit (hb ▸ Sh.zero R Y _))
theorem PcOK.nil {R : RW} : PcOK R [] := fun _ h => absurd h List.not_mem_nil
end T21.Near
#print axioms T21.Near.cover_end
