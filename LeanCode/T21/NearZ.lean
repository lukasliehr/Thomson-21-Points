import T21.NearEnd
import T21.NearKerZ

/-! # Hulls near the optimum: a tree of certificates with several remaining patterns -/
noncomputable section
namespace T21.Near
open T21.One T21.One.K CaseGeometry T21.Cov T21.Cov.K T21.Near.K

/-- The edges of `R` with a bit in `z` are long. -/
def Lg (R : RW) (z : ℕ) (Y : Config) (σ : Equiv.Perm Label) : Prop :=
  ∀ k < 57, z.testBit k = true → con% < chord Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z))

theorem no_hullz {R : RW} {z b : ℕ} {K : TB} {L : List NP} (hT : Tab R b K) (hL : PcOK R L) {c : Cl} (H : clKz R L z K c = true) :
    ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Lg R z Y σ → ¬ Sh R b Y σ := by
  intro Y hY A σ fit lg w
  have T := hT Y hY A σ fit w
  simp only [clKz, Bool.and_eq_true] at H
  obtain ⟨⟨h0, -⟩, h1, h2⟩ := H
  have h0 := Nat.eq_of_beq_eq_true h0
  have n : ¬ FcAt c.f Y σ := fun h => h.1 h0
  refine ntK_sound hL hY fit T n (.inl h0) _ _ h2 fun k hk => ?_
  have := allN_sound h1 k hk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at this
  obtain ⟨⟨⟨a, b⟩, w1, w2⟩, I⟩ := this
  obtain ⟨b1, b2⟩ := T _ (Nat.blt_eq.mp b) _ (Nat.blt_eq.mp a)
  rcases I with I | ⟨t, h, I⟩
  · exact (ivK_sound (Nat.le_of_ble_eq_true w1) (Nat.le_of_ble_eq_true w2) I hY.1.2 b1 b2).symm
  · have h := Nat.le_of_ble_eq_true h
    have l := lg k hk t
    have hl := loS_lt (sta c.st k)
    change ivK (iv (loS (sta c.st k)) 60) _ _ = true at I
    have e1 : loS (iv (loS (sta c.st k)) 60) = loS (sta c.st k) := lo_iv (by omega)
    have e2 : hiS (iv (loS (sta c.st k)) 60) = 60 := hi_iv (by omega)
    have := (ivK_sound (by rw [e1]; exact Nat.le_of_ble_eq_true w1) (by rw [e2]) I hY.1.2 b1 b2).symm
    rcases this with ⟨a, -⟩ | ⟨a, b, l1, -⟩
    · exact absurd l (not_lt.mpr a)
    · exact .inr ⟨a, by rwa [e1] at b, by rwa [e1] at l1, fun g => absurd g (by omega)⟩

/-- The result of a tree of certificates: every remaining pattern is impossible. -/
theorem out_listz {r : ℕ} {R : RW} (ok : Ok r R) {es : List (Label × Label)} {P : List (ℕ × ℕ)} (H : HC1.RowList r es P)
    (he : ∀ k < 57, es[k]? = some (lb27 (R.es.getD k e00).y, lb27 (R.es.getD k e00).z))
    (h : ∀ p ∈ P, ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Lg R p.1 Y σ → ¬ Sh R p.2 Y σ) : Out r := by
  intro Y hY A a
  obtain ⟨σ, a, p, hp, q⟩ := H Y hY A a
  exact h p hp Y hY A σ (fun i j => (a i j).trans (ok.row i j)) (fun k hk hb => (q k _ _ (he k hk)).1 hb) fun k hk hb => (q k _ _ (he k hk)).2 hb
end T21.Near
#print axioms T21.Near.no_hullz
#print axioms T21.Near.out_listz
