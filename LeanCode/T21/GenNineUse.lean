import T21.GenNine
import T21.GenHull

/-! # A searched class whose finished states are closed by a test for one hull

`H F D` is a test that excludes the hull `F` for every minimizer (`None9 H`). The hulls to which it does not apply are the list `HH`. -/

noncomputable section
namespace T21.Gen
open Finset T21.Hull27 CaseGeometry T21.Cls

/-- `H` excludes hulls of minimizers. -/
def None9 (H : ℕ → ℕ → Bool) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 8) → ∀ F D, H F D = true → darts 38 F 0 = true →
  ¬Fit A.atlas F ∧ ¬Fit (flip A.atlas) F

theorem flip2 (T : Atlas) (s : Label → ℕ) {C : Gen.Cls} {N : List ℕ} (I : Input T s C N) {H : ℕ → ℕ → Bool} {D : List Gen.Cls} {HH nH : ℕ}
    (h : Search (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) C N) (good : goodHulls HH nH 0 = true) (val : ∀ E ∈ D, Valid T E)
    (no : ∀ F D, H F D = true → darts 38 F 0 = true → ¬Fit T F ∧ ¬Fit (flip T) F) : ∃ k < nH, Fit T (hullAt HH k) ∨ Fit (flip T) (hullAt HH k) := by
  have s1 := sumJ_ok I.cap I.sphere.toRegular I.ctx.reg val
  have s2 := sumJ_ok (T := Gen.flip T) I.flip.cap I.flip.sphere.toRegular I.flip.ctx.reg fun C hC => Valid.flip I (val C hC)
  exact list_ok good I.ctx fun a b => h T s I (s1.or ((nineJ_ok fun F D e g => (no F D e g).1).or a)) (s2.or ((nineJ_ok fun F D e g => (no F D e g).2).or b))

/-- **A searched class** -/
theorem search_nine (h07 : Known) {H : ℕ → ℕ → Bool} {HH nH n5 n6 a b B : ℕ} {n K : ℕ → ℕ} {C : CD} {O : List ℕ} {t : Tr} {D : List Gen.Cls}
    (h : Search (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) ⟨B, t⟩ [a, n5, n6, b]) (good : goodHulls HH nH 0 = true)
    (S : Slack C O n K a b B t) (e1 : n5 = n 1) (e2 : n6 = n 2) (no : None9 H)
    (val : ∀ E ∈ D, ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b → Valid A.atlas E) :
    Among HH nH a b := fun Y hY A h7 ha hb => by
  subst e1 e2
  exact flip2 _ _ (S.input h07 hY A h7 ha hb) h good (fun E hE => val E hE Y hY A h7 ha hb) (no Y hY A (fun v => (h7 v).trans (by norm_num)))

/-- **A class that is listed without a table**; the hulls that the test for one hull excludes are left out of the list. -/
theorem free_nine (h07 : Known) {H : ℕ → ℕ → Bool} {HH nH n5 n6 a b : ℕ} (h : Search (orJ (nineJ H) (hullJ HH nH)) free [a, n5, n6, b])
    (good : goodHulls HH nH 0 = true) (e5 : n5 + 2 * a = 12 + b) (e6 : n6 + 2 * b = 9 + a) (no : None9 H) :
    Among HH nH a b := fun Y hY A h7 ha hb => by
  have I := free_input h07 hY A h7 ha hb e5 e6
  have no := no Y hY A (fun v => (h7 v).trans (by norm_num))
  exact list_ok good I.ctx fun a b => h _ _ I ((nineJ_ok fun F D e g => (no F D e g).1).or a) ((nineJ_ok fun F D e g => (no F D e g).2).or b)

end T21.Gen
#print axioms T21.Gen.free_nine
#print axioms T21.Gen.search_nine
