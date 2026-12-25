import T21.HullCertClass
import T21.FaceConst
import T21.HullCertK

/-! # The kernel checks of `T21/HullCertK.lean` give the hypotheses of the theorems on nine labels -/
set_option Elab.async false
noncomputable section
namespace T21.HC1
open T21.Hull27 CaseGeometry T21.Gen T21.Face T21.Face.K

theorem mXk_eq : mXk = mX := by
  unfold mXk mX
  rw [show (18446744073709551616 - 2 ^ 58 : ℕ) = 18158513697557839872 by norm_num]
theorem bXk_eq : bXk = bX := rfl
theorem nineK_eq : nineK = nineG := rfl

/-- **The hulls of the mask `G` are impossible** (between `a` and `a + n`). -/
theorem _root_.T21.Gen.None9.maskK {H : ℕ → ℕ → Bool} (no : None9 H) {HH nH DD G o n a : ℕ} (good : goodHulls HH nH 0 = true) (le : a + n ≤ nH)
    (h : nineK H HH DD G o n a = true) : ∀ k, a ≤ k → k < a + n → G.testBit k = true → NoHull (hullAt HH k) := by
  rw [nineK_eq] at h; exact no.mask good le h

theorem base_ofK {C : Dat} {B n j : ℕ} (hS : nodeS C.p C.m C.T B n j = true) (hL : nodeL C.p C.m C.T B n j = true) : ∀ i, j ≤ i → i < j + n → Base C (typ B i) := by
  unfold nodeS at hS; unfold nodeL at hL
  rw [mXk_eq, bXk_eq] at hS hL
  exact base_of hS hL
end T21.HC1
#print axioms T21.Gen.None9.maskK
#print axioms T21.HC1.base_ofK
