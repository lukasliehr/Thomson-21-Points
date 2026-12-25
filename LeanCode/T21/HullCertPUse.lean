import T21.HullCertPLib
import T21.GenHull

/-! # The priced test for the hulls of the list `T21.Gen.HL` -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Cls

/-- the threshold from one comparison of integers -/
theorem th_ok {C : Dat} {th : ℕ} (h : 64 * 1048576 * 791283245 + 64 * (159383400 * 1000000 + 6283186 * (21 * C.m)) + 21000000 * Face.K.sum C.H ≤
    64 * th + 441000000 * C.H.getD 0 0) : ThOK C th := by
  have h' : (64 * 1048576 * 791283245 + 64 * (159383400 * 1000000 + 6283186 * (21 * C.m)) + 21000000 * (Face.K.sum C.H : ℕ) : ℝ) ≤
    64 * th + 441000000 * (C.H.getD 0 0 : ℕ) := by exact_mod_cast h
  unfold ThOK Face.e0 T21.U
  generalize ((Face.K.sum C.H : ℕ) : ℝ) = s at *
  generalize ((C.H.getD 0 0 : ℕ) : ℝ) = t at *
  norm_num at h' ⊢
  linarith

theorem block_hullAt (HH k : ℕ) : block 912 HH k = Gen.hullAt HH k := by rw [block_eq, Gen.hullAt_eq]; rfl

/-- the hulls with the numbers `l` of the list `HH` -/
theorem no_hulls (h07 : Known) {C : Dat} (ok : C.OK) {P n th : ℕ} (lib : LibOK C P n) (hth : ThOK C th) {HH nH DD i : ℕ} {l : List ℕ}
    (good : Gen.goodHulls HH nH 0 = true) (lt : ∀ k ∈ l, k < nH) (h : allL (hullAt1 P n C.T.d th HH DD) l i = true) :
    ∀ k ∈ l, Gen.NoHull (Gen.hullAt HH k) := by
  intro k hk Y hY A _ fit
  have d := Gen.goodHulls_ok good k (Nat.zero_le _) (by have := lt k hk; omega)
  rw [← block_hullAt] at d fit
  exact hulls_none h07 ok lib hth h k hk d Y hY A fit
end T21.HC1
#print axioms T21.HC1.no_hulls
