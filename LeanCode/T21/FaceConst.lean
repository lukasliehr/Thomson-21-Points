import T21.FaceCheck
import T21.FaceRaw

/-! # The constants and the size of the tables -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace T21.Face
open K

theorem geo_mat (m : ℕ) : geo (18446744073709551616 ^ 40) m * geo 18446744073709551616 40 = mat m 40 fun _ _ => 1 := by
  rw [geo_one, geo_mul]
theorem geo_mat' (m : ℕ) : geo 18446744073709551616 (m * 40) = mat m 40 fun _ _ => 1 := geo_one _

theorem cn40 : CnP c40 40 where
  r := by show r40 = _; decide +kernel
  R := by show R40 = _; decide +kernel
  M := by show M40 = _; decide +kernel
  s := by show st40 = _; decide +kernel
  rp := by rw [← geo_mat]; show rp40 = _; decide +kernel
theorem cn21 : CnP c21 21 where
  r := by show r40 = _; decide +kernel
  R := by show R21 = _; decide +kernel
  M := by show M21 = _; decide +kernel
  s := by show st21 = _; decide +kernel
  rp := by rw [← geo_mat]; show rp21 = _; decide +kernel
theorem rp61_eq : rp61 = mat 61 40 fun _ _ => 1 := by rw [← geo_mat]; decide +kernel
/-- mask and bound for the vectors of the sides -/
noncomputable def mX : ℕ := Nat.mul (18446744073709551616 - 2 ^ 58) (geo 18446744073709551616 61)
noncomputable def bX : ℕ := Nat.pred (Nat.pow 18446744073709551616 61)
theorem constP : CP c40 c21 mX bX W0 top40 rp61 top61 where
  c := cn40
  c' := cn21
  mX := rfl
  bX := Nat.pred_lt_self (Nat.pow_pos (by norm_num))
  W := by decide +kernel
  top := by
    have : top40 = 9223372036854775808 * rp40 := by decide +kernel
    rw [this, show rp40 = _ from cn40.rp, mat_mul]
  rp' := rp61_eq
  top' := by
    have : top61 = 9223372036854775808 * rp61 := by decide +kernel
    rw [this, rp61_eq, mat_mul]

theorem tabS : TabP rawS cfS 40 40 := by
  refine tabP_of (mT := (18446744073709551616 - 2 ^ 36) * rp40) (bT := Nat.pred (Nat.pow 18446744073709551616 1600)) ?_
    (Nat.pred_lt_self (Nat.pow_pos (by norm_num))) (by decide +kernel) (by decide +kernel) rfl rfl
  rw [geo_mat', ← cn40.rp]; rfl
theorem tabL : TabP rawL cfL 21 61 := by
  refine tabP_of (mT := (18446744073709551616 - 2 ^ 36) * rp61) (bT := Nat.pred (Nat.pow 18446744073709551616 2440)) ?_
    (Nat.pred_lt_self (Nat.pow_pos (by norm_num))) (by decide +kernel) (by decide +kernel) rfl rfl
  rw [geo_mat', ← rp61_eq]
end T21.Face
#print axioms T21.Face.constP
#print axioms T21.Face.tabS
#print axioms T21.Face.tabL
