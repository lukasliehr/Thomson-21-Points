import T21.UTrace
import T21.UEq0
import T21.UEq1
import T21.UEq2
import T21.UEq3
import T21.UEq4
import T21.UEq5
import T21.UEq6
import T21.UEq7
import T21.UEq8
import T21.UEq9
import T21.UEq10
import T21.UEq11
import T21.UEq12
import T21.UEq13
import T21.UEq14
namespace T21.Ref.Cell.K.UTrace
theorem check_eq_traces (D : RegDat) (A : T.ProofData) : check D A = T.traces D A := by
  simp only [check,T.traces,seg0_eq,seg1_eq,seg2_eq,seg3_eq,seg4_eq,seg5_eq,seg6_eq,seg7_eq,seg8_eq,seg9_eq,seg10_eq,seg11_eq,seg12_eq,seg13_eq,seg14_eq]
  let f := T.rowOK D A
  have j16 := asc_join f 0 16 16
  change (asc f 0 16 && asc f 16 16) = asc f 0 32 at j16
  rw [Bool.and_assoc _ (asc f 0 16) (asc f 16 16),j16]
  have j32 := asc_join f 0 32 16
  change (asc f 0 32 && asc f 32 16) = asc f 0 48 at j32
  rw [Bool.and_assoc _ (asc f 0 32) (asc f 32 16),j32]
  have j48 := asc_join f 0 48 16
  change (asc f 0 48 && asc f 48 16) = asc f 0 64 at j48
  rw [Bool.and_assoc _ (asc f 0 48) (asc f 48 16),j48]
  have j64 := asc_join f 0 64 16
  change (asc f 0 64 && asc f 64 16) = asc f 0 80 at j64
  rw [Bool.and_assoc _ (asc f 0 64) (asc f 64 16),j64]
  have j80 := asc_join f 0 80 16
  change (asc f 0 80 && asc f 80 16) = asc f 0 96 at j80
  rw [Bool.and_assoc _ (asc f 0 80) (asc f 80 16),j80]
  have j96 := asc_join f 0 96 16
  change (asc f 0 96 && asc f 96 16) = asc f 0 112 at j96
  rw [Bool.and_assoc _ (asc f 0 96) (asc f 96 16),j96]
  have j112 := asc_join f 0 112 16
  change (asc f 0 112 && asc f 112 16) = asc f 0 128 at j112
  rw [Bool.and_assoc _ (asc f 0 112) (asc f 112 16),j112]
  have j128 := asc_join f 0 128 16
  change (asc f 0 128 && asc f 128 16) = asc f 0 144 at j128
  rw [Bool.and_assoc _ (asc f 0 128) (asc f 128 16),j128]
  have j144 := asc_join f 0 144 16
  change (asc f 0 144 && asc f 144 16) = asc f 0 160 at j144
  rw [Bool.and_assoc _ (asc f 0 144) (asc f 144 16),j144]
  have j160 := asc_join f 0 160 16
  change (asc f 0 160 && asc f 160 16) = asc f 0 176 at j160
  rw [Bool.and_assoc _ (asc f 0 160) (asc f 160 16),j160]
  have j176 := asc_join f 0 176 16
  change (asc f 0 176 && asc f 176 16) = asc f 0 192 at j176
  rw [Bool.and_assoc _ (asc f 0 176) (asc f 176 16),j176]
  have j192 := asc_join f 0 192 16
  change (asc f 0 192 && asc f 192 16) = asc f 0 208 at j192
  rw [Bool.and_assoc _ (asc f 0 192) (asc f 192 16),j192]
  have j208 := asc_join f 0 208 16
  change (asc f 0 208 && asc f 208 16) = asc f 0 224 at j208
  rw [Bool.and_assoc _ (asc f 0 208) (asc f 208 16),j208]
  have j224 := asc_join f 0 224 7
  change (asc f 0 224 && asc f 224 7) = asc f 0 231 at j224
  rw [Bool.and_assoc _ (asc f 0 224) (asc f 224 7),j224]
  exact congrArg (fun z => T21.Pd.pd (par 231) A.Q && z) (asc_al f 231)
end T21.Ref.Cell.K.UTrace
#print axioms T21.Ref.Cell.K.UTrace.check_eq_traces
