import T21.HullCertPKernel
import T21.HullCertTab
import T21.FaceRaw

/-! # What the kernel evaluates in the nine-label certificates, without Mathlib

`nineK` is `HC1.nineG` (`T21/HullCertClass.lean`), `mXk`, `bXk` are `mX`, `bX` of `T21/FaceConst.lean`, `nodeS`, `nodeL` are the checks of `HC1.base_of` (`T21/HullCertLib.lean`).
The files with data and checks import this module only (0.4 s instead of 4 s, 400 instead of 14,800 files); `T21/HullCertKUse.lean` joins the results to the theorems. -/
set_option Elab.async false
noncomputable section
namespace T21.HC1

open T21.Face T21.Face.K

/-- the hulls `a, …, a + n - 1` with a bit in the mask `G` pass the test `H`; `DD`: data (912 bits each), the first for the hull `o` -/
def nineK (H : Nat → Nat → Bool) (HH DD G o n a : Nat) : Bool :=
  allN (fun k => Bool.rec true (T21.Cls.force (block 912 HH k) fun F => T21.Cls.force (block 912 DD (k - o)) fun D => H F D) (bitN G k)) n a

def mXk : Nat := Nat.mul 18158513697557839872 (geo 18446744073709551616 61)
def bXk : Nat := Nat.pred (Nat.pow 18446744073709551616 61)
/-- the types `j, …, j + n - 1` of `B` at the nodes, functions with a small argument -/
def nodeS (p : Pr) (m : Nat) (T : Tab) (B n j : Nat) : Bool := mkS T B n j fun l => allS p m rawS cfS c40 mXk bXk top40 l
/-- the types `j, …, j + n - 1` of `B` at the nodes, functions with a large argument -/
def nodeL (p : Pr) (m : Nat) (T : Tab) (B n j : Nat) : Bool := mkL T B n j fun l => allL' p m rawL cfL c40 c21 mXk bXk W0 rp61 top61 l
end T21.HC1
