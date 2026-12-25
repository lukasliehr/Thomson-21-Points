import T21.NearKer

/-! # Kernel test: the bounds of a hull are covered by boxes -/
namespace T21.Near.K
open T21.Face.K T21.One.K T21.Cov.K

/-- A cover of a table by boxes: a leaf is a box with a relabelling, a node divides the interval of the product of the pair `i, j` (`j < i`) at `v`. -/
inductive Bt where
  | lf (k : Nat) (m : Au)
  | nd (i j v : Nat) (x y : Bt)
noncomputable def cvB (Bs : List (List (Nat × Nat))) : Bt → Nat → Nat → Bool
  | .lf k m, lo, hi => boxK ⟨lo, hi⟩ m (List.getD Bs k []) && Nat.blt k (List.length Bs)
  | .nd i j v x y, lo, hi => ((Nat.blt i 21 && Nat.blt j i) && Nat.blt v 4294967296) &&
      ((force (pt hi (pix i j) v) fun h => cvB Bs x lo h) && force (pt lo (pix i j) v) fun l => cvB Bs y l hi)
end T21.Near.K
