import T21.Minimizer
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Defs.Basic
import Mathlib.Tactic

/-! Packed graphs on 21 labels and the geometric objects attached to them.
Row `i` of a graph is the 32-bit word number `i` of the packed number. -/

namespace T21.Routing
def bytes (n i k : Nat) : Nat := (n >>> (8*i)) &&& ((1 <<< (8*k))-1)
end T21.Routing

namespace T21.Pair
open Routing
def adj (m i : Nat) := bytes m (4*i) 4
def PackedEdge (m : Nat) (i j : Fin 21) := (adj m i).testBit j = true
instance (m) (i j : Fin 21) : Decidable (PackedEdge m i j) := by unfold PackedEdge; infer_instance
def FitsRows (m : Nat) := ∀ i : Fin 21, adj m i < 2^21
end T21.Pair

namespace T21.Harmonic
open scoped RealInnerProductSpace
noncomputable def dot3 (x y : V) : ℝ := x 0*y 0+x 1*y 1+x 2*y 2
theorem dot3_inner (x y : V) : dot3 x y = inner ℝ x y := by
  simp only [dot3,PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
end T21.Harmonic

namespace T21.TwoFace
/-- The cosine term of a face at an edge, in inner products. -/
noncomputable def chi (p u v : ℝ) : ℝ := (1+p-u-v)/(2*Real.sqrt (1-u)*Real.sqrt (1-v))
end T21.TwoFace

namespace T21.CaseGeometry
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

abbrev Label := Fin 21
def product (Y : Label → V) (i j : Label) : ℝ := inner ℝ (Y i) (Y j)
def adjacent (m : ℕ) (i j : Label) : Bool := (T21.Pair.adj m i.val).testBit j.val
def triangle (m : ℕ) (i j k : Label) : Prop :=
  i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ adjacent m i j = true ∧ adjacent m j k = true ∧ adjacent m k i = true
instance (m) (i j k) : Decidable (triangle m i j k) := by unfold triangle; infer_instance
def faces (m : ℕ) : Finset (Finset Label) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ i ∈ s, ∀ j ∈ s, i ≠ j → adjacent m i j = true
def geomCell (Y : Label → V) (s : Finset Label) : Set V := convexHull ℝ (Y '' (s : Set Label))
def angle (u v w : ℝ) := Real.arccos ((u-v*w)/Real.sqrt ((1-v^2)*(1-w^2)))
def supportPoly (u v w h : ℝ) := 1-u^2-v^2-w^2+2*u*v*w-(2*h^2/(1-h^2))*(1-u)*(1-v)*(1-w)

end
end T21.CaseGeometry
