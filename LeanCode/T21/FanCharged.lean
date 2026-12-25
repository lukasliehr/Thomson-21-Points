import T21.FanShort
import T21.FanFrame

/-! Every charged edge of the hull satisfies the convexity assumption of `opposite_unique`, hence S24c: the short edges by `FanShort`, the long ones by
`FanFrame` and the energy estimate `Long.NoData`. -/

namespace T21
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem charged_convex (nd : Long.NoData) (h7 : S07) (h11 : S11) (h19 : S19) {Y : Config} (hy : minimizes Y) (A : Faceted Y) {i j k l : Label}
    (kl : k ≠ l) (t1 : {i, j, k} ∈ A.tiles) (t2 : {i, j, l} ∈ A.tiles) (ch : Charged Y i j k l) :
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y i) (Y j) (Y k) + |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y i) (Y j) (Y l) := by
  by_cases long : con% < chord Y i j
  · exact Long.convex nd hy h7 h11 h19 A kl t1 t2 long
  · exact short_convex h7 h19 hy A t1 t2 (not_lt.mp long) (ch.resolve_left long)

/-- The other end of the edge. -/
theorem charged_convex' (nd : Long.NoData) (h7 : S07) (h11 : S11) (h19 : S19) {Y : Config} (hy : minimizes Y) (A : Faceted Y) {i j k l : Label}
    (kl : k ≠ l) (t1 : {i, j, k} ∈ A.tiles) (t2 : {i, j, l} ∈ A.tiles) (ch : Charged Y i j k l) :
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y j) (Y i) (Y k) + |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y j) (Y i) (Y l) := by
  have sw {p : Label} (t : {i, j, p} ∈ A.tiles) : {j, i, p} ∈ A.tiles := by
    rwa [show ({j, i, p} : Finset Label) = {i, j, p} by ext; simp; tauto]
  have e : chord Y j i = chord Y i j := norm_sub_rev _ _
  have c : Charged Y j i k l := by
    unfold Charged at ch ⊢; rw [e]; exact ch.imp id fun h => by linarith
  have h := charged_convex nd h7 h11 h19 hy A kl (sw t1) (sw t2) c
  have s (p : Label) : |sideMap (Y j) (Y i) (Y p)| = |sideMap (Y i) (Y j) (Y p)| := by
    rw [show sideMap (Y j) (Y i) (Y p) = PhysicalFace.oriented (Y j) (Y i) (Y p) from rfl,
      show sideMap (Y i) (Y j) (Y p) = PhysicalFace.oriented (Y i) (Y j) (Y p) from rfl, ← abs_neg]
    congr 1; simp only [PhysicalFace.oriented, Matrix.det_fin_three]; simp; ring
  rwa [s, s] at h

/-- S24c, up to the energy estimate for a long edge. -/
theorem S24c_of' (nd : Long.NoData) (h7 : S07) (h11 : S11) (h19 : S19) : S24c := by
  intro Y hy A i j i' j' k l kl t1 t2 t3 t4 c c'
  exact opposite_unique A hy.1 (Fan.cap_of_S19 h19 hy) kl t1 t2 t3 t4 (charged_convex nd h7 h11 h19 hy A kl t1 t2 c)
    (charged_convex' nd h7 h11 h19 hy A kl t1 t2 c) (charged_convex nd h7 h11 h19 hy A kl t3 t4 c') (charged_convex' nd h7 h11 h19 hy A kl t3 t4 c')

end
end T21
#print axioms T21.S24c_of'
