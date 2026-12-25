import T21.FanUnique

/-! A charged edge that is not long: its two faces satisfy the convexity assumption of `opposite_unique`. All inner products of different points are
below `.80155` (S07), so the four sides, whose products add up to more than `2.28 + c`, are all large. No energy is used. -/

namespace T21
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

namespace Unique
theorem conv {c u v P Q s t : ℝ} (c1 : 0 < 1 - c ^ 2) (s0 : s ≠ 0) (t0 : t ≠ 0)
    (hs : s ^ 2 = (1 - c ^ 2) * (1 - u ^ 2) - (P - c * u) ^ 2) (ht : t ^ 2 = (1 - c ^ 2) * (1 - v ^ 2) - (Q - c * v) ^ 2)
    (X : 0 < P - c * u) (h : 0 ≤ Q - c * v ∨ (1 - u ^ 2) * (Q - c * v) ^ 2 < (1 - v ^ 2) * (P - c * u) ^ 2) :
    0 < |t| * (P - c * u) + |s| * (Q - c * v) := by
  have s1 := abs_pos.mpr s0; have t1 := abs_pos.mpr t0
  rcases le_or_gt 0 (Q - c * v) with z | z
  · have := mul_pos t1 X; have := mul_nonneg s1.le z; linarith
  · have h := h.resolve_left (not_le.mpr z)
    by_contra! bad
    have a0 := mul_pos t1 X
    have le : |t| * (P - c * u) ≤ |s| * -(Q - c * v) := by linarith
    have sq := mul_self_le_mul_self a0.le le
    have e1 : |t| * (P - c * u) * (|t| * (P - c * u)) = t ^ 2 * (P - c * u) ^ 2 := by rw [← sq_abs t]; ring
    have e2 : |s| * -(Q - c * v) * (|s| * -(Q - c * v)) = s ^ 2 * (Q - c * v) ^ 2 := by rw [← sq_abs s]; ring
    rw [e1, e2, hs, ht] at sq
    have := mul_pos c1 (sub_pos.mpr h)
    linarith

/-- The two cosines (times the sines) at one end of a charged short edge: the larger one is positive and outweighs the other. `c` is the inner product of the
edge, `u, P` and `v, Q` those of the sides. `2.28 + c` comes from `charge%`: `8 - 2 (u + P + v + Q) < charge% + 2 - 2 c`. -/
theorem short_num {c u v P Q : ℝ} (c0 : 0.4798 ≤ c) (c1 : c < 0.80155) (u0 : u < 0.80155) (v0 : v < 0.80155) (P0 : P < 0.80155) (Q0 : Q < 0.80155)
    (h : 2.28 + c < u + P + v + Q) (le : Q - c * v ≤ P - c * u) :
    0 < P - c * u ∧ (0 ≤ Q - c * v ∨ (1 - u ^ 2) * (Q - c * v) ^ 2 < (1 - v ^ 2) * (P - c * u) ^ 2) := by
  have a := mul_nonneg (by linarith : 0 ≤ 1 + c) (by linarith : 0 ≤ 1.6031 - u - v)
  have s : 0.1934 < (P - c * u) + (Q - c * v) := by nlinarith only [a, h, c1]
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt 0 (Q - c * v) with z | z
  · exact .inl z
  · right
    have b := mul_nonneg (by linarith : 0 ≤ 1 + c) (by linarith : 0 ≤ 0.80155 - v)
    have q : -0.0295 < Q - c * v := by nlinarith only [b, h, c0, u0, P0]
    have v1 : 0.355 < v := by linarith
    have q2 : (Q - c * v) ^ 2 ≤ 0.0009 := by nlinarith only [q, z]
    have p2 : 0.037 ≤ (P - c * u) ^ 2 := by nlinarith only [s, z]
    have l : (1 - u ^ 2) * (Q - c * v) ^ 2 ≤ (Q - c * v) ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg u) (sq_nonneg (Q - c * v))]
    have w : 0.35 ≤ 1 - v ^ 2 := by nlinarith only [v0, v1]
    have r : 0.35 * 0.037 ≤ (1 - v ^ 2) * (P - c * u) ^ 2 := mul_le_mul w p2 (by norm_num) (by linarith)
    linarith

/-- The square of the side determinant, seen from the first point. -/
theorem side_sq {a b p : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    sideMap a b p ^ 2 = (1 - ⟪a, b⟫ ^ 2) * (1 - ⟪a, p⟫ ^ 2) - (⟪b, p⟫ - ⟪a, b⟫ * ⟪a, p⟫) ^ 2 := by
  have e : sideMap a b p = PhysicalFace.oriented a b p := rfl
  rw [e, PhysicalFace.oriented_sq _ _ _ ha hb hp]; ring

/-- Both orders of the two opposite points. -/
theorem short_conv {c u v P Q s t : ℝ} (c0 : 0.4798 ≤ c) (c1 : c < 0.80155) (u0 : u < 0.80155) (v0 : v < 0.80155) (P0 : P < 0.80155) (Q0 : Q < 0.80155)
    (h : 2.28 + c < u + P + v + Q) (s0 : s ≠ 0) (t0 : t ≠ 0) (hs : s ^ 2 = (1 - c ^ 2) * (1 - u ^ 2) - (P - c * u) ^ 2)
    (ht : t ^ 2 = (1 - c ^ 2) * (1 - v ^ 2) - (Q - c * v) ^ 2) : 0 < |t| * (P - c * u) + |s| * (Q - c * v) := by
  have k : 0 < 1 - c ^ 2 := by nlinarith only [c0, c1]
  rcases le_total (Q - c * v) (P - c * u) with le | le
  · obtain ⟨x, z⟩ := short_num c0 c1 u0 v0 P0 Q0 h le
    exact conv k s0 t0 hs ht x z
  · obtain ⟨x, z⟩ := short_num c0 c1 v0 u0 Q0 P0 (by linarith) le
    have := conv k t0 s0 ht hs x z
    linarith
end Unique

/-- **A charged edge that is not long** is convex at its first end. -/
theorem short_convex (h7 : S07) (h19 : S19) {Y : Config} (hy : minimizes Y) (A : Faceted Y) {i j k l : Label}
    (t1 : {i, j, k} ∈ A.tiles) (t2 : {i, j, l} ∈ A.tiles) (sh : chord Y i j ≤ con%)
    (ch : chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2 < charge% + chord Y i j ^ 2) :
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y i) (Y j) (Y k) + |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y i) (Y j) (Y l) := by
  have cap := Fan.cap_of_S19 h19 hy
  have un := hy.1.2
  have n0 : (0 : ℝ) ≤ cap% := by norm_num
  obtain ⟨ij, ik, jk⟩ := tile_ne A t1
  obtain ⟨-, il, jl⟩ := tile_ne A t2
  have hi (a b : Label) (ab : a ≠ b) : ⟪Y a, Y b⟫ < 0.80155 := by
    have := chord_sq un a b; have := (h7 Y hy).2 a b ab; nlinarith
  have c0 : 0.4798 ≤ ⟪Y i, Y j⟫ := by
    have := chord_sq un i j; have : 0 ≤ chord Y i j := norm_nonneg _; nlinarith
  rw [chord_sq un, chord_sq un, chord_sq un, chord_sq un, chord_sq un] at ch
  exact Unique.short_conv c0 (hi i j ij) (hi i k ik) (hi i l il) (hi j k jk) (hi j l jl) (by linarith)
    (A.side_nonzero hy.1 n0 cap t1 ij ik jk) (A.side_nonzero hy.1 n0 cap t2 ij il jl)
    (Unique.side_sq (un i) (un j) (un k)) (Unique.side_sq (un i) (un j) (un l))

end
end T21
#print axioms T21.short_convex
