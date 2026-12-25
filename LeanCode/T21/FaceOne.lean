import T21.FaceUse
import T21.FaceOuter

/-! # The one-hull inequality for a single series -/
noncomputable section
namespace T21.Face
open Finset CaseGeometry K

/-- One series `H` for all pairs and one vector `b` for all side functions: 21 lanes of the long nodes, then 40 lanes of the short nodes.
`C` has the numbers `p, m, d`, the vectors `X` and the bounds `f` of the faces. -/
theorem hull_one (h07 : S07) (h11 : S11) (h15 : S15) (h19 : S19) (h23 : S23) (h24a : S24a) (h24c : S24c) {Y : Config} (hY : minimizes Y)
    (A : Faceted Y) {p : Pr} {m : ℕ} {d : Label → ℕ} {X : Label → Label → Label → ℕ} {f : Finset Label → ℝ} {H : List ℕ} {b : ℕ}
    (len : H.length ≤ 35) (side : Side (N := 70) p H (vS b) (vL b)) (out : Outer leg2 p H) (lam : m ≤ p.lam) (Xs : ∀ x y z, X x y z = X x z y)
    (edge : ∀ y z x x', x ≠ x' → {y, z, x} ∈ A.tiles → {y, z, x'} ∈ A.tiles →
      (chord Y y z ≤ con% → ∀ a < 40, lane (X x y z) (21 + a) + lane (X x' y z) (21 + a) ≤ 2 * lane b (21 + a)) ∧
      (con% < chord Y y z → ∀ a < 21, lane (X x y z) a + lane (X x' y z) a ≤ 2 * lane b a))
    (face : ∀ t ∈ A.tiles, ∃ x y z, t = {x, y, z} ∧ HC.Checked ⟨p, m, d, X, f, fun _ _ => H, fun _ _ => vS b, fun _ _ => vL b⟩ Y x y z) :
    e0 H + ∑ t ∈ A.tiles, f t - 2 * Real.pi * ∑ v, ((m : ℝ) / 2 ^ 20 + d v / 2 ^ 20) ≤ 2 * energy Y := by
  have ok : HC.OK leg2 70 ⟨p, m, d, X, f, fun _ _ => H, fun _ _ => vS b, fun _ _ => vL b⟩ Y A := {
    lam := lam
    Xs := Xs
    Hs := fun _ _ => rfl
    Bs := fun _ _ => ⟨rfl, rfl⟩
    side := fun _ _ _ => side
    outer := fun _ _ _ => out
    edge := fun y z x x' xx t t' => ⟨fun c a ha => by simp only [vS_get ha]; exact (edge y z x x' xx t t').1 c a ha,
      fun c a ha => by simp only [vL_get ha]; exact (edge y z x x' xx t t').2 c a ha⟩
    face := face }
  exact hull_bound tabs h07 h15 h19 hY A ok h11 h23 h24a h24c (single hY.1.2 len)
end T21.Face
#print axioms T21.Face.hull_one
