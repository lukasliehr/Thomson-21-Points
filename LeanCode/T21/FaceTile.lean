import T21.FanPlane
import T21.HullCliqueTile
import T21.TwoBound
import T21.PhysicalPairedFace

/-! # Facts about edges and tiles of the hull that the one-hull inequality uses

The same statements are in `T21/FanEdge.lean`; this copy keeps the files `Face*`, `Class*`, `Gen*`, ... independent of the proof of S15. -/

namespace T21.Face
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem chord_sq {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) : chord Y i j ^ 2 = 2 - 2 * ⟪Y i, Y j⟫ := by
  rw [chord, norm_sub_sq_real, hy, hy]; ring

theorem mem_common {Y : Config} {i j k : Label} : k ∈ common Y i j ↔ Contact Y i k ∧ Contact Y j k := by
  classical simp [common]

/-- The neighbours of a vertex form one cycle: a property that passes along the faces at `i` holds for all of them. -/
theorem link_closed {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y cap%) (fac : faces A.mask ⊆ A.tiles)
    (i : Label) (P : Label → Prop) (step : ∀ x y, triangle A.mask i x y → P x → P y) {x : Label} (hx : A.Edge i x)
    (px : P x) : ∀ y, A.Edge i y → P y := by
  intro y hy'
  have s := A.mask_sym
  refine A.local_cycle hy (by norm_num) cap fac i P (fun z hz pz => ?_) x ((s x i).trans hx) px y ((s y i).trans hy')
  have t := (A.next_spec (A.positive_exists hy (by norm_num) cap fac hz)).1
  exact step z _ ⟨t.1.symm, t.2.2.1.symm, t.2.1.symm, (s _ _).trans t.2.2.2.1, (s _ _).trans t.2.2.2.2.2, (s _ _).trans t.2.2.2.2.1⟩ pz

/-- The two ends of a hull edge are close when the hull contains a large ball. -/
theorem edge_inner {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y cap%) (fac : faces A.mask ⊆ A.tiles)
    {h : ℝ} (h0 : 0 ≤ h) (top : Cap Y h) {i j : Label} (e : A.Edge i j) : 2 * h ^ 2 - 1 < ⟪Y i, Y j⟫ := by
  have two := A.two_incident hy (by norm_num) cap fac i j e
  obtain ⟨k, hk⟩ := card_pos.mp (by rw [two]; norm_num : 0 < (univ.filter fun z => triangle A.mask i j z).card)
  have t := fac (triangle_in_faces A.mask_sym (mem_filter.mp hk).2)
  obtain ⟨n, s, hn, hs, on, -⟩ := A.tile_plane top t
  exact edge_product_of_support hn (hy.2 i) (hy.2 j) h0 (hs.trans_eq (on i (by simp)).symm) (hs.trans_eq (on j (by simp)).symm)

/-- Distinct corners of a tile. -/
theorem tile_ne {Y : Config} (A : Faceted Y) {i j k : Label} (t : {i, j, k} ∈ A.tiles) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have c := A.tile_card t
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := card_le_two (a := i) (b := k); simp at c; omega
  · have := card_le_two (a := i) (b := j)
    rw [show ({i, j, i} : Finset Label) = {i, j} by ext; simp; tauto] at c; omega
  · have := card_le_two (a := i) (b := j); simp at c; omega

end
end T21.Face
