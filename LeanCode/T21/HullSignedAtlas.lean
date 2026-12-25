import T21.HullLinkSuccessor
import T21.GlobalAtlas
namespace T21.CaseGeometry
open Finset
noncomputable section
theorem side_reverse (a b c : V) : sideMap c b a = -sideMap a b c := by
  change PhysicalFace.oriented _ _ _ = -PhysicalFace.oriented _ _ _
  unfold PhysicalFace.oriented;ring
private theorem triangle_rot {m i j k} (t : triangle m i j k) : triangle m j k i :=
  ⟨t.2.1,t.2.2.1,t.1,t.2.2.2.2.1,t.2.2.2.2.2,t.2.2.2.1⟩
namespace Faceted
variable {Y : Config} (A : Faceted Y)
def positiveFace (x u y : Label) := triangle A.mask x u y ∧ 0<sideMap (Y x) (Y u) (Y y)
theorem positive_rotate {x u y : Label} (p : A.positiveFace x u y) : A.positiveFace u y x :=
  ⟨triangle_rot p.1,(side_cyclic ..).symm ▸ p.2⟩
def nextLabel (x u : Label) : Label := by
  classical exact if h : ∃ y,A.positiveFace x u y then h.choose else x
def atlas : Hull27.Atlas := ⟨fun x u => adjacent A.mask x u=true,A.nextLabel⟩

theorem atlas_edges (x y : Label) : Hull27.relation A.atlas x y=adjacent A.mask x y := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [Hull27.relation,decide_eq_true_eq]
  rfl

theorem positive_exists (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (facial : faces A.mask⊆A.tiles) {x u : Label} (edge : adjacent A.mask x u=true) : ∃! y,A.positiveFace x u y := by
  obtain ⟨xu,s,hs,xs,us⟩ := (A.edge ..).mp edge
  obtain ⟨k,xk,uk,rfl⟩ := third_of_tile (A.tile_card hs) xu xs us
  obtain ⟨l,xl,ul,kl,hl,sides⟩ := A.other_side hy hh cap hs xu xk uk
  have ex : ∃ y,A.positiveFace x u y := by
    rcases mul_neg_iff.mp sides with s|s
    · exact ⟨k,A.tile_triangle xu xk uk hs,s.1⟩
    · exact ⟨l,A.tile_triangle xu xl ul hl,s.2⟩
  obtain ⟨a,pa⟩ := ex
  refine ⟨a,pa,fun b pb => ?_⟩
  by_contra ba
  have ta := facial (triangle_in_faces A.mask_sym pa.1)
  have tb := facial (triangle_in_faces A.mask_sym pb.1)
  have opp := A.opposite_sides hy hh cap tb ta xu pb.1.2.2.1.symm pb.1.2.1 pa.1.2.2.1.symm pa.1.2.1 ba
  exact (mul_pos pb.2 pa.2).not_gt opp

theorem next_spec {x u : Label} (ex : ∃! y,A.positiveFace x u y) : A.positiveFace x u (A.nextLabel x u) := by
  classical
  simp only [nextLabel,dif_pos ex.exists]
  exact ex.exists.choose_spec

theorem unique_next {x u y : Label} (ex : ∃! z,A.positiveFace x u z) (p : A.positiveFace x u y) : A.nextLabel x u=y :=
  ex.unique (A.next_spec ex) p

theorem face_turn (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (facial : faces A.mask⊆A.tiles) {x u y : Label} (face : A.positiveFace x u y) : A.atlas.Tri x u y := by
  have arc {a b c : Label} (p : A.positiveFace a b c) : A.atlas.Arc a b c :=
    ⟨p.1.2.2.2.1,A.unique_next (A.positive_exists hy hh cap facial p.1.2.2.2.1) p⟩
  exact ⟨arc face,arc (A.positive_rotate face),arc (A.positive_rotate (A.positive_rotate face))⟩

theorem pure_atlas (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (facial : faces A.mask⊆A.tiles) : A.atlas.Pure := by
  intro x u e
  have p := A.next_spec (A.positive_exists hy hh cap facial e)
  exact ⟨_,A.face_turn hy hh cap facial p⟩

theorem face_or_reverse (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (facial : faces A.mask⊆A.tiles) {i j k : Label} (t : triangle A.mask i j k) :
    A.positiveFace i j k ∨ A.positiveFace k j i := by
  have nz := A.side_nonzero hy hh cap (facial (triangle_in_faces A.mask_sym t)) t.1 t.2.2.1.symm t.2.1
  rcases lt_or_gt_of_ne nz with low|high
  · right
    obtain ⟨ij,jk,ki,ab,bc,ca⟩ := t
    refine ⟨⟨jk.symm,ij.symm,ki.symm,(A.mask_sym ..).trans bc,(A.mask_sym ..).trans ab,(A.mask_sym ..).trans ca⟩,?_⟩
    rw [side_reverse]; exact neg_pos.mpr low
  · exact Or.inl ⟨t,high⟩

theorem full_atlas (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (facial : faces A.mask⊆A.tiles) : A.atlas.Full := by
  intro x u y e f g
  have ne {a b} (z : A.atlas.edge a b) := ((A.edge ..).mp z).1
  rcases A.face_or_reverse hy hh cap facial (show triangle A.mask x u y from ⟨ne e,ne f,ne g,e,f,g⟩) with a|b
  · exact .inl (A.face_turn hy hh cap facial a)
  · exact .inr (A.face_turn hy hh cap facial b)

end Faceted
end
end T21.CaseGeometry
