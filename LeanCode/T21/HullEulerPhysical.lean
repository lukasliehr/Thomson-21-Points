import T21.HullEulerColors
import T21.HullEulerSectors
import T21.HullMeshConnected
namespace T21.CaseGeometry.Faceted
open Finset
open scoped Classical
noncomputable section

variable {Y : Config} (A : Faceted Y)
abbrev Half := Hull27.Ends A.atlas
def color (v : V) (d : A.Half) : Bool := decide (0<sideMap (Y d.val.1) (Y d.val.2) v)
theorem as_positive (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (d : A.Half) : A.positiveFace d.val.1 d.val.2 (A.atlas.turn d.val.1 d.val.2) :=
  A.next_spec (A.positive_exists hy hh cap facial d.property)

theorem runs_positive (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (r : A.atlas.Regular) (v : V) (d e : A.Half)
    (src : d.val.1=e.val.1)
    (hd : r.runs (A.color v) true d=1) (he : r.runs (A.color v) true e=1) : d=e := by
  have hp := A.pure_atlas hy hh cap facial
  have one (f : A.Half) (ok : r.runs (A.color v) true f=1) :
      hitSector (Y:=Y) v f.val.1 f.val.2 (A.atlas.turn f.val.1 f.val.2) := by
    simpa only [Hull27.Atlas.Regular.runs,color,hitSector,r.advance_twice hp,decide_eq_true_iff,
      ite_eq_left_iff,zero_ne_one,imp_false,not_not] using ok
  have p := A.as_positive hy hh cap facial d
  have q := A.as_positive hy hh cap facial e
  have a := one d hd; have b := one e he
  refine r.tile_source_unique hp d e ?_ src
  unfold Hull27.Atlas.tile
  rw [←src] at q b ⊢
  exact A.unique_sector hy hh cap facial p q a b

theorem complete_positive (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (r : A.atlas.Regular) (v : V) (vn : v≠0) (gen : A.Generic v) :
    ∃ d, r.complete (A.color v) true d=1 := by
  have hp := A.pure_atlas hy hh cap facial
  obtain ⟨x,⟨hx,ray⟩,_⟩ := radial_unique hy hh cap (norm_smul_inv_norm (𝕜:=ℝ) vn)
  rw [A.boundary_tiles hy hh cap] at hx
  simp only [Set.mem_iUnion,exists_prop] at hx
  obtain ⟨s,hs,inside⟩ := hx
  have existsD : ∃ d : A.Half, A.atlas.tile d=s := by
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (A.tile_card hs)
    rcases A.face_or_reverse hy hh cap facial (A.tile_triangle ij ik jk hs) with f|g
    · refine ⟨⟨(i,j),f.1.2.2.2.1⟩,?_⟩
      change ({i,j,A.nextLabel i j}:Finset Label)=_
      rw [A.unique_next (A.positive_exists hy hh cap facial f.1.2.2.2.1) f]
    · refine ⟨⟨(k,j),g.1.2.2.2.1⟩,?_⟩
      change ({k,j,A.nextLabel k j}:Finset Label)=_
      rw [A.unique_next (A.positive_exists hy hh cap facial g.1.2.2.2.1) g]
      ext t;simp only [mem_insert,mem_singleton];tauto
  obtain ⟨d,ds⟩ := existsD
  have pos (e : A.Half) (eq : A.atlas.tile e=s) : A.color v e=true := by
    have member : x∈geomCell Y {e.val.1,e.val.2,A.atlas.turn e.val.1 e.val.2} := by
      change x ∈ geomCell Y (A.atlas.tile e);rwa [eq]
    have p := A.as_positive hy hh cap facial e
    have positive := nonneg_of_mul_nonneg_right (side_product Y _ _ _ member) p.2
    let g := sideMap (Y e.val.1) (Y e.val.2)
    have rayEq : ‖x‖⁻¹*g x=‖v‖⁻¹*g v := by
      have ev := congrArg g ray
      simp only [map_smul,smul_eq_mul] at ev
      exact ev
    have vz : 0≤g v := nonneg_of_mul_nonneg_right
      (rayEq ▸ (mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) positive)) (inv_pos.mpr (norm_pos_iff.mpr vn))
    exact decide_eq_true (lt_of_le_of_ne vz (Ne.symm (gen _ _ e.2)))
  refine ⟨d,if_pos ⟨pos d ds,pos _ ((r.advances_face hp d).trans ds),?_⟩⟩
  exact pos _ ((r.advances_face hp _).trans ((r.advances_face hp d).trans ds))

theorem sphere_counts (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (deg : ∀ i,4≤(A.atlas.nbr i).card) :
    A.atlas.Sphere ∧ (∑ i,(A.atlas.nbr i).card)=114 := by
  have hp := A.pure_atlas hy hh cap facial
  have r := A.regular hy hh cap facial deg
  have conn : Hull27.Linked (Hull27.relation A.atlas) (Hull27.support (Hull27.relation A.atlas)) := by
    rw [show Hull27.relation A.atlas=adjacent A.mask from funext fun i => funext (A.atlas_edges i)]
    exact A.connected_graph hy hh cap
  obtain ⟨v,vn,gen⟩ := A.generic_dir hy hh cap
  have negatives : A.Generic (-v) := by intro i j e;rw [map_neg];exact neg_ne_zero.mpr (gen _ _ e)
  have sign (d : A.Half) : A.color v d=false ↔ A.color (-v) d=true := by
    simp only [color,decide_eq_false_iff_not,decide_eq_true_eq,map_neg,neg_pos,not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left (gen _ _ d.property))
  apply r.sphere_of_darts hp conn
  apply r.upper_darts hp (A.color v)
  · intro b d e src hd he
    cases b
    · apply A.runs_positive hy hh cap facial r (-v) d e src
      · simpa only [Hull27.Atlas.Regular.runs,sign] using hd
      · simpa only [Hull27.Atlas.Regular.runs,sign] using he
    · exact A.runs_positive hy hh cap facial r v d e src hd he
  · intro b
    cases b
    · obtain ⟨d,ok⟩ := A.complete_positive hy hh cap facial r (-v) (neg_ne_zero.mpr vn) negatives
      exact ⟨d,by simpa only [Hull27.Atlas.Regular.complete,sign] using ok⟩
    · exact A.complete_positive hy hh cap facial r v vn gen

end
end T21.CaseGeometry.Faceted
