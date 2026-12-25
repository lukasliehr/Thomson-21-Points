import T21.HullSignedAtlas
import T21.HullNeighborhoodCycle
namespace T21.CaseGeometry.Faceted
open Finset T21.TangentCircle
noncomputable section
variable {Y : Config} (A : Faceted Y)

theorem positive_closed (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (u : Label) (P : Label → Prop)
    (closed : ∀ x,A.atlas.edge x u → P x → P (A.atlas.turn x u)) :
    ∀ x y,triangle A.mask u x y → P x → P y := by
  classical
  let N := A.neighbors u
  have incoming (x : N) : adjacent A.mask x.val u=true :=
    (A.mask_sym ..).trans ((A.neighbor_iff ..).mp x.2)
  have current (x : N) := A.next_spec (A.positive_exists hy hh cap facial (incoming x))
  let go (x : N) : N := ⟨A.nextLabel x.val u,(A.neighbor_iff ..).mpr (current x).1.2.2.2.2.1⟩
  have inv (x : N) : A.nextLabel u (go x).val = x.val := by
    have t := A.positive_rotate (current x)
    exact A.unique_next (A.positive_exists hy hh cap facial t.1.2.2.2.1) t
  have inject : Function.Injective go := by
    intro x y same
    apply Subtype.ext
    rw [←inv x,←inv y,same]
  let perm := Equiv.ofBijective go (Finite.injective_iff_bijective.mp inject)
  have back := permutation_backward perm (fun i => P i.val) (fun x => closed x.val (incoming x))
  intro x y t px
  have rot : triangle A.mask x u y :=
    ⟨t.1.symm,t.2.2.1.symm,t.2.1.symm,(A.mask_sym ..).trans t.2.2.2.1,
     (A.mask_sym ..).trans t.2.2.2.2.2,(A.mask_sym ..).trans t.2.2.2.2.1⟩
  rcases A.face_or_reverse hy hh cap facial rot with f|g
  · have step := A.unique_next (A.positive_exists hy hh cap facial rot.2.2.2.1) f
    rw [←step]
    exact closed x rot.2.2.2.1 px
  · let v : N := ⟨y,(A.neighbor_iff ..).mpr rot.2.2.2.2.1⟩
    have step := A.unique_next (A.positive_exists hy hh cap facial g.1.2.2.2.1) g
    apply back v
    change P (A.nextLabel y u)
    rwa [step]

theorem local_cycle (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles) :
    A.atlas.LocalCycle := by
  classical
  intro i P step x hx px y hy'
  obtain ⟨F⟩ := tangent_frame (Y i) (hy.2 i)
  let N := A.neighbors i
  haveI : Nonempty ↥N := (A.neighbors_nonempty hy hh cap i).to_subtype
  have existsNext (j : N) := A.short_successor hy hh cap facial F ((A.neighbor_iff ..).mp j.2)
  let winner (j : N) := Classical.choose (existsNext j)
  have win (j : N) : triangle A.mask i j.val (winner j) ∧ turn F j.val (winner j)<Real.pi :=
    (Classical.choose_spec (existsNext j)).1
  let next (j : N) : N := ⟨winner j,(A.neighbor_iff ..).mpr ((A.mask_sym ..).trans (win j).1.2.2.2.2.2)⟩
  let arg (j : N) := az F j.val
  have inj : Function.Injective arg := fun a b same => Subtype.ext (A.azimuth_injective hy hh cap F
    ((A.neighbor_iff ..).mp a.2) ((A.neighbor_iff ..).mp b.2) same)
  have ne (j : N) : next j≠j := fun eq => (win j).1.2.1 (congrArg Subtype.val eq).symm
  have low (j k : N) (jk : j≠k) : gap (arg j) (arg (next j)) ≤ gap (arg j) (arg k) := by
    have t := (win j).1
    exact A.minimal_short hy hh cap F (facial (triangle_in_faces A.mask_sym t)) t.1 t.2.2.1.symm t.2.1 (win j).2
      ((A.neighbor_iff ..).mp k.2) (fun eq => jk (Subtype.ext eq))
  let j : N := ⟨x,(A.neighbor_iff ..).mpr ((A.mask_sym ..).trans hx)⟩
  let k : N := ⟨y,(A.neighbor_iff ..).mpr ((A.mask_sym ..).trans hy')⟩
  exact closed_cycle arg inj (fun _ => Complex.arg_mem_Ioc _) next ne low (fun v => P v.val)
    (fun b => A.positive_closed hy hh cap facial i P step _ _ (win b).1) (a:=j) px k

theorem regular (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (deg : ∀ i,4≤(A.atlas.nbr i).card) : A.atlas.Regular :=
  ⟨fun {_ _} e => (A.mask_sym ..).trans e,fun {_ _} e => ((A.edge ..).mp e).1,deg,
   A.local_cycle hy hh cap facial,fun x y e => .inl (A.pure_atlas hy hh cap facial x y e),
   A.full_atlas hy hh cap facial⟩

end
end T21.CaseGeometry.Faceted
