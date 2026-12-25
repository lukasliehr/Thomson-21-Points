import T21.HullLinkCycle
import T21.HullMeshConnected
namespace T21.CaseGeometry.Faceted
open Finset
noncomputable section
variable {Y : Config} (A : Faceted Y)

def common (i j : Label) := univ.filter (fun k => triangle A.mask i j k)
theorem incident_labels (i j k : Label) :
    k ∈ A.common i j ↔ triangle A.mask i j k := by simp [common]

theorem nbr_eq (i : Label) : A.atlas.nbr i=A.neighbors i := by
  ext j
  rw [Hull27.Atlas.mem_nbr,A.neighbor_iff];rfl

theorem small_clique (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (i : Label) (small : (A.neighbors i).card ≤ 3) :
    let S := insert i (A.neighbors i)
    S.card=4 ∧ ∀ j∈S,∀ k∈S,j≠k → adjacent A.mask j k=true := by
  let N := A.neighbors i
  have cover (j) (hj : j∈N) : N.erase j = A.common i j := by
    have two : (A.common i j).card=2 := A.two_incident hy hh cap facial _ _ ((A.neighbor_iff ..).mp hj)
    symm
    apply eq_of_subset_of_card_le
    · intro k hk
      have tri := (A.incident_labels ..).mp hk
      exact mem_erase.mpr ⟨tri.2.1.symm,(A.neighbor_iff ..).mpr ((A.mask_sym ..).trans tri.2.2.2.2.2)⟩
    · rw [card_erase_of_mem hj,two]
      change N.card≤3 at small; omega
  obtain ⟨x,hx⟩ := A.neighbors_nonempty hy hh cap i
  have sz : N.card=3 := by
    have e := congrArg Finset.card (cover x hx)
    rw [card_erase_of_mem hx,common,A.two_incident hy hh cap facial i x ((A.neighbor_iff ..).mp hx)] at e
    dsimp [N];omega
  have outside : i∉N := fun hi => Bool.false_ne_true ((A.mask_loop i).symm.trans ((A.neighbor_iff ..).mp hi))
  refine ⟨?_,?_⟩
  · change (insert i N).card=4
    rw [card_insert_of_notMem outside,sz]
  · intro j hj k hk jk
    rcases mem_insert.mp hj with rfl|a <;> rcases mem_insert.mp hk with rfl|b
    · contradiction
    · exact (A.neighbor_iff ..).mp b
    · exact (A.mask_sym ..).trans ((A.neighbor_iff ..).mp a)
    · have hit := (cover j a) ▸ (show k∈N.erase j from mem_erase.mpr ⟨jk.symm,b⟩)
      exact ((A.incident_labels ..).mp hit).2.2.2.2.1

theorem lower_degree (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    (i : Label) : 4 ≤ (A.atlas.nbr i).card := by
  rw [A.nbr_eq]
  by_contra! small
  let S := insert i (A.neighbors i)
  obtain ⟨card,clique⟩ := A.small_clique hy hh cap facial i (by omega)
  change S.card=4 at card
  have internal (x u : Label) (hx : x∈S) (hu : u∈S) (e : adjacent A.mask x u=true) :
      A.atlas.turn x u∈S := by
    have xu := ((A.edge ..).mp e).1
    have rest : (S.erase x).erase u ⊆ A.common x u := by
      intro y mem
      obtain ⟨yu,mem⟩ := mem_erase.mp mem
      obtain ⟨yx,hy⟩ := mem_erase.mp mem
      exact (A.incident_labels ..).mpr ⟨xu,yu.symm,yx,e,clique _ hu _ hy yu.symm,clique _ hy _ hx yx⟩
    have copy := eq_of_subset_of_card_le rest (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨xu.symm,hu⟩),card_erase_of_mem hx,card]
      exact (A.two_incident hy hh cap facial x u e).le)
    have t := (A.next_spec (A.positive_exists hy hh cap facial e)).1
    have hit := (A.incident_labels ..).mpr t
    rw [← copy] at hit
    exact mem_of_mem_erase (mem_of_mem_erase hit)
  have cycle := A.local_cycle hy hh cap facial
  have closed : Hull27.ClosedOn (adjacent A.mask) (Hull27.support (adjacent A.mask)) (·∈S) := by
    intro u y _ _ uy hu
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(S.erase u).card by rw [card_erase_of_mem hu,card];decide)
    obtain ⟨xu,hx⟩ := mem_erase.mp hx
    exact cycle u (·∈S) (fun j edge hj => internal j u hj hu edge) x (clique _ hx _ hu xu) hx y ((A.mask_sym ..).trans uy)
  have present (x) : x∈Hull27.support (adjacent A.mask) := by
    obtain ⟨y,hy⟩ := A.neighbors_nonempty hy hh cap x
    exact Hull27.mem_support.mpr ⟨y,(A.neighbor_iff ..).mp hy⟩
  have eq : S=univ := eq_univ_of_forall fun j =>
    A.connected_graph hy hh cap _ closed i (present _) (mem_insert_self ..) j (present _)
  rw [eq,card_univ,Fintype.card_fin] at card
  contradiction

end
end T21.CaseGeometry.Faceted
