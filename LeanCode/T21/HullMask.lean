import T21.HullBoundaryTiles
import T21.Mask
import CAP.Core.PackedLemmas
namespace T21.CaseGeometry
open Finset
noncomputable section

def tileEdge (F : Finset (Finset Label)) (i j : Label) : Bool := by
  classical exact decide (i≠j ∧ ∃ t∈F,i∈t ∧ j∈t)
theorem tileEdge_true (F : Finset (Finset Label)) (i j : Label) :
    tileEdge F i j=true ↔ i≠j ∧ ∃ t∈F,i∈t ∧ j∈t := by classical simp [tileEdge]

def graphRow (E : Label → Label → Bool) (i : ℕ) :=
  CAP.packSum 1 21 (fun j => (E (Fin.ofNat 21 i) (Fin.ofNat 21 j)).toNat)
def graphWord (E : Label → Label → Bool) := CAP.packSum 32 21 (graphRow E)

private theorem rowSize (E : Label → Label → Bool) (i : ℕ) : graphRow E i < 2^21 := by
  apply (CAP.packSum_lt 1 21 _ _).trans_le (by decide : 2^(1*21) ≤ 2^21)
  intro j _
  cases E (Fin.ofNat 21 i) (Fin.ofNat 21 j) <;> decide

private theorem slot_eq_bits (E : Label → Label → Bool) (i : Label) :
    Pair.adj (graphWord E) i.val = graphRow E i.val := by
  have h := CAP.slot_packSum 32 21 (graphRow E) (fun j _ => (rowSize E j).trans_le (by decide)) i.val i.isLt
  change Routing.bytes (graphWord E) (4*i.val) 4 = _
  unfold Routing.bytes
  rw [show (8*(4*i.val))=32*i.val by omega]
  rw [show (1 <<< (8*4):ℕ)-1 = CAP.mask 32 by decide]
  exact h

theorem fits_graphWord (E : Label → Label → Bool) : Pair.FitsRows (graphWord E) :=
  fun i => (slot_eq_bits E i).trans_lt (rowSize E i.val)

theorem adjacent_graphWord (E : Label → Label → Bool) (i j : Label) :
    adjacent (graphWord E) i j = E i j := by
  unfold adjacent
  rw [slot_eq_bits]
  have f (t : Label) : Fin.ofNat 21 t.val=t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  have part := CAP.slot_packSum 1 21 (fun j => (E (Fin.ofNat 21 i.val) (Fin.ofNat 21 j)).toNat)
    (fun k _ => by cases E (Fin.ofNat 21 i.val) (Fin.ofNat 21 k) <;> decide) j.val j.isLt
  change CAP.slot 1 (graphRow E i.val) j.val = _ at part
  have bit := congrArg (fun n : ℕ => n.testBit 0) part
  have e : CAP.slot 1 (graphRow E i.val) j.val = ((graphRow E i.val) >>> j.val) &&& 1 := by
    unfold CAP.slot
    change ((graphRow E i.val) >>> (1*j.val)) &&& CAP.mask 1 = _
    rw [Nat.one_mul]; rfl
  rw [e,Nat.testBit_and,Nat.testBit_shiftRight,f,f] at bit
  simp only [Nat.add_zero,Nat.zero_add,show (1:ℕ).testBit 0=true by decide,Bool.and_true] at bit
  cases q : E i j <;> rw [q] at bit <;> exact bit

theorem tile_edge_sym (F : Finset (Finset Label)) (i j : Label) : tileEdge F i j=tileEdge F j i := by
  apply Bool.eq_iff_iff.mpr
  rw [tileEdge_true,tileEdge_true]
  exact and_congr ne_comm (exists_congr fun t => and_congr_right fun _ => and_comm)
theorem tile_edge_loop (F : Finset (Finset Label)) (i : Label) : tileEdge F i i=false := by classical simp [tileEdge]

theorem tile_is_clique {Y} (A : Faceted Y) (t : Finset Label) (ht : t∈A.tiles) :
    t ∈ faces (graphWord (tileEdge A.tiles)) := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,A.tile_card ht⟩,?_⟩
  intro i hi j hj ij
  rw [adjacent_graphWord,tileEdge_true]
  exact ⟨ij,t,ht,hi,hj⟩


end
end T21.CaseGeometry
