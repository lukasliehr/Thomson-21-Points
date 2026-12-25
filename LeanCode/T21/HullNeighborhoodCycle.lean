import T21.HullCircularOrder
namespace T21.TangentCircle
open Finset Real
noncomputable section

theorem closed_cycle {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (inj : Function.Injective f)
    (ar : ∀ i,f i∈Set.Ioc (-π) π) (next : ι→ι) (fresh : ∀ i,next i≠i)
    (least : ∀ i j,i≠j → gap (f i) (f (next i))≤gap (f i) (f j))
    (P : ι→Prop) (closed : ∀ i,P i→P (next i)) {a : ι} (ha : P a) (b : ι) : P b := by
  classical
  let S := univ.filter P
  have mem (i : ι) : i∈S ↔ P i := by simp [S]
  letI : Nonempty ↥S := ⟨⟨a,(mem _).mpr ha⟩⟩
  let step (i : S) : S := ⟨next i.val,(mem _).mpr (closed _ ((mem _).mp i.2))⟩
  let v (i : S) := f i.val
  have vi : Function.Injective v := fun a b h => Subtype.ext (inj h)
  have q : ∀ j : S, step j≠j := fun j e => fresh _ (congrArg Subtype.val e)
  let g (i : ι) := gap (f i) (f (next i))
  have pos (i : ι) : 0<g i := (gap_positive (ar _) (ar _) (inj.ne (fresh i).symm)).1
  have whole : (∑ i,g i)=2*π := sum_gaps f inj ar next fresh least
  have inner := sum_gaps v vi (fun j => ar _) step q (fun i j ne => least _ _ (fun e => ne (Subtype.ext e)))
  change (∑ i : S,g i.val)=2*π at inner
  rw [sum_coe_sort] at inner
  by_contra miss
  have notin : b∉S := fun h => miss ((mem _).mp h)
  have extra := sum_le_sum_of_subset_of_nonneg (s:=insert b S) (t:=univ) (f:=g) (subset_univ _) (fun i _ _ => (pos i).le)
  rw [sum_insert notin,inner,whole] at extra
  linarith only [extra,pos b]

theorem permutation_backward {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (P : ι→Prop) (closed : ∀ i,P i → P (e i)) :
    ∀ i,P (e i) → P i := by
  classical
  let S := univ.filter P
  have mem (i : ι) : i∈S ↔ P i := by simp [S]
  have sub : S.map e.toEmbedding⊆S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact (mem _).mpr (closed _ ((mem _).mp hi))
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [card_map])
  intro i h
  have hit : e i ∈ S.map e.toEmbedding := by rw [eq];exact (mem _).mpr h
  obtain ⟨j,hj,same⟩ := mem_map.mp hit
  exact e.injective same ▸ (mem _).mp hj

end
end T21.TangentCircle
