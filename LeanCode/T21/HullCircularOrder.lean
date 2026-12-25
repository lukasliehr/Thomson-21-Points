import T21.HullCircularGaps
namespace T21.TangentCircle
open Finset Real
noncomputable section

theorem gap_injective {a b c : ℝ} (bi : b∈Set.Ioc (-π) π) (ci : c∈Set.Ioc (-π) π) (eq : gap a b=gap a c) : b=c := by
  unfold gap at eq
  split_ifs at eq <;> linarith [bi.1,bi.2,ci.1,ci.2]

theorem incoming_unique {ι : Type*} (f : ι → ℝ) (inj : Function.Injective f)
    (ar : ∀ i, f i∈Set.Ioc (-π) π) (next : ι→ι) (fresh : ∀ i,next i≠i)
    (least : ∀ i j,i≠j → gap (f i) (f (next i))≤gap (f i) (f j)) : Function.Injective next := by
  intro i j eq
  by_contra distinct
  let k := next i
  have ik : i≠k := (fresh i).symm
  have jk : j≠k := fun e => fresh j (eq.symm.trans e.symm)
  have pre (x y : ι) (xk : x≠k) (yk : y≠k) (xy : x≠y) (nx : next x=k)
      (ord : gap (f k) (f x)<gap (f k) (f y)) : False := by
    have turn := between_gap (ar k) (ar x) (ar y) (inj.ne xk.symm) (inj.ne yk.symm) (inj.ne xy) ord
    have rev := gap_reverse (inj.ne xk)
    have rng := (gap_positive (ar k) (ar y) (inj.ne yk.symm)).2
    have low := least x y xy
    rw [nx] at low
    linarith only [rev,turn,rng,low]
  rcases lt_trichotomy (gap (f k) (f i)) (gap (f k) (f j)) with before|same|after
  · exact pre i j ik jk distinct rfl before
  · exact distinct (inj (gap_injective (ar i) (ar j) same))
  · exact pre j i jk ik (Ne.symm distinct) eq.symm after

theorem sum_gaps {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (inj : Function.Injective f)
    (ar : ∀ i,f i∈Set.Ioc (-π) π) (next : ι→ι) (fresh : ∀ i,next i≠i)
    (least : ∀ i j,i≠j → gap (f i) (f (next i))≤gap (f i) (f j)) :
    (∑ i,gap (f i) (f (next i)))=2*π := by
  classical
  obtain ⟨m,_,top⟩ := exists_max_image (univ : Finset ι) f univ_nonempty
  let e : Equiv.Perm ι := Equiv.ofBijective next (Finite.injective_iff_bijective.mp (incoming_unique f inj ar next fresh least))
  have perm : (∑ i,f (next i))=∑ i,f i := Equiv.sum_comp e f
  have form (i : ι) : gap (f i) (f (next i))=(f (next i)-f i)+(if i=m then 2*π else 0) := by
    by_cases im : i=m
    · subst i
      rw [gap,if_neg (not_lt_of_ge (top (next m) (mem_univ _))),if_pos rfl]
    · have low := least i m im
      have lt := lt_of_le_of_ne (top i (mem_univ _)) (inj.ne im)
      have step : f i<f (next i) := by
        by_contra no
        rw [gap,if_neg no,gap,if_pos lt] at low
        linarith only [low,(ar (next i)).1,(ar m).2]
      rw [gap,if_pos step,if_neg im,add_zero]
  simp only [form,sum_add_distrib,sum_sub_distrib,perm,sub_self,zero_add]
  simp

end
end T21.TangentCircle
