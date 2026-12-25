import T21.Cell126Entries
namespace T21.Ref.Cell.K.Block126
open Finset Region CAP
theorem energy_matrix (m : ℕ) (w : I → ℝ) :
    U (mzM m) (unflat w) / 2^29 = (∑ i : I, ∑ j : I,
      (mzM m (min (Lift.ix i) (Lift.ix j)) (max (Lift.ix i) (Lift.ix j)) : ℝ)*w i*w j)/2^29 := by
  unfold U
  congr 1
  rw [r64, sum_range_succ]
  have zz (r : ℕ) : mzM m (min r 63) (max r 63) = 0 := by simp [mzM]
  have zz' (r : ℕ) : mzM m (min 63 r) (max 63 r) = 0 := by simp [mzM]
  simp only [zz', Int.cast_zero, zero_mul, sum_const_zero, add_zero]
  apply Eq.trans (PB.s_ix _)
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ, zz];simp only [Int.cast_zero, zero_mul, add_zero]
  rw [PB.s_ix];simp only [PB.unflat_ix]

theorem block_le {m w : ℕ} (h : first24 m w = true) (a d : I → ℝ) :
    2 * 1 * ∑ i, a i*d i ≤
      (∑ i, ∑ j, a i * invR w (Lift.ix i) (Lift.ix j) * a j) + U (mzM m) (unflat d) / 2^29 := by
  obtain ⟨b,ha,hp⟩ := witness h
  let e : I ≃ Fin 63 := finProdFinEquiv
  have ei (i : I) : (e i : ℕ) = Lift.ix i := by change _ + _ = _; rw [Lift.ix,add_comm]
  have hf := form_nonneg hp (Fin.append (fun i => d (e.symm i)) (fun i => a (e.symm i)))
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,sum_add_distrib] at hf
  have mapSum (f : Fin 63 → Fin 63 → ℝ) :
      ∑ i, ∑ j, f i j = ∑ i : I, ∑ j : I, f (e i) (e j) := by
    rw [← Equiv.sum_comp e];exact sum_congr rfl fun i _ => (Equiv.sum_comp e _).symm
  simp only [mapSum,Equiv.symm_apply_apply,ei] at hf
  have x (i j : I) : ((T21.Pd.ent (K.par 126) b (Lift.ix i) (63+Lift.ix j) : ℤ) : ℝ) =
      if i=j then -(2^60 : ℝ) else 0 := by
    rw [entry_cross ha (Lift.ix_lt i) (Lift.ix_lt j)]
    by_cases h : i=j
    · simp [h]
    · have hh : Lift.ix i ≠ Lift.ix j := fun eq => h (e.injective (Fin.ext ((ei i).trans (eq.trans (ei j).symm))))
      simp [h,hh]
  have y (i j : I) : ((T21.Pd.ent (K.par 126) b (63+Lift.ix i) (Lift.ix j) : ℤ) : ℝ) =
      if j=i then -(2^60 : ℝ) else 0 := by
    convert x j i using 1 <;> simp [T21.Pd.ent,min_comm,max_comm]
  simp only [entry_top ha (Lift.ix_lt _) (Lift.ix_lt _),entry_inv ha (Lift.ix_lt _) (Lift.ix_lt _),x,y,
    ite_mul,zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true] at hf
  rw [energy_matrix]
  have hr : ∀ (c : ℝ) (M : I → I → ℝ) (v : I → ℝ),
      (∑ i, ∑ j, c*M i j*v i*v j) = c*(∑ i, ∑ j, M i j*v i*v j) := by
    intro c M v
    simp only [mul_sum];exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [hr] at hf
  have h1 : (∑ i, -(2^60 : ℝ)*d i*a i) = -(2^60 : ℝ)*∑ i, a i*d i := by
    rw [mul_sum];exact sum_congr rfl fun i _ => by ring
  have h2 : (∑ i, -(2^60 : ℝ)*a i*d i) = -(2^60 : ℝ)*∑ i, a i*d i := by
    rw [mul_sum];exact sum_congr rfl fun i _ => by ring
  simp only [h1,h2] at hf
  simp_rw [mul_comm (a _) (invR w _ _)]
  linarith only [hf]


/-- The metric bound in the physical configuration coordinates. -/
theorem first24_sound {m w : ℕ} (h : first24 m w = true) (a d : I → ℝ) :
    2 * ∑ i, a i * d i ≤
      (∑ i, ∑ j, a i * (((slot 43 w (64*Lift.ix i + Lift.ix j) : ℝ) - 2^42)/2^36) * a j) +
      U (mzM m) (vec (co (fun i => !₂[d (i,0), d (i,1), d (i,2)])) 0) / 2^29 := by
  let Y : Config := fun i => !₂[d (i,0),d (i,1),d (i,2)]
  have he : flat Y = d := by
    funext ⟨i,k⟩
    fin_cases k <;> rfl
  have hh : unflat d = vec (co Y) 0 := by rw [← he]; rfl
  simpa only [mul_one, hh, invR] using block_le h a d

end T21.Ref.Cell.K.Block126
#print axioms T21.Ref.Cell.K.Block126.block_le
#print axioms T21.Ref.Cell.K.Block126.first24_sound
