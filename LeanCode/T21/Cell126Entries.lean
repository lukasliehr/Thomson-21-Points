import T21.Cell126Lanes
namespace T21.Ref.Cell.K.Block126
open CAP Finset Region
variable {m w b i j : ℕ}

theorem read_ent (b i j : ℕ) :
    (Pd.ent (par 126) b i j : ℝ) =
      (slot 82 b (126*(min i j)+max i j) : ℝ) - 2^66 := by
  change (((slot 82 b (126*min i j+max i j) : ℤ)-2^66 : ℤ) : ℝ) = _
  push_cast; norm_num

theorem entry_top (h : audit m w b = true) (hi : i<63) (hj : j<63) :
    (Pd.ent (par 126) b i j : ℝ) = 2^31*(mzM m (min i j) (max i j) : ℝ) := by
  rw [read_ent, (top_cross h (min_lt_of_left_lt hi) (max_lt hi hj)).1 (min_le_max),
    mzM, if_pos ⟨min_le_max,max_lt hi hj⟩, top]
  change ((slot 36 (mr m (min i j)) (max i j-min i j) <<< 31 : ℕ) : ℝ) - 2^66 = 2^31*(((slot 36 (mr m (min i j)) (max i j-min i j) : ℤ)-34359738368 : ℤ) : ℝ)
  try rw [Nat.shiftLeft_eq]
  push_cast; ring

noncomputable def invR (w i j : ℕ) : ℝ := ((slot 43 w (64*i+j) : ℝ)-2^42)/2^36

theorem symm_w (h : audit m w b = true) (hi : i<63) (hj : j<63) :
    slot 43 w (64*i+j) = slot 43 w (64*j+i) := by
  rcases le_total i j with le | le
  · exact (inverse_lanes h hi hj le).2
  · exact (inverse_lanes h hj hi le).2.symm

theorem entry_inv (h : audit m w b = true) (hi : i<63) (hj : j<63) :
    (Pd.ent (par 126) b (63+i) (63+j) : ℝ) = 2^60*invR w i j := by
  have e : slot 43 w (64*min i j+max i j) = slot 43 w (64*i+j) := by
    rcases le_total i j with le | le
    · rw [min_eq_left le,max_eq_right le]
    · rw [min_eq_right le,max_eq_left le,symm_w h hj hi]
  rw [read_ent, show min (63+i) (63+j) = 63+min i j by omega,
    show max (63+i) (63+j) = 63+max i j by omega,
    (inverse_lanes h (min_lt_of_left_lt hi) (max_lt hi hj) min_le_max).1, e, Nat.shiftLeft_eq,invR]
  try rw [Nat.shiftLeft_eq]
  push_cast; ring

theorem entry_cross (h : audit m w b = true) (hi : i<63) (hj : j<63) :
    (Pd.ent (par 126) b i (63+j) : ℝ) = if i=j then -(2^60 : ℝ) else 0 := by
  rw [read_ent, min_eq_left (by omega),max_eq_right (by omega),(top_cross h hi hj).2,cross]
  by_cases e : i=j
  · subst j; norm_num
  · have f : i.beq j = false := by cases hq : i.beq j <;> simp_all
    norm_num [e,f]

theorem form_nonneg (h : Pd.pd (par 126) b = true) (v : Fin (63+63) → ℝ) :
    0 ≤ ∑ i : Fin (63+63), ∑ j : Fin (63+63), (Pd.ent (par 126) b i j : ℝ)*v i*v j := by
  let z := fun i : ℕ => v (Fin.ofNat 126 i)
  have q := Pd.pd_sound h z
  have hh : 0 ≤ ∑ i ∈ range 126, ∑ j ∈ range 126, (Pd.ent (par 126) b i j : ℝ)*z i*z j :=
    (by positivity : (0:ℝ) ≤ 2^(par 126).e*∑ i ∈ range (par 126).n, (z i)^2).trans q
  rw [← Fin.sum_univ_eq_sum_range] at hh
  simpa only [← Fin.sum_univ_eq_sum_range,z,Fin.ofNat_val_eq_self] using hh

end T21.Ref.Cell.K.Block126
