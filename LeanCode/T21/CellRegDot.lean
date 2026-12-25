import T21.CellRegPacked
namespace T21.Ref.Cell.Region.Packed
open CAP Finset K
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
noncomputable def dv (D : RegDat) (w s t k : ℕ) : Sg :=
  diff (hval D w s (k/3)) (T.loc t).1 (T.loc t).2 (k%3)
theorem loc_bound : ∀ s : Fin 231, (T.loc s).1 < 21 ∧ (T.loc s).2 < 21 := by decide +kernel
theorem dv_cap (D : RegDat) (w s t k : ℕ) : cap (dv D w s t k) 187 := by
  unfold dv diff
  split
  · exact cap_mono (hval_cap ..) (by decide : 186≤187)
  · exact sum_cap (hval_cap ..) ⟨(hval_cap ..).2,(hval_cap ..).1⟩

private theorem threepack (w : ℕ) (f : ℕ → ℕ → ℕ) :
    packSum w 3 (f 0) + (packSum w 3 (f 1) <<< (3*w)) + (packSum w 3 (f 2) <<< (6*w)) =
      packSum w 9 (fun k => f (k/3) (k%3)) := by
  simp [Nat.shiftLeft_eq,packSum,sum_range_succ, Nat.mul_comm 3 w, Nat.mul_comm 6 w, ← pow_mul]
  ring
noncomputable def vector (D : RegDat) (w s t : ℕ) : Sg :=
  let i := (T.loc t).1
  let j := (T.loc t).2
  T.threeBlocks (T.apart (T.whole D w s 0) i j) (T.apart (T.whole D w s 1) i j) (T.apart (T.whole D w s 2) i j)
theorem rep_vec (D : RegDat) (w s : ℕ) (t : Fin 231) : represents 9 (vector D w s t) (dv D w s t) := by
  let i := (T.loc t).1
  let j := (T.loc t).2
  let v := fun k => T.apart (T.whole D w s k) i j
  let f := fun k => diff (hval D w s k) i j
  have r (k) : represents 3 (v k) (f k) :=
    apart_rep (rep_whole D w s k) (loc_bound t).1 (loc_bound t).2
      (fun l _ => cap_mono (hval_cap D w s k l) (by decide : 186≤lane))
  change (v 0).1 + ((v 1).1 <<< (3*lane)) + ((v 2).1 <<< (6*lane)) = _ ∧
    (v 0).2 + ((v 1).2 <<< (3*lane)) + ((v 2).2 <<< (6*lane)) = _
  exact ⟨by rw [(r 0).1,(r 1).1,(r 2).1]; exact threepack lane (fun c k => (f c k).1),
    by rw [(r 0).2,(r 1).2,(r 2).2]; exact threepack lane (fun c k => (f c k).2)⟩

theorem dot9 {a b : ℕ} {f g : ℕ → ℕ}
    (ha : a=packSum lane 9 f) (hb : b=packSum lane 9 (fun k => g (8-k)))
    (hf : ∀ k<9, f k<2^187) (hg : ∀ k<9, g k<2^140) :
    slot lane (Nat.mul a b) 8 = ∑ k ∈ range 9, f k*g k := by
  rw [ha,hb]
  change slot lane (packSum lane 9 f * packSum lane 9 _) (9-1) = _
  rw [slot_mul_packSum lane 9 f (fun k => g (8-k)) (2^327) (by decide) (by decide) (by decide)]
  · apply sum_congr rfl
    intro k hk;have h := mem_range.mp hk;congr 2;omega
  · intro i j hi hj
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hg _ (by omega)).le)
      (by exact Nat.mul_lt_mul_of_pos_right (hf _ hi) (by decide : 0<2^140))

noncomputable def linearDot (D : RegDat) (w s t : ℕ) : ℝ :=
  ∑ k ∈ range 9, value (dv D w s t k)*value (T.af D t (k/3) (k%3))
theorem rev_rep (D : RegDat) (t : ℕ) : represents 9 (T.reverseF D t)
    (fun k => T.af D t ((8-k)/3) ((8-k)%3)) := by
  unfold T.reverseF represents
  simp only [PB.packN_eq, true_and]
theorem bind_eval (D : RegDat) (w s : ℕ) (t : Fin 231) :
    value (T.bind (T.whole D w s 0) (T.whole D w s 1) (T.whole D w s 2) D s t) =
     value (T.inc (T.loc s).1 (T.loc s).2 (T.loc t).1 (T.loc t).2)*linearDot D w s t := by
  let m := T.inc (T.loc s).1 (T.loc s).2 (T.loc t).1 (T.loc t).2
  let x := vector D w s t
  let y := T.reverseF D t
  let f := dv D w s t
  let g := fun k : ℕ => T.af D t (k/3) (k%3)
  have hx : represents 9 x f := rep_vec D w s t
  have hy := rev_rep D (t : ℕ)
  have hf (k) : cap (f k) 187 := dv_cap .. 
  have hg (k) : cap (g k) 140 := af_cap ..
  change value (if m.1+m.2=0 then T.zero else times m
    (slot lane (Nat.mul x.1 y.1) 8 + slot lane (Nat.mul x.2 y.2) 8,
     slot lane (Nat.mul x.1 y.2) 8 + slot lane (Nat.mul x.2 y.1) 8))=_
  split_ifs with hz
  · have h1 : m.1=0 := by omega
    have h2 : m.2=0 := by omega
    change _=value m*_
    simp [T.zero,value,h1,h2]
  · rw [value_times]
    congr 1
    unfold value
    rw [dot9 hx.1 hy.1 (fun k _ => (hf k).1) (fun k _ => (hg k).1),
        dot9 hx.2 hy.2 (fun k _ => (hf k).2) (fun k _ => (hg k).2),
        dot9 hx.1 hy.2 (fun k _ => (hf k).1) (fun k _ => (hg k).2),
        dot9 hx.2 hy.1 (fun k _ => (hf k).2) (fun k _ => (hg k).1)]
    change _=∑ k ∈ range 9, value (f k)*value (g k)
    push_cast
    simp only [← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by unfold value;ring
end T21.Ref.Cell.Region.Packed
