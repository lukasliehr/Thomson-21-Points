import T21.CellRegCheckK
import T21.CellRegGeom
import T21.CellRegContraction
import T21.Cell126Sound
namespace T21.Ref.Cell
open Finset CAP
open Region Region.Trace Region.Packed
open K (RegDat)
set_option exponentiation.threshold 500
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

private theorem near_real {v : K.Sg} {i j q : ℕ} (h : K.T.near v i j q=true) :
    |(if i=j then (32*2^60-231:ℝ) else 0)-((q:ℝ)-2^66)-value v/2^200| ≤ 1 := by
  let m : ℕ := if i=j then 32*2^60-231 else 0
  have hm : (m:ℝ)=(if i=j then (32*2^60-231:ℝ) else 0) := by unfold m; split_ifs <;> norm_num
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have e := Nat.le_of_ble_eq_true a
  have f := Nat.le_of_ble_eq_true b
  change ((m+2^66) <<< 200)+v.2 ≤ (q <<< 200)+v.1+2^200 at e
  change (q <<< 200)+v.1 ≤ ((m+2^66) <<< 200)+v.2+2^200 at f
  simp only [Nat.shiftLeft_eq] at e f
  have h1 : ((m:ℝ)+2^66)*2^200 + v.2 ≤ (q:ℝ)*2^200+v.1+2^200 := by exact_mod_cast e
  have h2 : (q:ℝ)*2^200+v.1 ≤ ((m:ℝ)+2^66)*2^200+v.2+2^200 := by exact_mod_cast f
  rw [←hm,abs_le];unfold value;constructor <;> linarith only [h1,h2]

theorem row_trace {R : Rg} {l a b nu : ℕ} (C : Cs) {P : K.T.ProofData}
    (h : K.T.traces (K.T.data R l a b nu) P=true) {s t : Trace.J} (le : s≤t) :
    |(if s=t then (32*2^60-231:ℝ) else 0)-Trace.B P.Q s t-
      2^60*Lift.tr (phi (rgR R l a b nu C)) (Packed.invR P.W) (ij s) (ij t)|≤1 := by
  let D := K.T.data R l a b nu
  have he := al_sound (Bool.and_eq_true_iff.mp h).2 s.isLt
  simp only [K.T.rowOK,K.forceS,frcN_eq] at he
  have st : s.val≤t.val := le
  have v := al_sound he (k:=t.val-s.val) (by have := t.isLt; omega)
  rw [Nat.add_sub_of_le st] at v
  have bound := near_real v
  let z := slot 82 (P.Q >>> (18942*s.val)) t.val
  have zz : z=slot 82 P.Q (231*s.val+t.val) := by
    unfold z; rw [Nat.shiftRight_eq_div_pow, ← slot_div 82 P.Q (231*s.val) t.val]
    congr 2 <;> ring
  have qb : Trace.B P.Q s t=(z:ℝ)-2^66 := by
    rw [zz];unfold Trace.B T21.Pd.ent
    rw [min_eq_left st,max_eq_right st]
    push_cast;rfl
  rw [qb]
  have cp : CoeffOK D (rgR R l a b nu C) := feature_coeff R l a b nu C
  rw [contracted cp P.W s t] at bound
  change |(if s.val=t.val then _ else _) - ((z:ℝ)-2^66) - _|≤1 at bound
  have norm (x : ℝ) : 2^260*x/2^200 = 2^60*x := by ring
  simpa only [Fin.val_inj,norm] using bound

theorem sq_sound {R : Rg} {l a b nu : ℕ} {P : K.T.ProofData} {C : Cs}
    (h : K.sqK R l a b nu P = true) : SqOk R l a b nu C := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  apply sq_of_entries (Packed.invR P.W) (K.Block126.block_le h1) (Bool.and_eq_true_iff.mp h2).1
  intro s t
  by_cases st : s≤t
  · exact row_trace C h2 st
  · have v:=row_trace C h2 (le_of_not_ge st)
    have eq : Trace.B P.Q s t=Trace.B P.Q t s := by simp only [Trace.B,T21.Pd.ent,min_comm,max_comm]
    have sym :
      Lift.tr (phi (rgR R l a b nu C)) (Packed.invR P.W) (ij s) (ij t) =
      Lift.tr (phi (rgR R l a b nu C)) (Packed.invR P.W) (ij t) (ij s) := by
      unfold Lift.tr
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [show Packed.invR P.W j i = Packed.invR P.W i j from by unfold Packed.invR K.T.wpv; obtain ⟨b0,ha,ht⟩ := K.Block126.witness h1; rw [K.Block126.symm_w ha (Lift.ix_lt j) (Lift.ix_lt i)]];ring
    rw [eq,sym,if_neg (fun e => st (le_of_eq e))]
    have neq : t ≠ s := fun e => st (le_of_eq e.symm)
    rw [if_neg neq] at v
    exact v
#print axioms sq_sound
end T21.Ref.Cell
