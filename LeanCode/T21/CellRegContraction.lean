import T21.CellRegDot
import T21.CellReg
namespace T21.Ref.Cell.Region.Packed
open CAP Finset K
open Trace (ij)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 500
set_option maxRecDepth 12000
noncomputable def invR (w : ℕ) (r t : I) : ℝ :=
  ((T.wpv w (Lift.ix r) (Lift.ix t) : ℝ)-2^42)/2^36

theorem pi_val (s : Trace.J) : ((ij s).1 : ℕ) = (T.loc s).1 :=
  Nat.mod_eq_of_lt (loc_bound s).1
theorem pj_val (s : Trace.J) : ((ij s).2 : ℕ) = (T.loc s).2 :=
  Nat.mod_eq_of_lt (loc_bound s).2
theorem cval_value (w : ℕ) (s : Trace.J) (b : Fin 3) (q : I) :
    value (cval w s b (Lift.ix q)) =
    2^36 * ∑ p, incidence (ij s) p*invR w (p,b) q := by
  rw [contract]
  by_cases eq : (ij s).1=(ij s).2
  · have e := (pi_val s).symm.trans ((congrArg Fin.val eq).trans (pj_val s))
    simp only [cval,value,if_pos e,if_pos eq,sub_zero,invR,Lift.ix,pi_val]
    push_cast;ring
  · have e : (T.loc s).1≠(T.loc s).2 := fun h => eq (Fin.ext ((pi_val s).trans (h.trans (pj_val s).symm)))
    simp only [cval,value,if_neg e,if_neg eq,invR,Lift.ix,pi_val,pj_val]
    ring

theorem symF (R : RegR) (s : S) (a b : Fin 3) : localF R s a b = localF R s b a := by
  by_cases e : a=b
  · subst b;rfl
  · simp only [localF,if_neg e,if_neg (Ne.symm e)]
    split_ifs <;> ring

variable {D : RegDat} {R : RegR}
def CoeffOK (D : RegDat) (R : RegR) := ∀ (s : Trace.J) (u v : Fin 3),
    value (T.af D s u v) = 2^112 * localF R (ij s) u v

theorem hval_value (ok : CoeffOK D R) (w : ℕ) (s : Trace.J) (a : Fin 3) (q : I) :
    value (hval D w s a (Lift.ix q)) = 2^148 * ∑ e : Fin 3, localF R (ij s) a e *
      (∑ p, incidence (ij s) p * invR w (p,e) q) := by
  have term (e : Fin 3) :
      value (times (cval w s e (Lift.ix q)) (T.af D s e a)) =
        2^148 * (localF R (ij s) a e * ∑ p, incidence (ij s) p*invR w (p,e) q) := by
    rw [value_times,cval_value,ok,symF R (ij s) e a];ring
  simp only [hval,T.sum3,value_add,Fin.sum_univ_three, mul_add]
  have z0 : value (times (cval w s 0 (Lift.ix q)) (T.af D s 0 a)) = 2^148 * (localF R (ij s) a 0 * ∑ p, incidence (ij s) p*invR w (p,0) q) := term (0:Fin 3)
  have z1 : value (times (cval w s 1 (Lift.ix q)) (T.af D s 1 a)) = 2^148 * (localF R (ij s) a 1 * ∑ p, incidence (ij s) p*invR w (p,1) q) := term (1:Fin 3)
  have z2 : value (times (cval w s 2 (Lift.ix q)) (T.af D s 2 a)) = 2^148 * (localF R (ij s) a 2 * ∑ p, incidence (ij s) p*invR w (p,2) q) := term (2:Fin 3)
  rw [z0,z1,z2]
  ring

theorem diff_value (ok : CoeffOK D R) (w : ℕ) (s t : Trace.J) (a b : Fin 3) :
    value (diff (hval D w s a) (T.loc t).1 (T.loc t).2 b) =
      2^148 * ∑ e : Fin 3, localF R (ij s) a e *
      ∑ p, ∑ q, incidence (ij s) p * incidence (ij t) q * invR w (p,e) (q,b) := by
  have L : value (diff (hval D w s a) (T.loc t).1 (T.loc t).2 b) =
      ∑ q, incidence (ij t) q * value (hval D w s a (Lift.ix (q,b))) := by
    rw [contract];by_cases eq : (ij t).1=(ij t).2
    · have e := (pi_val t).symm.trans ((congrArg Fin.val eq).trans (pj_val t))
      simp only [diff,if_pos e,if_pos eq,sub_zero,Lift.ix,pi_val]
    · have e : (T.loc t).1≠(T.loc t).2 := fun h => eq (Fin.ext ((pi_val t).trans (h.trans (pj_val t).symm)))
      simp only [diff,if_neg e,if_neg eq,value_add,value_sw,Lift.ix,pi_val,pj_val,sub_eq_add_neg]
  rw [L]
  simp_rw [hval_value ok]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem sum9 (f : ℕ → ℝ) : ∑ k ∈ range 9, f k =
    ∑ a : Fin 3, ∑ b : Fin 3, f (3*a.val+b.val) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9)]
  rw [Fintype.sum_prod_type];exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg f (Nat.add_comm ..)

private theorem indicator (i k : Fin 21) : ((ind i.val k.val : ℕ) : ℝ)=delta k i := by
  by_cases h : i=k
  · simp [ind,delta,h]
  · have hh : i.val ≠ k.val := fun e => h (Fin.ext e)
    simp [ind,delta,hh,Ne.symm h]
private theorem inc_aux (i j k l : Fin 21) :
    value (T.inc i j k l) = incidence (k,l) i - (if i=j then 0 else incidence (k,l) j) := by
  have h (a b : Fin 21) : (a.val != b.val) = decide (a≠b) := by
    by_cases q : a=b
    · simp [q]
    · have hh : a.val≠b.val := fun e => q (Fin.ext e)
      simp [hh,q]
  by_cases s : i=j <;> by_cases t : k=l <;>
    simp only [T.inc,h,s,t,ne_eq,not_true_eq_false,not_false_eq_true,decide_true,decide_false,
      Bool.true_and,Bool.false_and,ite_true,ite_false,Bool.false_eq_true,value_red,Nat.cast_add,
      Nat.cast_zero,indicator,incidence] <;> (try simp [s,t]) <;> ring
theorem inc_val (s t : Trace.J) :
    value (T.inc (T.loc s).1 (T.loc s).2 (T.loc t).1 (T.loc t).2) =
      ∑ p, incidence (ij s) p * incidence (ij t) p := by
  rw [contract,←pi_val,←pj_val,←pi_val,←pj_val]
  exact inc_aux .. 
theorem contracted (ok : CoeffOK D R) (w : ℕ) (s t : Trace.J) :
    value (T.bind (T.whole D w s 0) (T.whole D w s 1) (T.whole D w s 2) D s t) =
      2^260 * Lift.tr (phi R) (invR w) (ij s) (ij t) := by
  rw [bind_eval,inc_val,phi,Lift.tr_prod,linearDot,sum9]
  have term (a b : Fin 3) :
      value (dv D w s t (3*a.val+b.val)) * value (T.af D t ((3*a.val+b.val)/3) ((3*a.val+b.val)%3)) =
        2^260 * ∑ e, localF R (ij s) a e * localF R (ij t) a b *
          ∑ p, ∑ q, incidence (ij s) p * incidence (ij t) q * invR w (p,e) (q,b) := by
    have da : (3*a.val+b.val)/3=a.val := by have := b.isLt;omega
    have db : (3*a.val+b.val)%3=b.val := by have := b.isLt;omega
    rw [dv,da,db,diff_value ok,ok]
    simp only [mul_sum,sum_mul];exact sum_congr rfl fun e _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  simp_rw [term]
  simp only [←mul_sum]
  rw [mul_left_comm];congr 2
  exact sum_congr rfl fun a _ => sum_comm
end T21.Ref.Cell.Region.Packed
