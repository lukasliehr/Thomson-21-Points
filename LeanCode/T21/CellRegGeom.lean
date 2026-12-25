import T21.CellRegDot
import T21.CellReg
namespace T21.Ref.Cell.Region.Packed
open CAP Finset K
open Trace (ij)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
theorem i_lab (s : Trace.J) : ((ij s).1 : ℕ) = (T.loc s).1 := by
  change (T.loc s).1%21=_
  exact Nat.mod_eq_of_lt (loc_bound s).1
theorem j_lab (s : Trace.J) : ((ij s).2 : ℕ) = (T.loc s).2 := by
  change (T.loc s).2%21=_
  exact Nat.mod_eq_of_lt (loc_bound s).2
theorem loc_code : ∀ s : Trace.J, (T.loc s).1 ≠ (T.loc s).2 → ix (T.loc s).1 (T.loc s).2=s.val := by decide +kernel
theorem rc_coord (C : ℕ) (i : Fin 21) (a : Fin 3) :
    rc C i a = ((slot 22 C (3*i.val+a.val) : ℝ)-2^21)/2^20 := by
  fin_cases a <;> simp [rc0,rc1,rc2,zz,kk] <;> norm_num
theorem dx_value (D : RegDat) (s : Trace.J) (a : Fin 3) :
    value (dx D (T.loc s).1 (T.loc s).2 a) =
      2^20*((rc D.g (ij s).1-rc D.g (ij s).2) a) := by
  simp only [dx,value_red, PiLp.sub_apply,rc_coord,i_lab,j_lab];ring
theorem n2_re (D : RegDat) (i j k : ℕ) :
    (n2 (dx D i j k) : ℝ) = (value (dx D i j k))^2 := by
  unfold dx n2 value red
  generalize slot 22 D.g (3*i+k) = a
  generalize slot 22 D.g (3*j+k) = b
  by_cases h : a≤b
  · simp [Nat.sub_eq_zero_of_le h,pow_two]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_two]
theorem norm_dx (D : RegDat) (s : Trace.J) :
    (sm (fun k => n2 (dx D (T.loc s).1 (T.loc s).2 k)) 3 : ℝ) =
      2^40*‖rc D.g (ij s).1-rc D.g (ij s).2‖^2 := by
  let f := fun k => n2 (dx D (T.loc s).1 (T.loc s).2 k)
  change ((0+f 0+f 1+f 2 : ℕ):ℝ)=_
  push_cast
  simp only [f,n2_re,nq3]
  have h0 : value (dx D (T.loc s).1 (T.loc s).2 0) = 2^20*((rc D.g (ij s).1 - rc D.g (ij s).2) 0) := dx_value D s (0:Fin 3)
  have h1 : value (dx D (T.loc s).1 (T.loc s).2 1) = 2^20*((rc D.g (ij s).1 - rc D.g (ij s).2) 1) := dx_value D s (1:Fin 3)
  have h2 : value (dx D (T.loc s).1 (T.loc s).2 2) = 2^20*((rc D.g (ij s).1 - rc D.g (ij s).2) 2) := dx_value D s (2:Fin 3)
  rw [h0,h1,h2]
  ring

theorem red_pair (x : Sg) : value (red x.1 x.2) = value x := value_red ..

theorem feature_coeff (R : Rg) (l a b nu : ℕ) (C : Cs) (s : Trace.J) (u v : Fin 3) :
    value (T.af (T.data R l a b nu) s u v) =
      2^112 * localF (rgR R l a b nu C) (ij s) u v := by
  let D := T.data R l a b nu
  change value (coefficient D s (T.loc s).1 (T.loc s).2 u v)=_
  have en : (u:ℕ)=(v:ℕ) ↔ u=v := Fin.val_inj
  by_cases eq : (ij s).1=(ij s).2
  · have h : (T.loc s).1=(T.loc s).2 := (i_lab s).symm.trans ((congrArg Fin.val eq).trans (j_lab s))
    rw [coefficient,if_pos h,localF,if_pos eq]
    by_cases q : u=v
    · subst v
      simp only [if_pos rfl, value, Nat.cast_zero,sub_zero, rgR, D, T.data, i_lab]
      change ((CAP.slot 40 nu (T.loc s).1 <<< 80 : ℕ) : ℝ)=_
      rw [Nat.shiftLeft_eq];push_cast;ring
    · simp [en,q,value]
  · have h : (T.loc s).1 ≠ (T.loc s).2 := fun q => eq (Fin.ext ((i_lab s).trans (q.trans (j_lab s).symm)))
    have lt : (ij s).1<(ij s).2 := lt_of_le_of_ne (Trace.ordered s) eq
    have code := loc_code s h
    rw [coefficient,if_neg h,localF,if_neg eq,if_pos lt]
    simp only [value_sc,red_pair,value_add,value_times,dx_value]
    have zslot : slot 40 0 (s:ℕ) = 0 := by simp [slot_eq]
    by_cases e : u=v
    · subst v
      simp only [if_pos rfl,ite_true]
      rw [norm_dx D s]
      simp only [rgR,i_lab,j_lab,code,D,T.data,value,zslot,Nat.cast_zero,zero_sub]
      push_cast;ring
    · simp only [if_neg e,if_neg (fun w => e (Fin.ext w)), Nat.cast_zero,zero_mul,sub_zero,add_zero,
          rgR,i_lab,j_lab,code,D,T.data]
      ring
end T21.Ref.Cell.Region.Packed
