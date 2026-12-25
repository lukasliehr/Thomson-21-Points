import T21.CellRegK
import T21.CellStep
import T21.LiftSound
import T21.LiftForm
import T21.PackPsd

namespace T21.Ref.Cell
open Finset
open scoped RealInnerProductSpace
namespace Region

abbrev I := Fin 21 × Fin 3
abbrev S := Fin 21 × Fin 21

def index (i j : Nat) : Nat := i*(41-i)/2+j-i-1
noncomputable def coeff (f : Nat) (w e k : Nat) : ℝ :=
  (CAP.slot w f k : ℝ) / 2^e
/-- Parameters used by the quartic are decoded here. Admission and class parameters
are provided by the scalar checker and have no effect on this quartic. -/
noncomputable def decode (D : K.RegDat) (base : RegR) : RegR :=
  { base with
    g := rc D.g
    l := fun i j => coeff D.l 48 40 (index i j)
    A := fun i j => coeff D.a 40 32 (index i j)
    B := fun i j => coeff D.bp 40 32 (index i j) - coeff D.bn 40 32 (index i j)
    ν := fun i => coeff D.nu 40 32 i }

noncomputable def delta (i p : Fin 21) : ℝ := if i=p then 1 else 0
noncomputable def incidence (s : S) (p : Fin 21) : ℝ :=
  delta s.1 p - (if s.1=s.2 then 0 else delta s.2 p)
noncomputable def localF (R : RegR) (s : S) (a b : Fin 3) : ℝ :=
  if s.1=s.2 then (if a=b then R.ν s.1 else 0)
  else if s.1<s.2 then
    let g := R.g s.1 - R.g s.2
    R.l s.1 s.2 * (R.A s.1 s.2 * g a * g b - if a=b then R.B s.1 s.2 * ‖g‖^2 else 0)
  else 0
noncomputable def phi (R : RegR) := Lift.prodF incidence (localF R)
noncomputable def flat (d : Config) (r : I) : ℝ := d r.1 r.2

theorem contract (s : S) (u : Fin 21 → ℝ) :
    ∑ p, incidence s p * u p = u s.1 - (if s.1=s.2 then 0 else u s.2) := by
  by_cases h : s.1=s.2 <;> simp [incidence, delta, h, sub_mul, sum_sub_distrib, ite_mul]

theorem feature_eq (R : RegR) (s : S) (d : Config) :
    Lift.zf (phi R) (flat d) s =
    (if s.1=s.2 then R.ν s.1 * ‖d s.1‖^2 else if s.1<s.2 then
      zp (R.l s.1 s.2) (R.A s.1 s.2) (R.B s.1 s.2) (R.g s.1-R.g s.2) (d s.1-d s.2)
    else 0) := by
  rw [phi, Lift.zf_prod]
  simp only [flat, contract]
  by_cases eq : s.1=s.2
  · simp [localF, eq, Fin.sum_univ_three, nq3] <;> ring
  · by_cases lt : s.1<s.2
    · simp [localF, eq, lt, zp, Fin.sum_univ_three, nq3, in3] <;> ring
    · simp [localF, eq, lt]

theorem feature_sum (R : RegR) (d : Config) :
    ∑ s, (Lift.zf (phi R) (flat d) s)^2 = R.sq d := by
  rw [Fintype.sum_prod_type, RegR.sq, pairSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : (∑ j : Fin 21, if i=j then (R.ν i * ‖d i‖^2)^2 else 0) = (R.ν i * ‖d i‖^2)^2 := by simp
  rw [← hd, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j; simp [feature_eq]
  · by_cases lt : i<j <;> simp [feature_eq,h,lt]

/-- The integer metric read by metP/metN. The homogeneous coordinate has zero coefficient. -/
noncomputable def metr (D : K.RegDat) (i j : ℕ) : ℤ :=
  if j<63 then (CAP.slot 36 D.metric (K.mh i j) : ℤ) - 2^35 else 0

noncomputable def unflat (w : I → ℝ) (n : ℕ) : ℝ :=
  if n<63 then w (Fin.ofNat 21 (n/3), Fin.ofNat 3 (n%3)) else 0

noncomputable def energy (D : K.RegDat) (w : I → ℝ) : ℝ :=
  U (metr D) (unflat w) / 2^31

theorem energy_hom (D : K.RegDat) (c : ℝ) (w : I → ℝ) :
    energy D (fun i => c * w i) = c^2 * energy D w := by
  have h (r : ℕ) : unflat (fun i => c*w i) r = c*unflat w r := by
    by_cases hr : r<63 <;> simp [unflat,hr]
  unfold energy U
  simp only [h, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem energy_flat (D : K.RegDat) (d : Config) (k : ℝ) :
    energy D (flat d) = U (metr D) (vec (co d) k) / 2^31 := by
  unfold energy U
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i<63 <;> by_cases hj : j<63
  · simp [unflat, vec, flat, co, hi, hj]
  all_goals have hh : ¬ max i j < 63 := by omega
            simp [metr, hh]

theorem norm_flat (d : Config) : (∑ r : I, (flat d r)^2) = ∑ i, ‖d i‖^2 := by
  rw [Fintype.sum_prod_type]
  simp [flat, nq3, Fin.sum_univ_three]

/-- Real part of the region comparison. The two hypotheses have the scale
of the two integer matrices (after division by 2^60). -/
theorem reg_sq_of_forms (D : K.RegDat) (R : RegR) (N : I → I → ℝ)
    (block : ∀ a d : I → ℝ, 2 * 1 * ∑ i, a i*d i ≤
      (∑ i, ∑ j, a i*N i j*a j) + energy D d)
    (trace : ∀ v : S → ℝ, (∑ s, ∑ t, v s*v t*Lift.tr (phi R) N s t) ≤ 32*∑ s, v s^2)
    (d : Config) (k : ℝ) :
    2^68 * R.sq d ≤ 4 * (2^40 * ∑ i, ‖d i‖^2) * U (metr D) (vec (co d) k) := by
  have h := Lift.lift (phi R) N (energy D) (energy_hom D) (C:=1) (Γ:=32)
    (by norm_num) (by norm_num) block trace (flat d)
  rw [feature_sum, norm_flat, energy_flat D d k] at h
  linarith only [h]


namespace PB
open CAP
theorem packN_eq (n w : ℕ) (f : ℕ → ℕ) :
    K.packN n w f = packSum w n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.packN n w f + (f n <<< (n*w)) = _
    rw [ih, Nat.shiftLeft_eq, mul_comm n w]
    simp [packSum, sum_range_succ]

theorem two_slot {n w i j : ℕ} {f : ℕ → ℕ → ℕ} (hi : i<n) (hj : j<n)
    (hb : ∀ a<n, ∀ b<n, f a b < 2^w) :
    slot w (K.packN n (w*n) (fun a => K.packN n w (f a))) (i*n+j) = f i j := by
  simp only [packN_eq]
  have hrow : ∀ a<n, packSum w n (f a) < 2^(w*n) := fun a ha => packSum_lt w n (f a) (hb a ha)
  have he := slot_packSum (w*n) n (fun a => packSum w n (f a)) hrow i hi
  rw [slot_eq] at he
  rw [← slot_div w _ (i*n) j, ← slot_mod _ _ _ _ hj]
  rw [← Nat.mul_assoc w i n, Nat.mul_right_comm w i n, he, slot_packSum w n (f i) (hb i hi)]
  exact hj

noncomputable def blockP (D : K.RegDat) : ℕ :=
  K.packN 126 (82*126) fun i => K.packN 126 82 (K.blockEntry D i)

theorem block_pd {D : K.RegDat} (h : K.firstK D = true) : T21.Pd.pd (K.par 126) (blockP D) = true :=
  (Bool.and_eq_true_iff.mp h).2

private theorem metric_limit (a : ℕ) (h : a<2^36) : 2^66+(a <<< 29)-2^64 < 2^82 := by
  rw [Nat.shiftLeft_eq]
  norm_num at *; omega
private theorem inv_limit (a : ℕ) (h : a<2^45) : 2^66+(a <<< 24)-2^68 < 2^82 := by
  rw [Nat.shiftLeft_eq]
  norm_num at *; omega
theorem bound_entry (D : K.RegDat) (i j : ℕ) : K.blockEntry D i j < 2^82 := by
  unfold K.blockEntry
  split
  · decide
  · split
    · exact metric_limit _ (CAP.slot_lt 36 _ _)
    · split
      · split <;> decide
      · exact inv_limit _ (CAP.slot_lt 45 _ _)

theorem read_block (D : K.RegDat) {i j : ℕ} (hi : i<126) (hj : j<126) :
    T21.Pd.ent (K.par 126) (blockP D) i j =
      (K.blockEntry D (min i j) (max i j) : ℤ) - 2^66 := by
  change (slot 82 (blockP D) (126*(min i j)+max i j) : ℤ) - 2^66 = _
  rw [Nat.mul_comm 126]
  rw [blockP, two_slot (min_lt_of_left_lt hi) (max_lt hi hj) (fun a _ b _ => bound_entry D a b)]

noncomputable def inverse (D : K.RegDat) (i j : ℕ) : ℝ :=
  ((K.wij D i j : ℝ)-2^44)/2^36

private theorem top_cast (n : ℕ) :
    (((2^66+(n <<< 29)-2^64 : ℕ) : ℤ) - 2^66 : ℤ) =
        (2^29 : ℤ)*((n : ℤ)-2^35) := by
  rw [Nat.shiftLeft_eq, Nat.cast_sub (by omega : 2^64 ≤ 2^66+n*2^29)]
  push_cast; ring
private theorem inv_cast (n : ℕ) (hn : 3*2^42 ≤ n) :
    (((2^66+(n <<< 24)-2^68 : ℕ) : ℤ) - 2^66 : ℤ) =
        (2^24 : ℤ)*((n : ℤ)-2^44) := by
  rw [Nat.shiftLeft_eq, Nat.cast_sub (by omega : 2^68 ≤ 2^66+n*2^24)]
  push_cast; ring

theorem entry_top (D : K.RegDat) {i j : ℕ} (hi : i<63) (hj : j<63) :
    ((T21.Pd.ent (K.par 126) (blockP D) i j : ℤ) : ℝ) =
      2^29*(metr D (min i j) (max i j) : ℝ) := by
  rw [read_block D (by omega) (by omega), K.blockEntry, if_neg (by omega), if_pos (max_lt hi hj)]
  rw [metr, if_pos (max_lt hi hj), K.sh]
  generalize slot 36 D.metric (K.mh (min i j) (max i j)) = x
  calc
    _ = (((2^29 : ℤ) * ((x : ℤ)-2^35) : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) (top_cast x)
    _ = _ := by push_cast; ring

theorem entry_inv {D : K.RegDat} (h : K.firstK D = true) {i j : ℕ} (hi : i<63) (hj : j<63) :
    ((T21.Pd.ent (K.par 126) (blockP D) (63+i) (63+j) : ℤ) : ℝ) =
      2^60*inverse D i j := by
  rw [read_block D (by omega) (by omega), K.blockEntry, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e : K.wij D (min (63+i) (63+j)-63) (max (63+i) (63+j)-63) = K.wij D i j := by
    have l : min (63+i) (63+j)-63=min i j := by omega
    have u : max (63+i) (63+j)-63=max i j := by omega
    rw [l,u]
    simp [K.wij, min_eq_left (min_le_max : min i j ≤ max i j), max_eq_right (min_le_max : min i j ≤ max i j)]
  rw [e, K.sh, inverse]
  have hb := al_sound (al_sound (Bool.and_eq_true_iff.mp h).1 hi) hj
  have lo := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hb).1
  change 3*2^42 ≤ K.wij D i j at lo
  generalize K.wij D i j = x at *
  have v := inv_cast x lo
  change (((2^66+(x <<< 24)-2^68 : ℕ) : ℤ) - 2^66 : ℤ) = _ at v
  calc
    _ = (((2^24 : ℤ) * ((x : ℤ)-2^44) : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) v
    _ = _ := by push_cast; ring

theorem entry_cross (D : K.RegDat) {i j : ℕ} (hi : i<63) (hj : j<63) :
    ((T21.Pd.ent (K.par 126) (blockP D) i (63+j) : ℤ) : ℝ) =
      if i=j then -(2^60 : ℝ) else 0 := by
  rw [read_block D (by omega) (by omega), min_eq_left (by omega), max_eq_right (by omega),
    K.blockEntry, if_neg (by omega), if_neg (by omega), if_pos hi]
  split_ifs <;> first | omega | norm_num

theorem form_nonneg {D : K.RegDat} (h : K.firstK D = true) (v : Fin (63+63) → ℝ) :
    0 ≤ ∑ i : Fin (63+63), ∑ j : Fin (63+63), ((T21.Pd.ent (K.par 126) (blockP D) i j : ℤ) : ℝ)*v i*v j := by
  let z := fun i : ℕ => v (Fin.ofNat 126 i)
  have q := T21.Pd.pd_sound (block_pd h) z
  have hh : 0 ≤ ∑ i ∈ range 126, ∑ j ∈ range 126,
      ((T21.Pd.ent (K.par 126) (blockP D) i j : ℤ) : ℝ)*z i*z j :=
    (by positivity : (0:ℝ) ≤ 2^(K.par 126).e*∑ i ∈ range (K.par 126).n, (z i)^2).trans q
  rw [← Fin.sum_univ_eq_sum_range] at hh
  simpa only [← Fin.sum_univ_eq_sum_range,z,Fin.ofNat_val_eq_self] using hh


theorem unflat_ix (v : I → ℝ) (r : I) : unflat v (Lift.ix r) = v r := by
  rw [unflat, if_pos (Lift.ix_lt r)]
  have h1 := r.1.isLt
  have h2 := r.2.isLt
  congr 1
  apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_ofNat, Lift.ix] <;> omega

theorem s_ix (f : ℕ → ℝ) : ∑ n ∈ range 63, f n = ∑ i : I, f (Lift.ix i) := by
  rw [← Fin.sum_univ_eq_sum_range];exact Lift.sum_ix f

theorem energy_matrix (D : K.RegDat) (w : I → ℝ) :
    energy D w = (∑ i : I, ∑ j : I,
      (metr D (min (Lift.ix i) (Lift.ix j)) (max (Lift.ix i) (Lift.ix j)) : ℝ)*w i*w j)/2^31 := by
  unfold energy U
  congr 1
  rw [r64, sum_range_succ]
  have zz (r : ℕ) : metr D (min r 63) (max r 63) = 0 := if_neg (by omega)
  have zz' (r : ℕ) : metr D (min 63 r) (max 63 r) = 0 := if_neg (by omega)
  simp only [zz', Int.cast_zero, zero_mul, sum_const_zero, add_zero]
  apply Eq.trans (s_ix _)
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ, zz];simp only [Int.cast_zero, zero_mul, add_zero]
  rw [s_ix];simp only [unflat_ix]

theorem block_le {D : K.RegDat} (h : K.firstK D = true) (a d : I → ℝ) :
    2 * 1 * ∑ i, a i*d i ≤
      (∑ i, ∑ j, a i * inverse D (Lift.ix i) (Lift.ix j) * a j) + energy D d := by
  let e : I ≃ Fin 63 := finProdFinEquiv
  have ei (i : I) : (e i : ℕ) = Lift.ix i := by change _ + _ = _; rw [Lift.ix,add_comm]
  have hf := form_nonneg h (Fin.append (fun i => d (e.symm i)) (fun i => a (e.symm i)))
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,sum_add_distrib] at hf
  have mapSum (f : Fin 63 → Fin 63 → ℝ) :
      ∑ i, ∑ j, f i j = ∑ i : I, ∑ j : I, f (e i) (e j) := by
    rw [← Equiv.sum_comp e];exact sum_congr rfl fun i _ => (Equiv.sum_comp e _).symm
  simp only [mapSum,Equiv.symm_apply_apply,ei] at hf
  have x (i j : I) : ((T21.Pd.ent (K.par 126) (blockP D) (Lift.ix i) (63+Lift.ix j) : ℤ) : ℝ) =
      if i=j then -(2^60 : ℝ) else 0 := by
    rw [entry_cross D (Lift.ix_lt i) (Lift.ix_lt j)]
    by_cases h : i=j
    · simp [h]
    · have hh : Lift.ix i ≠ Lift.ix j := fun eq => h (e.injective (Fin.ext ((ei i).trans (eq.trans (ei j).symm))))
      simp [h,hh]
  have y (i j : I) : ((T21.Pd.ent (K.par 126) (blockP D) (63+Lift.ix i) (Lift.ix j) : ℤ) : ℝ) =
      if j=i then -(2^60 : ℝ) else 0 := by
    convert x j i using 1 <;> simp [T21.Pd.ent,min_comm,max_comm]
  simp only [entry_top D (Lift.ix_lt _) (Lift.ix_lt _),entry_inv h (Lift.ix_lt _) (Lift.ix_lt _),x,y,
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
  simp_rw [mul_comm (a _) (inverse D _ _)]
  linarith only [hf]

end PB


end Region
end T21.Ref.Cell
