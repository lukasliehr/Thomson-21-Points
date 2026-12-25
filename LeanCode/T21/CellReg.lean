import T21.CellRegBase
import T21.CellRegTraceK
import T21.CellRegS
namespace T21.Ref.Cell.Region
open Finset
namespace Trace
open CAP
abbrev J := Fin 231
def ij (n : J) : S := let p := K.pairs.getD n (0,0); (Fin.ofNat 21 p.1,Fin.ofNat 21 p.2)
def key (p : S) : Fin 231 := Fin.ofNat 231 (if p.1=p.2 then 210+p.1.val else index p.1 p.2)
theorem ordered : ∀ n : J, (ij n).1 ≤ (ij n).2 := by decide +kernel
theorem key_ij : ∀ n : J, key (ij n)=n := by decide +kernel
theorem ij_key : ∀ p : S, p.1≤p.2 → ij (key p)=p := by decide +kernel
def ordEquiv : J ≃ {s : S // s.1≤s.2} where
  toFun i := ⟨ij i,ordered i⟩
  invFun s := key s.1
  left_inv := key_ij
  right_inv s := Subtype.ext (ij_key s.1 s.2)
theorem sum_ordered (w : S → ℝ) (hz : ∀ s, ¬s.1≤s.2 → w s=0) :
    ∑ i : J, w (ij i) = ∑ s, w s := by
  calc
    _ = ∑ s : {v : S // v.1≤v.2}, w s.1 := Equiv.sum_comp ordEquiv fun s => w s.1
    _ = ∑ s ∈ univ.filter (fun s : S => s.1≤s.2), w s := by
      exact (Finset.sum_subtype _ (by simp) _).symm
    _ = _ := Finset.sum_subset (filter_subset _ _) fun s _ hn => hz s (by simpa using hn)

noncomputable def N (D : K.RegDat) (r c : I) : ℝ := PB.inverse D (Lift.ix r) (Lift.ix c)
noncomputable def G (D : K.RegDat) (R : RegR) (s t : J) : ℝ :=
  Lift.tr (phi R) (N D) (ij s) (ij t)
noncomputable def B (A : ℕ) (s t : J) : ℝ := T21.Pd.ent (K.par 231) A s t

theorem positive {A : ℕ} (h : T21.Pd.pd (K.par 231) A=true) (v : J → ℝ) :
    0 ≤ ∑ s, ∑ t, v s*v t*B A s t := by
  let z := fun i : ℕ => v (Fin.ofNat 231 i)
  have u := T21.Pd.pd_sound h z
  have h0 : 0 ≤ ∑ i ∈ range 231, ∑ j ∈ range 231,
      ((T21.Pd.ent (K.par 231) A i j : ℤ) : ℝ)*z i*z j :=
    (by positivity : (0:ℝ) ≤ 2^(K.par 231).e*∑ i ∈ range (K.par 231).n, (z i)^2).trans u
  rw [← Fin.sum_univ_eq_sum_range] at h0
  simpa only [← Fin.sum_univ_eq_sum_range, z, Fin.ofNat_val_eq_self, B, mul_left_comm,mul_comm,mul_assoc] using h0

theorem rounded_matrix {M : J → J → ℝ} {A : ℕ}
    (hp : T21.Pd.pd (K.par 231) A=true)
    (hr : ∀ s t : J, |(if s=t then (32*2^60-231 : ℝ) else 0) - B A s t - 2^60*M s t| ≤ 1)
    (v : J → ℝ) : ∑ s, ∑ t, v s*v t*M s t ≤ 32*∑ i, (v i)^2 := by
  have step (s t : J) : v s*v t*(2^60*M s t) + v s*v t*B A s t ≤
      (if s=t then (32*2^60-231)*(v s)^2 else 0) + ((v s)^2+(v t)^2)/2 := by
    have hh := abs_mul (v s*v t) ((if s=t then (32*2^60-231 : ℝ) else 0) - B A s t - 2^60*M s t)
    have bd := (mul_le_mul_of_nonneg_left (hr s t) (abs_nonneg (v s*v t)))
    rw [← hh, mul_one] at bd
    have a := (abs_le.mp bd).1
    rw [abs_mul] at a
    have b := sq_nonneg (|v s|-|v t|)
    rw [sub_sq,sq_abs,sq_abs] at b
    split_ifs at a ⊢ with he
    · subst t; nlinarith only [a,b]
    · nlinarith only [a,b]
  have H := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=univ) fun t _ => step s t
  have move : ∀ s t, v s*v t*(2^60*M s t) = 2^60*(v s*v t*M s t) := fun _ _ => by ring
  simp only [move,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,div_eq_mul_inv,add_mul,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← sum_mul] at H
  linarith only [H,positive hp v]

theorem rounded {D : K.RegDat} {R : RegR} {A : ℕ}
    (hp : T21.Pd.pd (K.par 231) A=true)
    (hr : ∀ s t : J, |(if s=t then (32*2^60-231 : ℝ) else 0) - B A s t - 2^60*G D R s t| ≤ 1)
    (v : J → ℝ) : ∑ s, ∑ t, v s*v t*G D R s t ≤ 32*∑ i, (v i)^2 := by
  have step (s t : J) : v s*v t*(2^60*G D R s t) + v s*v t*B A s t ≤
      (if s=t then (32*2^60-231)*(v s)^2 else 0) + ((v s)^2+(v t)^2)/2 := by
    have hh := abs_mul (v s*v t) ((if s=t then (32*2^60-231 : ℝ) else 0) - B A s t - 2^60*G D R s t)
    have bd := (mul_le_mul_of_nonneg_left (hr s t) (abs_nonneg (v s*v t)))
    rw [← hh, mul_one] at bd
    have a := (abs_le.mp bd).1
    rw [abs_mul] at a
    have b := sq_nonneg (|v s|-|v t|)
    rw [sub_sq,sq_abs,sq_abs] at b
    split_ifs at a ⊢ with he
    · subst t; nlinarith only [a,b]
    · nlinarith only [a,b]
  have H := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=univ) fun t _ => step s t
  have move : ∀ s t, v s*v t*(2^60*G D R s t) = 2^60*(v s*v t*G D R s t) := fun _ _ => by ring
  simp only [move,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,div_eq_mul_inv,add_mul,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← sum_mul] at H
  linarith only [H,positive hp v]

theorem squares {D : K.RegDat} {R : RegR} (hb : K.firstK D=true) {A : ℕ}
    (hp : T21.Pd.pd (K.par 231) A=true)
    (entries : ∀ s t : J, |(if s=t then (32*2^60-231 : ℝ) else 0) - B A s t - 2^60*G D R s t| ≤ 1)
    (d : Config) (k : ℝ) :
    2^68 * R.sq d ≤ 4*(2^40*∑ i, ‖d i‖^2)*U (metr D) (vec (co d) k) := by
  have hh := Lift.lift (fun s : J => phi R (ij s)) (N D) (energy D) (energy_hom D) (C:=1) (Γ:=32)
    (by norm_num) (by norm_num) (PB.block_le hb) (rounded hp entries) (flat d)
  have hz (s : S) (h : ¬s.1≤s.2) : (Lift.zf (phi R) (flat d) s)^2=0 := by
    have ne : s.1 ≠ s.2 := fun e => h (le_of_eq e)
    simp [feature_eq,ne,show ¬s.1<s.2 from fun ht => h ht.le]
  change 1^2*(∑ s : J, (Lift.zf (phi R) (flat d) (ij s))^2) ≤ _ at hh
  rw [sum_ordered _ hz, feature_sum, norm_flat, energy_flat D d k] at hh
  linarith only [hh]
noncomputable def energy24 (m : ℕ) (v : I → ℝ) := U (mzM m) (unflat v) / 2^29
theorem energy24_hom (m : ℕ) (c : ℝ) (w : I → ℝ) :
    energy24 m (fun i => c*w i) = c^2*(energy24 m w) := by
  have h (r : ℕ) : unflat (fun i => c*w i) r = c*unflat w r := by
    by_cases hr : r<63 <;> simp [unflat,hr]
  unfold energy24 U
  simp only [h, ← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
theorem energy24_flat (m : ℕ) (d : Config) (k : ℝ) :
    energy24 m (flat d) = U (mzM m) (vec (co d) k) / 2^29 := by
  unfold energy24 U
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i<63 <;> by_cases hj : j<63
  · simp [unflat,vec,flat,co,hi,hj]
  all_goals have hh : ¬max i j<63 := by omega
            simp [mzM,hh]

theorem sq_of_entries {R : Rg} {l a b nu : ℕ} {C : Cs} (N : I → I → ℝ) {Q : ℕ}
    (hN : ∀ u d : I → ℝ, 2*1*∑ i,u i*d i ≤ (∑ i,∑ j,u i*N i j*u j)+energy24 R.M d)
    (hp : T21.Pd.pd (K.par 231) Q=true)
    (hr : ∀ s t : J, |(if s=t then (32*2^60-231 : ℝ) else 0)- B Q s t -
       2^60*Lift.tr (phi (rgR R l a b nu C)) N (ij s) (ij t)| ≤ 1) :
    SqOk R l a b nu C := by
  intro d k
  let rr := rgR R l a b nu C
  have hg := rounded_matrix hp hr
  have hh := Lift.lift (fun s : J => phi rr (ij s)) N (energy24 R.M) (energy24_hom R.M)
    (C:=1) (Γ:=32) (by norm_num) (by norm_num) hN hg (flat d)
  have hz (s : S) (h : ¬s.1≤s.2) : (Lift.zf (phi rr) (flat d) s)^2=0 := by
    have ne : s.1 ≠ s.2 := fun e => h (le_of_eq e)
    simp [feature_eq,ne,show ¬s.1<s.2 from fun ht => h ht.le]
  change 1^2*(∑ s : J, (Lift.zf (phi rr) (flat d) (ij s))^2) ≤ _ at hh
  rw [sum_ordered _ hz,feature_sum,norm_flat,energy24_flat R.M d k] at hh
  change 2^68*rr.sq d ≤ _
  linarith only [hh]
end Trace

end T21.Ref.Cell.Region
