import T21.CellMomentK
import T21.CellStep
import T21.RefTab
namespace T21.Ref.Cert
open CAP Cell Finset
theorem dec37_eq (x j : ℕ) : dec 37 37 x j = (slot 37 x j : ℤ)-2^36 := by
  change ((Nat.land (slot 37 x j) (mask 37) : ℕ) : ℤ)-_ = _
  rw [show Nat.land (slot 37 x j) (mask 37) = slot 37 x j by
    change (slot 37 x j &&& mask 37) = _
    rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (slot_lt _ _ _)]]
  rfl
theorem mx0 (D : Dat) (i : Nat) : (xP D i).x = (mx D.x 0 i : ℤ)-2^36 := dec37_eq _ _
theorem mx1 (D : Dat) (i : Nat) : (xP D i).y = (mx D.x 1 i : ℤ)-2^36 := dec37_eq _ _
theorem mx2 (D : Dat) (i : Nat) : (xP D i).z = (mx D.x 2 i : ℤ)-2^36 := dec37_eq _ _
theorem momNat_sound {D : Dat} {k l v : Nat} {f g : V3 ℤ → ℤ}
    (hf : ∀ i, f (xP D i) = (mx D.x k i : ℤ)-2^36)
    (hg : ∀ i, g (xP D i) = (mx D.x l i : ℤ)-2^36)
    (h : momNatK D.x k l v = true) : mom D f g = (v : ℤ)-2^80 := by
  have H := of_decide_eq_true h
  change sm _ 21+21*2^72+2^80 = 2^36*sm _ 21+v at H
  simp only [sm_eq] at H
  have H := congrArg (fun n : Nat => (n : ℤ)) H
  push_cast at H
  rw [mom,intAr_eq,sumN_eq]
  change ∑ i ∈ range 21, f (xP D i)*g (xP D i) = _
  simp_rw [hf,hg]
  have E : ∀ i, ((mx D.x k i : ℤ)-2^36)*(mx D.x l i-2^36) =
      mx D.x k i * (mx D.x l i : ℤ) - 2^36*(mx D.x k i+mx D.x l i : ℤ)+2^72 := by intro i; ring
  simp_rw [E]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range]
  norm_num at H ⊢
  linarith
end T21.Ref.Cert
