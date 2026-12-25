import T21.RefPairs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! The four symmetry maps of the reference family, changes of the signs of the first two coordinates, and their action on the
points and on the forces. -/

namespace T21.Ref
open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

/-- The map that changes the sign of the first coordinate if `k.1` and of the second if `k.2`. -/
abbrev Key := Bool × Bool
/-- The coordinate `m` changes its sign. -/
def sgb (k : Key) (m : ℕ) : Bool := cond (m == 0) k.1 (cond (m == 1) k.2 false)
def sg (b : Bool) : ℝ := cond b (-1) 1
theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

def symFun (k : Key) (v : V) : V := WithLp.toLp 2 fun m : Fin 3 => sg (sgb k m) * v m

private def symLin (k : Key) : V →ₗ[ℝ] V where
  toFun := symFun k
  map_add' x y := by ext m; exact mul_add _ _ _
  map_smul' c x := by ext m; exact mul_left_comm _ _ _

private def symIso (k : Key) : V →ₗᵢ[ℝ] V where
  toLinearMap := symLin k
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖symFun k x‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sq3, norm_sq3]
    have h (m : Fin 3) : symFun k x m ^ 2 = x m ^ 2 := by
      change (sg (sgb k m) * x m) ^ 2 = _
      rw [mul_pow, pow_two (sg _), sg_sq, one_mul]
    rw [h, h, h]

def symMap (k : Key) : V ≃ₗᵢ[ℝ] V := (symIso k).toLinearIsometryEquiv rfl

theorem symMap_coord (k : Key) (v : V) (m : Fin 3) : symMap k v m = sg (sgb k m) * v m := rfl

/-- The action on the labels. -/
def perm (k : Key) (i : Fin 21) : Fin 21 :=
  cond k.1 (cond k.2 (![2, 5, 0, 18, 9, 1, 16, 20, 11, 4, 19, 8, 14, 15, 12, 13, 6, 17, 3, 10, 7] i)
      (![0, 5, 2, 9, 18, 1, 6, 20, 10, 3, 8, 19, 14, 13, 12, 15, 16, 17, 4, 11, 7] i))
    (cond k.2 (![2, 1, 0, 4, 3, 5, 16, 7, 19, 18, 11, 10, 12, 15, 14, 13, 6, 17, 9, 8, 20] i) i)

/-- The code of `-x` if `b`. -/
def flip (b : Bool) (c : ℕ) : ℕ := cond b (cond (Nat.ble c 1) c (cond (Nat.beq (c % 2) 1) (c - 1) (c + 1))) c

theorem cval_flip (p : PN) (b : Bool) (c : ℕ) : cval p (flip b c) = sg b * cval p c := by
  cases b
  · simp [flip, sg]
  · have r : ∀ k, cval p (2 * k + 1) = -cval p (2 * k) := fun k => by
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k) % 2 = 0 := by omega
      have h4 : (2 * k) / 2 = k := by omega
      simp only [cval, h1, h2, h3, h4, show Nat.beq 1 1 = true from rfl, show Nat.beq 0 1 = false from rfl, cond_true, cond_false]
      ring
    have z0 : cval p 0 = 0 := (one_mul _).trans Nat.cast_zero
    rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · change cval p 0 = -1 * cval p 0; rw [z0]; norm_num
      · have h1 : Nat.ble (2 * k) 1 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
        have h2 : (2 * k) % 2 = 0 := by omega
        simp only [flip, sg, h1, h2, show Nat.beq 0 1 = false from rfl, cond_true, cond_false]
        rw [r]; ring
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : cval p 1 = 0 := by rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, r]; change -cval p 0 = 0; rw [z0, neg_zero]
        change cval p 1 = -1 * cval p 1; rw [this]; norm_num
      · have h1 : Nat.ble (2 * k + 1) 1 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        simp only [flip, sg, h1, h2, show Nat.beq 1 1 = true from rfl, cond_true, cond_false]
        rw [r, show 2 * k + 1 - 1 = 2 * k from rfl]; ring

theorem zR_cval (p : PN) (i m : ℕ) : zR p i m = cval p (crd i m) := rx_v p _

theorem perm_ok : ∀ (k : Key) (i : Fin 21) (m : Fin 3), crd (perm k i) m = flip (sgb k m) (crd i m) := by decide +kernel
theorem perm_inj : ∀ k : Key, Function.Injective (perm k) := by decide +kernel

theorem z_perm (p : PN) (k : Key) (i : Fin 21) (m : Fin 3) : zR p (perm k i) m = sg (sgb k m) * zR p i m := by
  rw [zR_cval, zR_cval, perm_ok, cval_flip]

theorem r_perm (p : PN) (k : Key) (i : Fin 21) : rR p (perm k i) = rR p i := by
  have h (m : Fin 3) : zR p (perm k i) m ^ 2 = zR p i m ^ 2 := by rw [z_perm, mul_pow, pow_two (sg _), sg_sq, one_mul]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [rR_eq, rR_eq, h0, h1, h2]

/-- The symmetry maps permute the points of every configuration of the family. -/
theorem act (p : PN) (k : Key) (i : Fin 21) : symMap k (conf p i) = conf p (perm k i) := by
  ext m
  rw [symMap_coord, conf_val, conf_val, z_perm, r_perm, mul_assoc]

theorem force_act (p : PN) (k : Key) (i : Fin 21) :
    symMap k (rowForce (conf p) i) = rowForce (conf p) (perm k i) := by
  let e := Equiv.ofBijective (perm k) ⟨perm_inj k, Finite.injective_iff_surjective.mp (perm_inj k)⟩
  have tr (x y : V) : symMap k (forceTerm x y) = forceTerm (symMap k x) (symMap k y) := by
    rw [forceTerm, forceTerm, map_smul, map_sub, map_smul, ← (symMap k).map_sub x y, (symMap k).norm_map,
      (symMap k).inner_map_map]
  calc
    _ = ∑ j, symMap k (forceTerm (conf p i) (conf p j)) := map_sum _ _ _
    _ = ∑ j, forceTerm (conf p (perm k i)) (conf p (e j)) :=
      sum_congr rfl fun j _ => by rw [tr, act, act]; rfl
    _ = _ := e.sum_comp fun j => forceTerm (conf p (perm k i)) (conf p j)

end
end T21.Ref
