import T21.CellK
import T21.CellEv

/-! **Soundness of the assembly of a centre** (`T21/CellK.lean`): the number is the packed sum of the blocks of the pairs. -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd

theorem sl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem na (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nm (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem ns (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem bt {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

section
variable (C : ℕ)
/-- The coordinates with and without the offset. -/
def kk (i a : ℕ) : ℕ := slot 22 C (3 * i + a)
def zz (i a : ℕ) : ℤ := kk C i a - 2097152

theorem kk_lt (i a : ℕ) : kk C i a < 2 ^ 22 := slot_lt _ _ _

theorem e94 : 2 ^ 94 = pB 1 := pB_of rfl
theorem e188 : 2 ^ 188 = pB 2 := pB_of rfl
theorem e6016 : 2 ^ 6016 = pB 64 := pB_of rfl
theorem e12032 : 2 ^ 12032 = pB 128 := pB_of rfl

/-- The point `i` as the program has it. -/
def pt (i : ℕ) : Pt where
  r := kk C i 0 + kk C i 1 * pB 1 + kk C i 2 * pB 2
  c := kk C i 0 + kk C i 1 * pB 64 + kk C i 2 * pB 128
  v := kk C i 2 + kk C i 1 * pB 1 + kk C i 0 * pB 2
  K := (kk C i 0 + kk C i 1 * pB 64 + kk C i 2 * pB 128) * (kk C i 0 + kk C i 1 * pB 1 + kk C i 2 * pB 2)
  F := ec * (kk C i 0 + kk C i 1 * pB 1 + kk C i 2 * pB 2)
  G := (kk C i 0 + kk C i 1 * pB 64 + kk C i 2 * pB 128) * er
  s := kk C i 0 * kk C i 0 + kk C i 1 * kk C i 1 + kk C i 2 * kk C i 2
  e := 4194304 * (kk C i 0 + kk C i 1 + kk C i 2) + 1099511627776 - (kk C i 0 * kk C i 0 + kk C i 1 * kk C i 1 + kk C i 2 * kk C i 2 + 13194139533312)

/-- `2 ^ 40 (1 - |c_i|²)`. -/
def ee (i : ℕ) : ℤ := 1099511627776 - (zz C i 0 ^ 2 + zz C i 1 ^ 2 + zz C i 2 ^ 2)

def nodeOk (i : ℕ) : Prop := ((pt C i).e : ℤ) = ee C i ∧ 0 ≤ ee C i ∧ ee C i ≤ 65536

/-- The program for the point `i`, with the values of the long numbers. -/
theorem mkPt_eq (i : ℕ) (F : Pt → Bool) : mkPt er ec C i F =
    (Nat.ble (kk C i 0 * kk C i 0 + (kk C i 1 * kk C i 1 + kk C i 2 * kk C i 2) + 13194139533312) (4194304 * (kk C i 0 + (kk C i 1 + kk C i 2)) + 1099511627776) &&
    (Nat.ble (pt C i).e 65536 && F (pt C i))) := by
  have a0 : slot 22 C (Nat.mul 3 i) = kk C i 0 := rfl
  have a1 : slot 22 C (Nat.add (Nat.mul 3 i) 1) = kk C i 1 := rfl
  have a2 : slot 22 C (Nat.add (Nat.mul 3 i) 2) = kk C i 2 := rfl
  unfold mkPt pt
  rw [a0, a1, a2]
  generalize kk C i 0 = x
  generalize kk C i 1 = y
  generalize kk C i 2 = z
  simp only [frcN_eq, sl, na, nm, ns, ← e94, ← e188, ← e6016, ← e12032, add_assoc]

theorem mkPt_sound {i : ℕ} {F : Pt → Bool} (h : mkPt er ec C i F = true) : nodeOk C i ∧ F (pt C i) = true := by
  rw [mkPt_eq] at h
  have h1 := Nat.le_of_ble_eq_true (bt h).1
  have h2 := Nat.le_of_ble_eq_true (bt (bt h).2).1
  refine ⟨?_, (bt (bt h).2).2⟩
  have e0 : (pt C i).e = 4194304 * (kk C i 0 + kk C i 1 + kk C i 2) + 1099511627776 - (kk C i 0 * kk C i 0 + kk C i 1 * kk C i 1 + kk C i 2 * kk C i 2 + 13194139533312) := rfl
  have e : ((pt C i).e : ℤ) = ee C i := by
    have le : kk C i 0 * kk C i 0 + kk C i 1 * kk C i 1 + kk C i 2 * kk C i 2 + 13194139533312 ≤ 4194304 * (kk C i 0 + kk C i 1 + kk C i 2) + 1099511627776 :=
      calc _ = kk C i 0 * kk C i 0 + (kk C i 1 * kk C i 1 + kk C i 2 * kk C i 2) + 13194139533312 := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    rw [e0, ee, zz, zz, zz, Nat.cast_sub le]
    push_cast
    ring
  refine ⟨e, ?_, ?_⟩
  · rw [← e]; exact Int.natCast_nonneg _
  · rw [← e]; exact_mod_cast h2

/-- The first `n` points, the last one first. -/
def lst : ℕ → List Pt
  | 0 => []
  | n + 1 => pt C n :: lst n

theorem pts_succ (a b C n : ℕ) (F : List Pt → Bool) : pts a b C (n + 1) F = pts a b C n fun l => mkPt a b C n fun p => F (p :: l) := by unfold pts; rfl
theorem pts_zero (a b C : ℕ) (F : List Pt → Bool) : pts a b C 0 F = F [] := by unfold pts; rfl

theorem pts_sound (n : ℕ) : ∀ F : List Pt → Bool, pts er ec C n F = true → (∀ i < n, nodeOk C i) ∧ F (lst C n) = true := by
  induction n with
  | zero => exact fun F h => ⟨fun i h => absurd h (Nat.not_lt_zero _), by rw [pts_zero] at h; exact h⟩
  | succ n ih =>
    intro F h
    rw [pts_succ] at h
    have a := ih _ h
    have b := mkPt_sound C a.2
    refine ⟨fun i hi => ?_, b.2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | q
    · exact a.1 i q
    · exact q ▸ b.1

/-! ### The scalars of a pair -/

def nn (i j : ℕ) : ℕ := (pt C i).s + (pt C j).s - 2 * slot 94 ((pt C i).r * (pt C j).v) 2

theorem nn_eq (i j : ℕ) : (nn C i j : ℤ) = (zz C i 0 - zz C j 0) ^ 2 + (zz C i 1 - zz C j 1) ^ 2 + (zz C i 2 - zz C j 2) ^ 2 := by
  have h : slot 94 ((pt C i).r * (pt C j).v) 2 = kk C i 0 * kk C j 0 + kk C i 1 * kk C j 1 + kk C i 2 * kk C j 2 := by
    let f : ℕ → ℕ := fun n => if n = 0 then kk C i 0 * kk C j 2 else if n = 1 then kk C i 0 * kk C j 1 + kk C i 1 * kk C j 2 else
      if n = 2 then kk C i 0 * kk C j 0 + kk C i 1 * kk C j 1 + kk C i 2 * kk C j 2 else if n = 3 then kk C i 1 * kk C j 0 + kk C i 2 * kk C j 1 else
      kk C i 2 * kk C j 0
    have m : ∀ a b, kk C i a * kk C j b < 2 ^ 44 := fun a b => by
      have := Nat.mul_lt_mul'' (kk_lt C i a) (kk_lt C j b)
      rwa [← pow_add] at this
    have e : (pt C i).r * (pt C j).v = packSum 94 5 f := by
      have p : packSum 94 5 f = ∑ k ∈ range 5, f k * pB k := sum_congr rfl fun k _ => by rw [pB_def]
      have p3 : pB 3 = pB 1 * pB 1 * pB 1 := by rw [← pB_two]; exact pB_add 2 1
      have p4 : pB 4 = pB 1 * pB 1 * (pB 1 * pB 1) := by rw [← pB_two]; exact pB_add 2 2
      rw [p]
      simp only [sum_range_succ, sum_range_zero, f, pt, p3, p4, pB_two, pB_zero]
      norm_num
      ring
    rw [e, slot_packSum 94 5 f (fun k hk => ?_) 2 (by norm_num)]
    · simp [f]
    · have m00 := m 0 0; have m01 := m 0 1; have m02 := m 0 2; have m10 := m 1 0; have m11 := m 1 1; have m12 := m 1 2
      have m20 := m 2 0; have m21 := m 2 1; have m22 := m 2 2
      simp only [f]
      split_ifs <;> omega
  unfold nn
  rw [h, Nat.cast_sub]
  · simp only [pt, zz]
    push_cast
    ring
  · simp only [pt]
    have := fun a => Nat.cast_le (α := ℤ).mpr (le_refl a)
    zify
    nlinarith [sq_nonneg ((kk C i 0 : ℤ) - kk C j 0), sq_nonneg ((kk C i 1 : ℤ) - kk C j 1), sq_nonneg ((kk C i 2 : ℤ) - kk C j 2)]

def uu (i j : ℕ) : ℕ := isq (nn C i j)
def aa3 (i j : ℕ) : ℕ := Nat.shiftRight (uu C i j * uu C i j * uu C i j) 98
def bb3 (i j : ℕ) : ℕ := Nat.shiftRight (aa3 C i j) 26
def aa5 (i j : ℕ) : ℕ := Nat.shiftRight (uu C i j * uu C i j * aa3 C i j) 126
def ss8 (i j : ℕ) : ℕ := Nat.shiftRight (((pt C i).e + (pt C j).e) * aa3 C i j) 39
def aa8 (i j : ℕ) : ℕ := 8 * aa3 C i j - ss8 C i j

/-- The test of the reciprocal chord. -/
def tst (i j : ℕ) : Prop :=
  1393796574908084934183468428242578257575936 ≤ uu C i j * uu C i j * nn C i j ∧ uu C i j * uu C i j * nn C i j ≤ 1393796574908163946345982392040522594123776

/-- The difference of two points. -/
def dz (i j a : ℕ) : ℤ := zz C i a - zz C j a
def id3 (a b : ℕ) : ℤ := if a = b then 1 else 0

/-- The blocks `(i, i)`, `(j, j)`, `(j, i)` and the columns of a pair. -/
def tp (i j a b : ℕ) : ℤ := 6 * aa5 C i j * (dz C i j a * dz C i j b) - bb3 C i j * (zz C i a * dz C i j b + dz C i j a * zz C i b) +
  (uu C i j * 2 ^ 16 - aa3 C i j * 2 ^ 15) * id3 a b
def tq (i j a b : ℕ) : ℤ := 6 * aa5 C i j * (dz C i j a * dz C i j b) + bb3 C i j * (zz C j a * dz C i j b + dz C i j a * zz C j b) +
  (uu C i j * 2 ^ 16 - aa3 C i j * 2 ^ 15) * id3 a b
def tc (i j a b : ℕ) : ℤ := -(6 * aa5 C i j * (dz C i j a * dz C i j b)) + bb3 C i j * (dz C i j a * zz C i b - zz C j a * dz C i j b) +
  aa3 C i j * 2 ^ 15 * id3 a b
def lp (i j a : ℕ) : ℤ := -(aa8 C i j * dz C i j a) + uu C i j * 2 ^ 4 * zz C i a
def lq (i j a : ℕ) : ℤ := aa8 C i j * dz C i j a + uu C i j * 2 ^ 4 * zz C j a
end

/-! ### The numbers of blocks -/

theorem bl_eq (t : ℕ → ℕ → ℤ) : bl t = t 0 0 + t 0 1 * pB 1 + t 0 2 * (pB 1 * pB 1) + (t 1 0 + t 1 1 * pB 1 + t 1 2 * (pB 1 * pB 1)) * pB 64 +
    (t 2 0 + t 2 1 * pB 1 + t 2 2 * (pB 1 * pB 1)) * (pB 64 * pB 64) := by
  have a2 : pB 66 = pB 64 * (pB 1 * pB 1) := by rw [← pB_two]; exact pB_add 64 2
  have a5 : pB 129 = pB 64 * pB 64 * pB 1 := by rw [← pB_128]; exact pB_add 128 1
  simp only [bl, sum_range_succ, sum_range_zero, zero_add, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, a2, a5,
    pB_two, pB_65, pB_128, pB_130, pB_zero]
  push_cast
  ring

theorem cl_eq (l : ℕ → ℤ) : cl l = l 0 + l 1 * pB 64 + l 2 * (pB 64 * pB 64) := by
  simp only [cl, sum_range_succ, sum_range_zero, zero_add, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, pB_128, pB_zero]
  push_cast
  ring

theorem npw (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem er_eq : er = 2097152 * (1 + (pB 1 + pB 1 * pB 1)) := by
  rw [← pB_two]
  unfold er
  rw [npw, npw, nm, na, na, e94, e188]
theorem ec_eq : ec = 2097152 * (1 + (pB 64 + pB 64 * pB 64)) := by
  rw [← pB_128]
  unfold ec
  rw [npw, npw, nm, na, na, e6016, e12032]
theorem J_eq : J = 1 + (pB 64 * pB 1 + pB 64 * pB 64 * (pB 1 * pB 1)) := by
  rw [← pB_65, ← pB_130]
  unfold J
  rw [npw, npw, na, na, show 2 ^ 6110 = pB 65 from pB_of rfl, show 2 ^ 12220 = pB 130 from pB_of rfl]

section
variable (C : ℕ)
theorem r_z (i : ℕ) : ((pt C i).r : ℤ) = kk C i 0 + kk C i 1 * pB 1 + kk C i 2 * (pB 1 * pB 1) := by simp only [pt, pB_two]; push_cast; ring
theorem c_z (i : ℕ) : ((pt C i).c : ℤ) = kk C i 0 + kk C i 1 * pB 64 + kk C i 2 * (pB 64 * pB 64) := by simp only [pt, pB_128]; push_cast; ring
theorem K_z (i : ℕ) : ((pt C i).K : ℤ) = (pt C i).c * (pt C i).r := by simp only [pt]; push_cast; ring
theorem F_z (i : ℕ) : ((pt C i).F : ℤ) = 2097152 * (1 + (pB 64 + pB 64 * pB 64)) * (pt C i).r := by simp only [pt, ec_eq]; push_cast; ring
theorem G_z (i : ℕ) : ((pt C i).G : ℤ) = (pt C i).c * (2097152 * (1 + (pB 1 + pB 1 * pB 1))) := by simp only [pt, er_eq]; push_cast; ring

/-- The numbers of a pair, without the names of the program. -/
def Y2 (i j : ℕ) : ℕ := (pt C j).c * (pt C i).r + (pt C i).c * (pt C j).r
def Q1 (i j : ℕ) : ℕ := 6 * aa5 C i j * ((pt C i).K + (pt C j).K)
def Q2 (i j : ℕ) : ℕ := 6 * aa5 C i j * Y2 C i j + aa3 C i j * 2 ^ 15 * J

def pP (i j : ℕ) : ℕ := Q1 C i j + uu C i j * 2 ^ 16 * J + bb3 C i j * (Y2 C i j + ((pt C i).F + (pt C i).G))
def pN (i j : ℕ) : ℕ := Q2 C i j + bb3 C i j * (2 * (pt C i).K + ((pt C j).F + (pt C j).G))
def qP (i j : ℕ) : ℕ := Q1 C i j + uu C i j * 2 ^ 16 * J + bb3 C i j * (Y2 C i j + ((pt C j).F + (pt C j).G))
def qN (i j : ℕ) : ℕ := Q2 C i j + bb3 C i j * (2 * (pt C j).K + ((pt C i).F + (pt C i).G))
def cP (i j : ℕ) : ℕ := Q2 C i j + bb3 C i j * ((pt C i).K + (pt C j).K + ((pt C i).F + (pt C j).G))
def cN (i j : ℕ) : ℕ := Q1 C i j + bb3 C i j * (2 * ((pt C j).c * (pt C i).r) + ((pt C i).G + (pt C j).F))
def lP (i j : ℕ) : ℕ := aa8 C i j * (pt C j).c + uu C i j * 2 ^ 4 * (pt C i).c
def lN (i j : ℕ) : ℕ := aa8 C i j * (pt C i).c + uu C i j * 2 ^ 4 * ec
def mP (i j : ℕ) : ℕ := aa8 C i j * (pt C i).c + uu C i j * 2 ^ 4 * (pt C j).c
def mN (i j : ℕ) : ℕ := aa8 C i j * (pt C j).c + uu C i j * 2 ^ 4 * ec

theorem pp_z (i j : ℕ) : (pP C i j : ℤ) - pN C i j = bl (tp C i j) := by
  unfold pP pN
  rw [bl_eq]
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  simp only [Q1, Q2, Y2, J_eq, tp, id3, dz, zz, if_neg h01, if_neg h02, if_neg h12, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm, if_true]
  push_cast
  simp only [K_z, F_z, G_z, r_z, c_z]
  ring
theorem qq_z (i j : ℕ) : (qP C i j : ℤ) - qN C i j = bl (tq C i j) := by
  unfold qP qN
  rw [bl_eq]
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  simp only [Q1, Q2, Y2, J_eq, tq, id3, dz, zz, if_neg h01, if_neg h02, if_neg h12, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm, if_true]
  push_cast
  simp only [K_z, F_z, G_z, r_z, c_z]
  ring
theorem qp_z (i j : ℕ) : (cP C i j : ℤ) - cN C i j = bl (tc C i j) := by
  unfold cP cN
  rw [bl_eq]
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  simp only [Q1, Q2, Y2, J_eq, tc, id3, dz, zz, if_neg h01, if_neg h02, if_neg h12, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm, if_true]
  push_cast
  simp only [K_z, F_z, G_z, r_z, c_z]
  ring
theorem lp_z (i j : ℕ) : (lP C i j : ℤ) - lN C i j = cl (lp C i j) := by
  unfold lP lN
  rw [cl_eq]
  simp only [ec_eq, lp, dz, zz]
  push_cast
  simp only [c_z]
  ring
theorem lq_z (i j : ℕ) : (mP C i j : ℤ) - mN C i j = cl (lq C i j) := by
  unfold mP mN
  rw [cl_eq]
  simp only [ec_eq, lq, dz, zz]
  push_cast
  simp only [c_z]
  ring
/-- The block of the radial square. -/
def tr2 (m i a b : ℕ) : ℤ := m * (zz C i a * zz C i b)
theorem rr_z (m i : ℕ) : ((m * ((pt C i).K + ec * er) : ℕ) : ℤ) - (m * ((pt C i).F + (pt C i).G) : ℕ) = bl (tr2 C m i) := by
  rw [bl_eq]
  simp only [ec_eq, er_eq, tr2, zz]
  push_cast
  simp only [K_z, F_z, G_z, r_z, c_z]
  ring

/-! ### The loops -/

theorem inn_nil (J' ec' : ℕ) (p : Pt) (si sb : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (sj cu ce dp dn ap an : ℕ) :
    inn J' ec' p si sb F [] sj cu ce dp dn ap an = F cu ce dp dn ap an := by unfold inn; rfl

theorem inn_cons (i j si sb : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (l : List Pt) (sj cu ce dp dn ap an : ℕ) :
    inn J ec (pt C i) si sb F (pt C j :: l) sj cu ce dp dn ap an =
      ((Nat.ble 1393796574908084934183468428242578257575936 (uu C i j * uu C i j * nn C i j) &&
        Nat.ble (uu C i j * uu C i j * nn C i j) 1393796574908163946345982392040522594123776) &&
      inn J ec (pt C i) si sb F l (sj - 282) (cu + uu C i j) (ce + uu C i j * ((pt C i).e + (pt C j).e))
        (dp + (pP C i j + lP C i j * 2 ^ sb)) (dn + (pN C i j + lN C i j * 2 ^ sb))
        (ap * 2 ^ 18048 + (cP C i j * 2 ^ si + (qP C i j * 2 ^ sj + mP C i j * 2 ^ 5922)))
        (an * 2 ^ 18048 + (cN C i j * 2 ^ si + (qN C i j * 2 ^ sj + mN C i j * 2 ^ 5922)))) := by
  unfold inn blk
  simp only [frcN_eq, na, nm, ns, sl, pP, pN, qP, qN, cP, cN, lP, lN, mP, mN, Q1, Q2, Y2, aa8, ss8, aa5, bb3, aa3, uu, nn]

theorem lst_succ (n : ℕ) : lst C (n + 1) = pt C n :: lst C n := rfl

/-- The part of the pair `(i, j)` in the rows of `j`. -/
def upz (i j : ℕ) : ℤ := (bl (tc C i j) * pB (3 * i) + bl (tq C i j) * pB (3 * j) + cl (lq C i j) * pB 63) * pB (192 * j)
/-- The part of the pair `(i, j)` in the rows of `i`. -/
def dgz (i j : ℕ) : ℤ := bl (tp C i j) + cl (lp C i j) * pB (63 - 3 * i)

theorem inn_sound {i : ℕ} (hi : i ≤ 20) {F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} : ∀ (n cu ce dp dn ap an : ℕ),
    inn J ec (pt C i) (282 * i) (5922 - 282 * i) F (lst C n) (282 * (n - 1)) cu ce dp dn ap an = true →
    ∃ cu' ce' dp' dn' ap' an', F cu' ce' dp' dn' ap' an' = true ∧ (∀ j < n, tst C i j) ∧ cu' = cu + ∑ j ∈ range n, uu C i j ∧
      ce' = ce + ∑ j ∈ range n, uu C i j * ((pt C i).e + (pt C j).e) ∧ (dp' : ℤ) - dn' = dp - dn + ∑ j ∈ range n, dgz C i j ∧
      (ap' : ℤ) - an' = (ap - an) * pB (192 * n) + ∑ j ∈ range n, upz C i j := by
  have h192 : 2 ^ 18048 = pB 192 := pB_of rfl
  have h63 : 2 ^ 5922 = pB 63 := pB_of rfl
  have hsi : 2 ^ (282 * i) = pB (3 * i) := pB_of (by ring)
  have hsb : 2 ^ (5922 - 282 * i) = pB (63 - 3 * i) := pB_of (by omega)
  intro n
  induction n with
  | zero =>
    intro cu ce dp dn ap an h
    rw [show lst C 0 = [] from rfl, inn_nil] at h
    exact ⟨cu, ce, dp, dn, ap, an, h, fun j hj => absurd hj (Nat.not_lt_zero _), by simp, by simp, by simp, by simp [pB_zero]⟩
  | succ n ih =>
    intro cu ce dp dn ap an h
    rw [lst_succ, inn_cons, show 282 * (n + 1 - 1) - 282 = 282 * (n - 1) by omega, show n + 1 - 1 = n by omega] at h
    have hsj : 2 ^ (282 * n) = pB (3 * n) := pB_of (by ring)
    rw [h192, h63, hsi, hsb, hsj] at h
    have t := bt (bt h).1
    obtain ⟨cu', ce', dp', dn', ap', an', h1, h2, h3, h4, h5, h6⟩ := ih _ _ _ _ _ _ (bt h).2
    refine ⟨cu', ce', dp', dn', ap', an', h1, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with q | q
      · exact h2 j q
      · rw [q]; exact ⟨Nat.le_of_ble_eq_true t.1, Nat.le_of_ble_eq_true t.2⟩
    · rw [h3, sum_range_succ]; ring
    · rw [h4, sum_range_succ]; ring
    · rw [h5, sum_range_succ, dgz, ← pp_z, ← lp_z]; push_cast; ring
    · rw [h6, sum_range_succ, upz, ← qp_z, ← qq_z, ← lq_z, show 192 * (n + 1) = 192 + 192 * n by ring, pB_add]; push_cast; ring

theorem out_nil (J' ec' m EE : ℕ) (F : ℕ → ℕ → ℕ → ℕ → Bool) (i cu ce tp tn : ℕ) : out J' ec' m EE F [] i cu ce tp tn = F cu ce tp tn := by unfold out; rfl
theorem out_cons (J' ec' m EE : ℕ) (F : ℕ → ℕ → ℕ → ℕ → Bool) (p : Pt) (l : List Pt) (i cu ce tp tn : ℕ) :
    out J' ec' m EE F (p :: l) i cu ce tp tn = inn J' ec' p (282 * i) (5922 - 282 * i)
      (fun cu ce dp dn ap an => out J' ec' m EE F l (i - 1) cu ce (tp + (ap + dp * 2 ^ (18330 * i))) (tn + (an + dn * 2 ^ (18330 * i)))) l (282 * i - 282) cu ce
      (m * (p.K + EE)) (m * (p.F + p.G)) 0 0 := by
  unfold out
  simp only [frcN_eq, na, nm, ns, sl]

/-- All parts of the point `i`. -/
def rwz (m i : ℕ) : ℤ := ∑ j ∈ range i, upz C i j + (bl (tr2 C m i) + ∑ j ∈ range i, dgz C i j) * pB (195 * i)

theorem out_sound {m : ℕ} {F : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ (n cu ce tp tn : ℕ), n ≤ 21 → out J ec m (ec * er) F (lst C n) (n - 1) cu ce tp tn = true →
    ∃ cu' ce' tp' tn', F cu' ce' tp' tn' = true ∧ (∀ i < n, ∀ j < i, tst C i j) ∧ cu' = cu + ∑ i ∈ range n, ∑ j ∈ range i, uu C i j ∧
      ce' = ce + ∑ i ∈ range n, ∑ j ∈ range i, uu C i j * ((pt C i).e + (pt C j).e) ∧ (tp' : ℤ) - tn' = tp - tn + ∑ i ∈ range n, rwz C m i := by
  intro n
  induction n with
  | zero =>
    intro cu ce tp tn _ h
    rw [show lst C 0 = [] from rfl, out_nil] at h
    exact ⟨cu, ce, tp, tn, h, fun j hj => absurd hj (Nat.not_lt_zero _), by simp, by simp, by simp⟩
  | succ n ih =>
    intro cu ce tp tn hn h
    rw [lst_succ, out_cons, show n + 1 - 1 = n by omega, show 282 * n - 282 = 282 * (n - 1) by omega,
      show 2 ^ (18330 * n) = pB (195 * n) from pB_of (by ring)] at h
    obtain ⟨cu1, ce1, dp, dn, ap, an, h1, h2, h3, h4, h5, h6⟩ := inn_sound C (by omega) n _ _ _ _ _ _ h
    obtain ⟨cu', ce', tp', tn', g1, g2, g3, g4, g5⟩ := ih _ _ _ _ (by omega) h1
    refine ⟨cu', ce', tp', tn', g1, fun i hi => ?_, ?_, ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | q
      · exact g2 i q
      · rw [q]; exact h2
    · rw [g3, h3, sum_range_succ]; ring
    · rw [g4, h4, sum_range_succ]; ring
    · rw [rr_z] at h5
      rw [g5, sum_range_succ, rwz, ← h5]
      have h6 : (ap : ℤ) - an = ∑ j ∈ range n, upz C n j := by simpa using h6
      rw [← h6]
      push_cast
      ring

/-! ### The matrix -/

/-- The matrix of a pair, `j < i`. -/
def mpr (i j r s : ℕ) : ℤ := bk1 j i (tc C i j) r s + bk1 j j (tq C i j) r s + bor j (lq C i j) r s + (bk1 i i (tp C i j) r s + bor i (lp C i j) r s)
/-- The matrix of a centre, without the last entry. -/
def mct (m r s : ℕ) : ℤ := ∑ i ∈ range 21, (∑ j ∈ range i, mpr C i j r s + bk1 i i (tr2 C m i) r s)

theorem ev_mct (m : ℕ) : ev (mct C m) = ∑ i ∈ range 21, rwz C m i := by
  unfold mct
  rw [ev_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [ev_add, ev_sum, ev_bk1 hi hi, rwz, add_mul, sum_mul, ← add_assoc, add_right_comm, ← sum_add_distrib,
    show 192 * i + 3 * i = 195 * i by ring]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj := (mem_range.mp hj).trans hi
  unfold mpr
  rw [ev_add, ev_add, ev_add, ev_add, ev_bk1 hj hi, ev_bk1 hj hj, ev_bor hj, ev_bk1 hi hi, ev_bor hi, upz, dgz,
    show 192 * i + 3 * i = 195 * i by ring, show 192 * i + 63 = (63 - 3 * i) + 195 * i by omega, pB_add (63 - 3 * i), pB_add, pB_add, pB_add]
  push_cast
  ring

/-- **The assembly.** -/
theorem asm_sound {m : ℕ} {F : ℕ → ℕ → ℕ → ℕ → Bool} (h : asm m C F = true) : ∃ cu ce tp tn, F cu ce tp tn = true ∧ (∀ i < 21, nodeOk C i) ∧
    (∀ i < 21, ∀ j < i, tst C i j) ∧ cu = ∑ i ∈ range 21, ∑ j ∈ range i, uu C i j ∧
    ce = ∑ i ∈ range 21, ∑ j ∈ range i, uu C i j * ((pt C i).e + (pt C j).e) ∧ (tp : ℤ) - tn = ev (mct C m) := by
  unfold asm at h
  simp only [frcN_eq, nm] at h
  have a := pts_sound C 21 _ h
  have a2 := a.2
  have o := out_sound C (m := m) (F := F) 21 0 0 0 0 le_rfl
  rw [show 21 - 1 = 20 from rfl] at o
  obtain ⟨cu, ce, tp, tn, h1, h2, h3, h4, h5⟩ := o a2
  refine ⟨cu, ce, tp, tn, h1, a.1, h2, by simpa using h3, by simpa using h4, ?_⟩
  rw [ev_mct]
  simpa using h5
end

end T21.Ref.Cell
