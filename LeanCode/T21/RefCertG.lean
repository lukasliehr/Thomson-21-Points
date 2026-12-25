import T21.RefCertS
import T21.RefDuel
import CAP.PSD.Sound
import CAP.PSD.GramSound

/-! The global matrix of the comparison: a positive definite matrix of order 189 in blocks of order 9. -/

namespace T21.Ref.Cert
open Finset CAP CAP.PSD

/-- `k` slots of a row of a packed triangle. -/
def cutG (P : Params) (rows a b k : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight rows (Nat.mul P.w (Nat.add (Nat.sub (Nat.mul a P.n) (Nat.div (Nat.mul a (Nat.sub a 1)) 2)) (Nat.sub b a))))
    (CAP.mask (Nat.mul P.w k))

theorem triOff_eq (n : ℕ) : ∀ a, a ≤ n → triOff n a = a * n - a * (a - 1) / 2 := by
  have key : ∀ a, a ≤ n → triOff n a + a * (a - 1) / 2 = a * n := by
    intro a
    induction a with
    | zero => intro _; simp [triOff]
    | succ k ih =>
      intro hk
      have := ih (by omega)
      rw [triOff, sum_range_succ, ← triOff]
      have e : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
        rw [Nat.add_sub_cancel]
        rcases k with _ | k
        · rfl
        · rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 by ring, Nat.add_mul_div_right _ _ two_pos]
      rw [e, add_mul, one_mul]
      omega
  intro a ha
  have := key a ha
  omega

theorem dec_cut {P : Params} {rows cols : ℕ} (h : check P rows cols = true) {a b k t : ℕ} (ht : t < k) (hab : a ≤ b) (hb : b + t < P.n) :
    dec P.w P.a (cutG P rows a b k) t = dataEntry P rows a (b + t) := by
  obtain ⟨hpar, hrows⟩ := rowOk_of_check P rows cols h
  have ha : a < P.n := by omega
  have bd := (data_bounds P (ok_of_paramsOk P hpar) rows cols ha (hrows a ha)).1 (b + t - a) (by omega)
  have e : CAP.slot P.w (cutG P rows a b k) t = triEnt P.w P.n rows a (b + t - a) := by
    change CAP.slot P.w ((rows >>> (P.w * ((a * P.n - a * (a - 1) / 2) + (b - a)))) &&& CAP.mask (P.w * k)) t = CAP.slot P.w rows (triOff P.n a + (b + t - a))
    rw [CAP.mask_eq, Nat.and_two_pow_sub_one_eq_mod, CAP.slot_mod _ _ _ _ ht, Nat.shiftRight_eq_div_pow, CAP.slot_div, triOff_eq P.n a ha.le]
    congr 1
    omega
  change ((CAP.slot P.w (cutG P rows a b k) t &&& CAP.mask P.a : ℕ) : ℤ) - ((2 ^ (P.a - 1) : ℕ) : ℤ) = _
  rw [e, CAP.mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bd, dataEntry]
  push_cast
  rfl

/-- The entry of the symmetric matrix. -/
def sg (E : ℕ → ℕ → ℝ) (s t : ℕ) : ℝ := if s = t then 2 * E s s else if s < t then E s t else E t s

theorem tri_expand (E : ℕ → ℕ → ℝ) (i : ℕ) (f : ℕ → ℝ) :
    ∑ a : Fin 9, ∑ b : Fin 9, f (a : ℕ) * sg E ((a : ℕ) + 9 * i) ((b : ℕ) + 9 * i) * f (b : ℕ) =
      2 * ∑ a ∈ range 9, ∑ b ∈ range (9 - a), f a * E (a + 9 * i) (a + b + 9 * i) * f (a + b) := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → ℝ, ∀ a b, E (a + 9 * i) (b + 9 * i) = G a b := ⟨_, fun _ _ => rfl⟩
  have e : ∀ a b : ℕ, sg E (a + 9 * i) (b + 9 * i) = sg G a b := by
    intro a b
    simp only [sg, Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right, hG]
  simp_rw [e, hG]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin 9, f a * sg G a b * f b) 9]
  have c : ∀ a : ℕ, ∑ b : Fin 9, f a * sg G a b * f b = ∑ b ∈ range 9, f a * sg G a b * f b :=
    fun a => Fin.sum_univ_eq_sum_range (fun b => f a * sg G a b * f b) 9
  simp_rw [c]
  simp [sum_range_succ, sg]
  ring

theorem psd_sum {P : Params} {rows cols : ℕ} (h : check P rows cols = true) (hn : P.n = 189) (F : Fin 21 → ℕ → ℝ) :
    0 ≤ pairSum (fun i j => ∑ a ∈ range 9, ∑ b ∈ range 9, F i a * (dataEntry P rows (a + 9 * i) (b + 9 * j) : ℝ) * F j b)
      + ∑ i, ∑ a ∈ range 9, ∑ b ∈ range (9 - a), F i a * (dataEntry P rows (a + 9 * i) (a + b + 9 * i) : ℝ) * F i (a + b) := by
  have q := quad_nonneg _ (check_sound P rows cols h)
  generalize hE : (fun s t => (dataEntry P rows s t : ℝ)) = E
  have hE : ∀ s t, (dataEntry P rows s t : ℝ) = E s t := fun s t => by rw [← hE]
  have g : ∀ s t : Fin P.n, ((CAP.PSD.gram P rows).map (Int.cast : ℤ → ℝ)) s t = sg E s t := by
    intro s t
    rw [Matrix.map_apply, CAP.PSD.gram, sg]
    simp only [← hE, Fin.ext_iff, Fin.lt_def]
    split_ifs with h1 h2
    · push_cast; rfl
    · rfl
    · rfl
  simp only [hE]
  simp only [g] at q
  clear g hE
  generalize hN : P.n = N at q
  rw [hn] at hN
  subst hN
  let e : Fin 21 × Fin 9 ≃ Fin 189 := finProdFinEquiv
  have q := q fun s => F (e.symm s).1 (e.symm s).2
  have r : ∑ s : Fin 189, ∑ t : Fin 189, F (e.symm s).1 (e.symm s).2 * sg E s t * F (e.symm t).1 (e.symm t).2 =
      ∑ i : Fin 21, ∑ j : Fin 21, ∑ a : Fin 9, ∑ b : Fin 9, F i (a : ℕ) * sg E ((a : ℕ) + 9 * (i : ℕ)) ((b : ℕ) + 9 * (j : ℕ)) * F j (b : ℕ) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [eq_comm, sum_comm, eq_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  rw [r] at q
  generalize hB : (fun i j : Fin 21 => ∑ a : Fin 9, ∑ b : Fin 9, F i (a : ℕ) * sg E ((a : ℕ) + 9 * (i : ℕ)) ((b : ℕ) + 9 * (j : ℕ)) * F j (b : ℕ)) = B
  have hB : ∀ i j : Fin 21, ∑ a : Fin 9, ∑ b : Fin 9, F i (a : ℕ) * sg E ((a : ℕ) + 9 * (i : ℕ)) ((b : ℕ) + 9 * (j : ℕ)) * F j (b : ℕ) = B i j :=
    fun i j => by rw [← hB]
  simp_rw [hB] at q
  have sy : ∀ i j, B i j = B j i := by
    intro i j
    rw [← hB, ← hB, sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have : ∀ s t, sg E s t = sg E t s := by
      intro s t
      unfold sg
      rcases lt_trichotomy s t with c | c | c
      · rw [if_neg c.ne, if_pos c, if_neg c.ne', if_neg c.not_gt]
      · rw [c]
      · rw [if_neg c.ne', if_neg c.not_gt, if_neg c.ne, if_pos c]
    rw [this]; ring
  have sp : ∑ i, ∑ j, B i j = 2 * pairSum B + ∑ i, B i i := by
    rw [pairSum_two sy, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => if i ≠ j then B i j else 0) (mem_univ i), if_neg (not_not.mpr rfl), zero_add, add_comm]
    exact congrArg (· + B i i) (sum_congr rfl fun j hj => (if_pos (ne_of_mem_erase hj).symm).symm)
  have dg : ∑ i, B i i = 2 * ∑ i : Fin 21, ∑ a ∈ range 9, ∑ b ∈ range (9 - a), F i a * E (a + 9 * i) (a + b + 9 * i) * F i (a + b) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← hB, tri_expand E i (F i)]
  have of : pairSum B = pairSum fun i j => ∑ a ∈ range 9, ∑ b ∈ range 9, F i a * E (a + 9 * i) (b + 9 * j) * F j b := by
    refine pairSum_congr fun i j hij => ?_
    rw [← hB, Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin 9, F i a * sg E (a + 9 * i) ((b : ℕ) + 9 * j) * F j b) 9]
    refine sum_congr rfl fun a ha => ?_
    rw [Fin.sum_univ_eq_sum_range (fun b => F i a * sg E (a + 9 * i) (b + 9 * j) * F j b) 9]
    refine sum_congr rfl fun b _ => ?_
    have h1 := mem_range.mp ha
    have h2 := Fin.lt_def.mp hij
    rw [sg, if_neg (by omega), if_pos (by omega)]
  rw [sp, dg, of] at q
  linarith

end T21.Ref.Cert
