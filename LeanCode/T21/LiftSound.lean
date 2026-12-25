import T21.LiftK
import T21.LiftForm
import T21.RefCertP2

/-! Meaning of the kernel checks of the lift certificate: the two definite matrices, the coupling, the traces. -/

namespace T21.Ref.Lift
open Finset CAP CAP.PSD T21.Ref.Cert

/-! ### Small lemmas -/

theorem allN_sound {f : ℕ → Bool} {n : ℕ} (h : allN f n = true) {k : ℕ} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : (f n && allN f n) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with c | c
    · exact ih h.2 c
    · rw [c]; exact h.1

theorem frcI_eq {α : Type} (v : ℤ) (F : ℤ → α) : frcI v F = F v := by
  cases v with
  | ofNat n => exact frcN_eq n fun m => F (Int.ofNat m)
  | negSucc n => exact frcN_eq n fun m => F (Int.negSucc m)

theorem le_sound {a b : ℤ} (h : le a b = true) : a ≤ b := of_decide_eq_true h
theorem nea_sound {z b : ℤ} (h : nea z b = true) : |z| ≤ b := by
  unfold nea at h
  rw [Bool.and_eq_true] at h
  exact abs_le.mpr ⟨le_sound h.1, le_sound h.2⟩
theorem nea_real {z b : ℤ} (h : nea z b = true) : |(z : ℝ)| ≤ b := by
  rw [← Int.cast_abs]; exact_mod_cast nea_sound h

theorem nbeq {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem isub (a b : ℤ) : Int.sub a b = a - b := rfl
theorem ineg (a : ℤ) : Int.neg a = -a := rfl
theorem amul (a b : ℤ) : intAr.mul a b = a * b := rfl
theorem aadd (a b : ℤ) : intAr.add a b = a + b := rfl
theorem asub (a b : ℤ) : intAr.sub a b = a - b := rfl
theorem comp0 (x : V3 ℤ) : comp x 0 = x.x := rfl
theorem comp1 (x : V3 ℤ) : comp x 1 = x.y := rfl
theorem comp2 (x : V3 ℤ) : comp x 2 = x.z := rfl

/-! ### The definite matrices -/

theorem psd_sg {P : Params} {rows cols : ℕ} (h : check P rows cols = true) {n : ℕ} (hn : P.n = n) (F : Fin n → ℝ) :
    0 ≤ ∑ s : Fin n, ∑ t : Fin n, F s * Cert.sg (fun s t => (dataEntry P rows s t : ℝ)) s t * F t := by
  subst hn
  refine le_trans (quad_nonneg _ (check_sound P rows cols h) F) (le_of_eq (sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_))
  congr 2
  rw [Matrix.map_apply, CAP.PSD.gram, Cert.sg]
  simp only [Fin.ext_iff, Fin.lt_def]
  split_ifs with h1 h2
  · push_cast; rfl
  · rfl
  · rfl

theorem sg_symm (E : ℕ → ℕ → ℝ) (s t : ℕ) : Cert.sg E s t = Cert.sg E t s := by
  unfold Cert.sg
  rcases lt_trichotomy s t with c | c | c
  · rw [if_neg c.ne, if_pos c, if_neg c.ne', if_neg c.not_gt]
  · rw [c]
  · rw [if_neg c.ne', if_neg c.not_gt, if_neg c.ne, if_pos c]

theorem cutP_eq (P : Params) (rows a b k : ℕ) : cutP P rows a b k = cutG P rows a b k := rfl

theorem ent_eq {P : Params} {rows cols : ℕ} (h : check P rows cols = true) {s t : ℕ} (hst : s ≤ t) (ht : t < P.n) :
    ent P rows s t = dataEntry P rows s t := by
  unfold ent
  rw [cutP_eq, dec_cut h (by norm_num) hst (by simpa using ht), Nat.add_zero]

theorem sgE_eq {P : Params} {rows cols : ℕ} (h : check P rows cols = true) {s t : ℕ} (hs : s < P.n) (ht : t < P.n) :
    (sgE P rows s t : ℝ) = Cert.sg (fun s t => (dataEntry P rows s t : ℝ)) s t := by
  unfold sgE Cert.sg
  rcases lt_trichotomy s t with c | c | c
  · rw [if_neg c.ne, if_pos c, nbeq c.ne, show Nat.blt s t = true from Nat.blt_eq.mpr c]
    exact congrArg _ (ent_eq h c.le ht)
  · subst c
    rw [if_pos rfl, Nat.beq_refl]
    change ((2 * ent P rows s s : ℤ) : ℝ) = _
    rw [ent_eq h le_rfl hs]; push_cast; rfl
  · rw [if_neg c.ne', if_neg c.not_gt, nbeq c.ne', show Nat.blt s t = false from by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact c.not_gt]
    exact congrArg _ (ent_eq h c.le hs)

/-- The index of a coordinate of a point. -/
def ix (r : Fin 21 × Fin 3) : ℕ := 3 * (r.1 : ℕ) + (r.2 : ℕ)
theorem ix_lt (r : Fin 21 × Fin 3) : ix r < 63 := by
  have := r.1.isLt; have := r.2.isLt; unfold ix; omega

theorem sum_ix (f : ℕ → ℝ) : ∑ s : Fin 63, f s = ∑ r : Fin 21 × Fin 3, f (ix r) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 21 × Fin 3 ≃ Fin 63) fun s : Fin 63 => f s]
  exact sum_congr rfl fun r _ => congrArg f (by change (r.2 : ℕ) + 3 * (r.1 : ℕ) = _; rw [ix, add_comm])

/-- The matrix of the first half: the inverse. -/
noncomputable def invN (L : Lft) (r c : Fin 21 × Fin 3) : ℝ := Cert.sg (fun s t => (dataEntry L.P L.rows s t : ℝ)) (ix r) (ix c)
/-- The quadratic form of the second half. -/
noncomputable def formK (L : Lft) (d : Fin 21 × Fin 3 → ℝ) : ℝ :=
  ∑ r, ∑ c, d r * Cert.sg (fun s t => (dataEntry L.P L.rows s t : ℝ)) (63 + ix r) (63 + ix c) * d c

variable {D : Dat} {L : Lft}

theorem invN_symm (r c : Fin 21 × Fin 3) : invN L r c = invN L c r := sg_symm _ _ _

theorem formK_smul (c : ℝ) (d : Fin 21 × Fin 3 → ℝ) : formK L (fun r => c * d r) = c ^ 2 * formK L d := by
  unfold formK
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem coup_entry {cols : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (hc : allN (coupOk L) 63 = true) (r c : Fin 21 × Fin 3) :
    (dataEntry L.P L.rows (ix r) (63 + ix c) : ℝ) = if r = c then -2 ^ 35 else 0 := by
  have a := allN_sound hc (ix_lt r)
  unfold coupOk at a
  rw [frcN_eq] at a
  have a := nea_sound (allN_sound a (ix_lt c))
  have hr := ix_lt r
  have hc := ix_lt c
  rw [cutP_eq, dec_cut h hc (by omega) (by rw [hn]; omega)] at a
  have a := abs_nonpos_iff.mp a
  have e : dl (ix c) (ix r) = if r = c then 1 else 0 := by
    unfold dl
    split_ifs with q
    · rw [q, Nat.beq_refl]; rfl
    · rw [nbeq]; rfl
      intro w
      apply q
      unfold ix at w
      have := r.2.isLt; have := c.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [iadd, imul, e, pw_cast, add_eq_zero_iff_eq_neg] at a
  rw [a]
  split_ifs <;> push_cast <;> ring

/-- The coupled inequality of the first matrix. -/
theorem inv_form {cols : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (hc : allN (coupOk L) 63 = true) (a d : Fin 21 × Fin 3 → ℝ) :
    2 * 2 ^ 35 * ∑ r, a r * d r ≤ ∑ r, ∑ c, a r * invN L r c * a c + formK L d := by
  set E := fun s t => (dataEntry L.P L.rows s t : ℝ) with hE
  let e : Fin 21 × Fin 3 ≃ Fin 63 := finProdFinEquiv
  have ei : ∀ r, ((e r : Fin 63) : ℕ) = ix r := fun r => by change (r.2 : ℕ) + 3 * (r.1 : ℕ) = _; rw [ix, add_comm]
  have q := psd_sg h (n := 63 + 63) (hn.trans rfl) (Fin.append (fun s => a (e.symm s)) fun s => d (e.symm s))
  rw [← hE] at q
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, sum_add_distrib] at q
  have s : ∀ f : Fin 63 → Fin 63 → ℝ, ∑ s, ∑ t, f s t = ∑ r, ∑ c, f (e r) (e c) := fun f => by
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun r _ => (Equiv.sum_comp e _).symm
  simp only [s, Equiv.symm_apply_apply, ei] at q
  have x1 : ∀ r c, Cert.sg E (ix r) (63 + ix c) = if r = c then -2 ^ 35 else 0 := fun r c => by
    have := ix_lt r
    rw [Cert.sg, if_neg (by omega), if_pos (by omega)]
    exact coup_entry hn h hc r c
  have x2 : ∀ r c, Cert.sg E (63 + ix r) (ix c) = if c = r then -2 ^ 35 else 0 := fun r c => by rw [sg_symm, x1]
  simp only [x1, x2, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, if_true] at q
  have f1 : ∑ r, a r * -2 ^ 35 * d r = -(2 ^ 35 * ∑ r, a r * d r) := by
    rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun r _ => by ring
  have f2 : ∑ r, d r * -2 ^ 35 * a r = -(2 ^ 35 * ∑ r, a r * d r) := by
    rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun r _ => by ring
  rw [f1, f2] at q
  unfold formK invN
  linarith

theorem formK_nonneg {cols : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (hc : allN (coupOk L) 63 = true) (d : Fin 21 × Fin 3 → ℝ) :
    0 ≤ formK L d := by
  have := inv_form hn h hc (fun _ => 0) d
  simpa using this

end T21.Ref.Lift
