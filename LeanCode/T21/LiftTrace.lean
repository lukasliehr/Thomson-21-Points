import T21.LiftSound

/-! Meaning of the kernel checks of the matrix of the traces, and the bound of the squares of all features. -/

namespace T21.Ref.Lift
open Finset CAP CAP.PSD T21.Ref.Cert

theorem fi_lt (s : Fin 231) : fi s < 21 := by revert s; decide +kernel
theorem fj_lt (s : Fin 231) : fj s < 21 := by revert s; decide +kernel
/-- The points of a feature. -/
def pi (s : Fin 231) : Fin 21 := ⟨fi s, fi_lt s⟩
def pj (s : Fin 231) : Fin 21 := ⟨fj s, fj_lt s⟩

variable (D : Dat) (L : Lft)

/-- The feature `s`. -/
noncomputable def ft (s : Fin 231) : Ft := ftr D L (fi s) (fj s)
/-- Its coefficients at the points. -/
noncomputable def Xr (s : Fin 231) (p : Fin 21) : ℝ := (if pi s = p then 1 else 0) + (ft D L s).c * (if pj s = p then 1 else 0)
noncomputable def vc (x : V3 ℤ) (e : Fin 3) : ℝ := (comp x e : ℤ)
/-- Its matrix. -/
noncomputable def Ar (s : Fin 231) (e f : Fin 3) : ℝ :=
  ((ft D L s).a : ℝ) * vc (ft D L s).x e * vc (ft D L s).x f - if e = f then ((ft D L s).b : ℝ) * 2 ^ 68 else 0

variable {D L}

theorem ft_i (s : Fin 231) : (ft D L s).i = fi s := by
  unfold ft ftr; cases h : Nat.beq (fi s) (fj s) <;> rfl
theorem ft_j (s : Fin 231) : (ft D L s).j = fj s := by
  unfold ft ftr
  cases h : Nat.beq (fi s) (fj s)
  · rfl
  · exact Nat.eq_of_beq_eq_true h

theorem sum_Xr (s : Fin 231) (g : Fin 21 → ℝ) : ∑ p, Xr D L s p * g p = g (pi s) + (ft D L s).c * g (pj s) := by
  simp only [Xr, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_assoc, sum_ite_eq, mem_univ, if_true, ← mul_sum]

theorem dl_eq (a c : Fin 21) : (if c = a then (1 : ℝ) else 0) = (dl a c : ℤ) := by
  unfold dl
  split_ifs with q
  · rw [q, Nat.beq_refl]; norm_num
  · rw [nbeq fun w => q (Fin.ext w.symm)]; norm_num

theorem nod_eq (s t : Fin 231) : ∑ p, Xr D L s p * Xr D L t p = (nod (ft D L s) (ft D L t) : ℤ) := by
  rw [sum_Xr]
  unfold nod
  rw [ft_i, ft_j, ft_i, ft_j]
  change _ = ((Int.add (Int.add (dl (pi s) (pi t)) (Int.mul (ft D L t).c (dl (pi s) (pj t))))
    (Int.add (Int.mul (ft D L s).c (dl (pj s) (pi t))) (Int.mul (Int.mul (ft D L s).c (ft D L t).c) (dl (pj s) (pj t)))) : ℤ) : ℝ)
  simp only [iadd, imul, Xr, dl_eq]
  push_cast
  ring

/-- The inverse, seen by two features. -/
noncomputable def nR (L : Lft) (f g : Ft) (e c : Fin 3) : ℝ := (nnE L f g e c : ℤ)

theorem nR_eq {cols : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (s t : Fin 231) (e c : Fin 3) :
    ∑ p, ∑ q, Xr D L s p * Xr D L t q * invN L (p, e) (q, c) = nR L (ft D L s) (ft D L t) e c := by
  have a : ∀ p, ∑ q, Xr D L s p * Xr D L t q * invN L (p, e) (q, c) = Xr D L s p * (invN L (p, e) (pi t, c) + (ft D L t).c * invN L (p, e) (pj t, c)) := by
    intro p
    rw [← sum_Xr t fun q => invN L (p, e) (q, c), mul_sum]
    exact sum_congr rfl fun q _ => by ring
  rw [sum_congr rfl fun p _ => a p, sum_Xr, nR]
  have b : ∀ p q : Fin 21, invN L (p, e) (q, c) = (sgE L.P L.rows (Nat.add (Nat.mul 3 p) e) (Nat.add (Nat.mul 3 q) c) : ℤ) := fun p q => by
    have u := ix_lt (p, e)
    have v := ix_lt (q, c)
    exact (sgE_eq h (by rw [hn]; exact u.trans (by norm_num)) (by rw [hn]; exact v.trans (by norm_num))).symm
  rw [b, b, b, b]
  simp only [nnE, iadd, imul, ft_i, ft_j, pi, pj]
  push_cast
  ring

theorem nine_eq (n : ℕ → ℕ → ℤ) (F : (ℕ → ℕ → ℤ) → Bool) : ∃ m : ℕ → ℕ → ℤ, nine n F = F m ∧ ∀ a < 3, ∀ c < 3, m a c = n a c := by
  refine ⟨fun p q => comp (nine.comp3 ⟨n 0 0, n 0 1, n 0 2⟩ ⟨n 1 0, n 1 1, n 1 2⟩ ⟨n 2 0, n 2 1, n 2 2⟩ p) q, by simp only [nine, frcI_eq], ?_⟩
  intro a ha c hc
  interval_cases a <;> interval_cases c <;> rfl

/-- The trace of two features is the entry of the kernel. -/
theorem tr_eq {cols : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (s t : Fin 231) {m : ℕ → ℕ → ℤ}
    (hm : ∀ a < 3, ∀ c < 3, m a c = nnE L (ft D L s) (ft D L t) a c) :
    tr (prodF (Xr D L) (Ar D L)) (invN L) s t = (nod (ft D L s) (ft D L t) : ℤ) * (trE (ft D L s) (ft D L t) m : ℤ) := by
  rw [tr_prod, nod_eq]
  refine congrArg _ ?_
  simp only [nR_eq hn h, nR, Ar, vc, Fin.sum_univ_three]
  have e : ∀ a c : Fin 3, (nnE L (ft D L s) (ft D L t) a c : ℝ) = (m a c : ℝ) := fun a c => by rw [hm a a.isLt c c.isLt]
  simp only [e]
  simp only [trE, bl, dot3, iadd, isub, imul, amul, aadd, pw_cast, show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl,
    show ((2 : Fin 3) : ℕ) = 2 from rfl, comp0, comp1, comp2]
  generalize ft D L s = f
  generalize ft D L t = g
  obtain ⟨-, -, -, ⟨x, y, z⟩, a, b⟩ := f
  obtain ⟨-, -, -, ⟨x', y', z'⟩, a', b'⟩ := g
  simp only [show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide, show (1 : Fin 3) = 0 ↔ False by decide,
    show (1 : Fin 3) = 2 ↔ False by decide, show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide, if_true, if_false]
  push_cast
  ring

theorem tr_symm {S I : Type*} [Fintype I] (Φ : S → I → I → ℝ) {N : I → I → ℝ} (hN : ∀ r c, N r c = N c r) (s t : S) : tr Φ N s t = tr Φ N t s := by
  unfold tr
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by rw [hN c' c]; ring

theorem ftK_eq (f : Ft) (F : Ft → Bool) : ftK f F = F f := by simp only [ftK, frcI_eq, frcN_eq]

/-- An entry of the matrix of the traces. -/
theorem row_entry {cols cols' : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (hm : L.Q.n = 231) (h' : check L.Q L.gows cols' = true)
    {s t : Fin 231} (hst : s ≤ t) (hr : rowOk D L s = true) :
    |(if s = t then 2 ^ 179 * (L.ga : ℝ) else 0) - 2 ^ 178 * Cert.sg (fun s t => (dataEntry L.Q L.gows s t : ℝ)) s t -
      tr (prodF (Xr D L) (Ar D L)) (invN L) s t| ≤ 2 ^ 179 := by
  have hst := Fin.le_def.mp hst
  have ht := t.isLt
  unfold rowOk at hr
  rw [ftK_eq, frcN_eq] at hr
  have a := allN_sound hr (k := (t : ℕ) - s) (by change _ < 231 - (s : ℕ); omega)
  rw [ftK_eq, cutP_eq, dec_cut h' (by change _ < 231 - (s : ℕ); omega) le_rfl (by rw [hm]; omega),
    show Nat.add (s : ℕ) ((t : ℕ) - s) = t by change (s : ℕ) + _ = _; omega, show (s : ℕ) + ((t : ℕ) - s) = t by omega] at a
  change trOk L (ft D L s) (ft D L t) _ _ = true at a
  unfold trOk at a
  rw [frcI_eq, frcI_eq] at a
  set z := dataEntry L.Q L.gows s t with hz
  have y : ((cond (Nat.beq ((t : ℕ) - s) 0) (Int.mul (pw 179) (Int.sub (Int.ofNat L.ga) z)) (Int.neg (Int.mul (pw 178) z)) : ℤ) : ℝ) =
      (if s = t then 2 ^ 179 * (L.ga : ℝ) else 0) - 2 ^ 178 * Cert.sg (fun s t => (dataEntry L.Q L.gows s t : ℝ)) s t := by
    by_cases q : s = t
    · subst q
      rw [Nat.sub_self, if_pos rfl, Cert.sg, if_pos rfl, ← hz]
      change ((pw 179 * ((L.ga : ℤ) - z) : ℤ) : ℝ) = _
      rw [pw_cast]; push_cast; ring
    · have q' : (s : ℕ) ≠ t := fun w => q (Fin.ext w)
      rw [nbeq (by omega), if_neg q, Cert.sg, if_neg q', if_pos (by omega), ← hz]
      change ((-(pw 178 * z) : ℤ) : ℝ) = _
      rw [pw_cast]; push_cast; ring
  rw [← y]
  generalize (cond (Nat.beq ((t : ℕ) - s) 0) (Int.mul (pw 179) (Int.sub (Int.ofNat L.ga) z)) (Int.neg (Int.mul (pw 178) z)) : ℤ) = Y at a ⊢
  have p : ((pw 179 : ℤ) : ℝ) = 2 ^ 179 := by rw [pw_cast]; norm_num
  cases c : nea (nod (ft D L s) (ft D L t)) 0
  · rw [c] at a
    obtain ⟨m, e, hm⟩ := nine_eq (nnE L (ft D L s) (ft D L t)) fun n => nea (Int.sub Y (Int.mul (nod (ft D L s) (ft D L t)) (trE (ft D L s) (ft D L t) n))) (pw 179)
    have a : nine (nnE L (ft D L s) (ft D L t)) (fun n => nea (Int.sub Y (Int.mul (nod (ft D L s) (ft D L t)) (trE (ft D L s) (ft D L t) n))) (pw 179)) = true := a
    rw [e] at a
    have a := nea_real a
    rw [p, isub, imul] at a
    rw [tr_eq hn h s t hm]
    push_cast at a
    exact a
  · rw [c] at a
    have a : nea Y (pw 179) = true := a
    have a := nea_real a
    rw [p] at a
    obtain ⟨m, -, hm⟩ := nine_eq (nnE L (ft D L s) (ft D L t)) fun _ => true
    rw [tr_eq hn h s t hm, abs_nonpos_iff.mp (nea_sound c)]
    simpa using a

/-- **The bound of the traces.** -/
theorem trace_le {cols cols' : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (hm : L.Q.n = 231) (h' : check L.Q L.gows cols' = true)
    (hr : ∀ s : Fin 231, rowOk D L s = true) (v : Fin 231 → ℝ) :
    ∑ s, ∑ t, v s * v t * tr (prodF (Xr D L) (Ar D L)) (invN L) s t ≤ 2 ^ 179 * (L.ga + 231) * ∑ s, v s ^ 2 := by
  have all : ∀ s t : Fin 231, |(if s = t then 2 ^ 179 * (L.ga : ℝ) else 0) - 2 ^ 178 * Cert.sg (fun s t => (dataEntry L.Q L.gows s t : ℝ)) s t -
      tr (prodF (Xr D L) (Ar D L)) (invN L) s t| ≤ 2 ^ 179 := by
    intro s t
    rcases le_total s t with c | c
    · exact row_entry hn h hm h' c (hr s)
    · have := row_entry hn h hm h' c (hr t)
      rw [sg_symm, tr_symm _ (fun r c => invN_symm r c)] at this
      simpa only [@eq_comm _ t s] using this
  have q := psd_sg h' hm v
  generalize (fun s t => (dataEntry L.Q L.gows s t : ℝ)) = E at all q
  generalize tr (prodF (Xr D L) (Ar D L)) (invN L) = G at all
  have one : ∀ s t, v s * v t * G s t ≤ (if s = t then 2 ^ 179 * (L.ga : ℝ) * v s ^ 2 else 0) - 2 ^ 178 * (v s * Cert.sg E s t * v t) + 2 ^ 178 * (v s ^ 2 + v t ^ 2) := by
    intro s t
    have a := abs_le.mp (all s t)
    have b : |v s * v t * ((if s = t then 2 ^ 179 * (L.ga : ℝ) else 0) - 2 ^ 178 * Cert.sg E s t - G s t)| ≤ (v s ^ 2 + v t ^ 2) / 2 * 2 ^ 179 := by
      rw [abs_mul]
      refine mul_le_mul ?_ (all s t) (abs_nonneg _) (by positivity)
      rw [abs_mul, ← sq_abs (v s), ← sq_abs (v t)]
      nlinarith [sq_nonneg (|v s| - |v t|)]
    have b := (abs_le.mp b).1
    split_ifs at b ⊢ with c
    · subst c; nlinarith
    · nlinarith
  refine (sum_le_sum fun s _ => sum_le_sum fun t _ => one s t).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith

/-- **The squares of all features.** -/
theorem squares_le {cols cols' : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (hc : allN (coupOk L) 63 = true) (hm : L.Q.n = 231)
    (h' : check L.Q L.gows cols' = true) (hr : ∀ s : Fin 231, rowOk D L s = true) (d : Fin 21 × Fin 3 → ℝ) :
    ∑ s, zf (prodF (Xr D L) (Ar D L)) d s ^ 2 ≤ 2 ^ 109 * (L.ga + 231) * (∑ r, d r ^ 2) * formK L d := by
  have := lift (prodF (Xr D L) (Ar D L)) (invN L) (formK L) (fun c d => formK_smul c d) (C := 2 ^ 35) (Γ := 2 ^ 179 * (L.ga + 231)) (by positivity)
    (by positivity) (inv_form hn h hc) (trace_le hn h hm h' hr) d
  nlinarith

end T21.Ref.Lift
