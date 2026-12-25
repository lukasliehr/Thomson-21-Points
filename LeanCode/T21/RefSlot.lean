import T21.RefSlotS

/-! From the kernel checks of the boxes to the scalar inequalities. -/

namespace T21.Ref.Cert
open MvPolynomial Finset Kro

/-- The coefficients of a class. -/
noncomputable def wt (b : ℕ) (k : ℕ) : ℝ := (dec 44 44 b k : ℝ) / 2 ^ 34

theorem mob {p q r : ℝ} (h1 : p ≤ r) (h2 : r < q) : ∃ x : ℝ, 0 ≤ x ∧ p + q * x = r * (1 + x) := by
  have a : 0 < q - r := by linarith
  refine ⟨(r - p) / (q - r), div_nonneg (by linarith) a.le, ?_⟩
  field_simp
  ring

/-- The quantities of a box at a point. -/
theorem boxB_eq {V S w0 w1 : ℕ} {P0 P1 : ℤ} {x y v s u w t : ℝ} (hs : (S : ℝ) + (S + 2) * v = 2 ^ 20 * s * (1 + v))
    (hu : (P0 : ℝ) + P1 * x = 2 ^ 20 * u * (1 + x)) (hw : (w0 : ℝ) + w1 * y = w * (1 + y))
    (ht : w * (V - (2 ^ 20 * u) ^ 2) = 64 * (2 ^ 40 * t)) (k : Bx ℝ → ℝ → ℝ) (D X H : ℝ) (hD : D = 2 ^ 20 * (1 + v)) (hX : X = 1 + x)
    (hH : H = 2 ^ 41 * ((1 + v) * ((1 + x) ^ 2 * (64 * (1 + y))))) :
    boxB (ringAr ℝ) V S w0 w1 P0 P1 x y v k =
      k ⟨s * D, (s + u) * D * X, D, X, H, (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) * H, (u ^ 2 + t) * H⟩ (2 * ((V / 2 ^ 40 - (u ^ 2 + t)) / 2) * H) := by
  subst hD hX hH
  refine congrArg₂ k ?_ ?_
  · rw [Bx.mk.injEq]
    simp only [num, ringAr, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_add, hs, hu, hw]
    have ht' : w * (V * ((1 + x) * (1 + x)) - 2 ^ 20 * u * (1 + x) * (2 ^ 20 * u * (1 + x))) = 64 * (2 ^ 40 * t) * (1 + x) ^ 2 := by
      rw [← ht]; ring
    have e : w * (1 + y) * (V * ((1 + x) * (1 + x)) - 2 ^ 20 * u * (1 + x) * (2 ^ 20 * u * (1 + x))) = 64 * (2 ^ 40 * t) * (1 + x) ^ 2 * (1 + y) := by
      rw [← ht']; ring
    rw [e]
    refine ⟨by ring, by ring, by ring, ?_, by ring, by ring, by ring⟩
    push_cast
  · simp only [num, ringAr, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_add, hs, hu, hw]
    have e : w * (1 + y) * (V * ((1 + x) * (1 + x)) - 2 ^ 20 * u * (1 + x) * (2 ^ 20 * u * (1 + x))) = 64 * (2 ^ 40 * t) * (1 + x) ^ 2 * (1 + y) := by
      linear_combination (1 + x) ^ 2 * (1 + y) * ht
    rw [e]
    ring

theorem fv : ((0 : Fin 11) : ℕ) = 0 ∧ ((1 : Fin 11) : ℕ) = 1 ∧ ((2 : Fin 11) : ℕ) = 2 ∧ ((3 : Fin 11) : ℕ) = 3 ∧ ((4 : Fin 11) : ℕ) = 4 ∧
    ((5 : Fin 11) : ℕ) = 5 ∧ ((6 : Fin 11) : ℕ) = 6 ∧ ((7 : Fin 11) : ℕ) = 7 ∧ ((8 : Fin 11) : ℕ) = 8 ∧ ((9 : Fin 11) : ℕ) = 9 ∧
    ((10 : Fin 11) : ℕ) = 10 := by decide

theorem dif0_eq (g b : ℕ) {s r D X H p q : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    dif0 (ringAr ℝ) g b ⟨s * D, r * D * X, D, X, H, p * H, q * H⟩ =
      1600 * 2 ^ 34 * H ^ 4 * (r ^ 3 * s ^ 3 * D ^ 6 * X ^ 3) *
        (truth (g / 100) s r p q 0 - pol (fun k => wt b k) p q 0) := by
  simp only [dif0, num, ringAr, truth, pol, wt, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_ofNat, Int.cast_add, Int.cast_mul, fv]
  generalize (dec 44 44 b 0 : ℝ) = b0
  generalize (dec 44 44 b 1 : ℝ) = b1
  generalize (dec 44 44 b 2 : ℝ) = b2
  generalize (dec 44 44 b 3 : ℝ) = b3
  generalize (dec 44 44 b 4 : ℝ) = b4
  generalize (dec 44 44 b 5 : ℝ) = b5
  generalize (dec 44 44 b 6 : ℝ) = b6
  field_simp
  ring

theorem dif1_eq (g b : ℕ) {s r D X H p q : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) (L : ℝ) :
    2 * L * H * dif1 (ringAr ℝ) g b ⟨s * D, r * D * X, D, X, H, p * H, q * H⟩ =
      1600 * 2 ^ 34 * H ^ 4 * (r ^ 3 * s ^ 3 * D ^ 6 * X ^ 3) *
        ((truth (g / 100) s r p q L - pol (fun k => wt b k) p q L) - (truth (g / 100) s r p q 0 - pol (fun k => wt b k) p q 0)) := by
  simp only [dif1, num, ringAr, truth, pol, wt, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_ofNat, Int.cast_add, Int.cast_mul, fv]
  generalize (dec 44 44 b 7 : ℝ) = b7
  generalize (dec 44 44 b 8 : ℝ) = b8
  generalize (dec 44 44 b 9 : ℝ) = b9
  generalize (dec 44 44 b 10 : ℝ) = b10
  field_simp
  ring

/-- The inequality at one point, for the two ends of the range of `L`. -/
def Pt (V g b : ℕ) (s u t : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → L ≤ (V / 2 ^ 40 - (u ^ 2 + t)) / 2 →
    pol (fun k => wt b k) (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) (u ^ 2 + t) L ≤
      truth (g / 100) s (s + u) (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) (u ^ 2 + t) L

theorem affine_end {γ s r p q L M : ℝ} {b : Fin 11 → ℝ} (h0 : 0 ≤ truth γ s r p q 0 - pol b p q 0)
    (h1 : 0 ≤ truth γ s r p q M - pol b p q M) (hL : 0 ≤ L) (hM : L ≤ M) : pol b p q L ≤ truth γ s r p q L := by
  rcases hL.eq_or_lt with rfl | hL
  · linarith
  have hM' : 0 < M := hL.trans_le hM
  have e : truth γ s r p q L - pol b p q L = (1 - L / M) * (truth γ s r p q 0 - pol b p q 0) + L / M * (truth γ s r p q M - pol b p q M) := by
    unfold truth pol
    field_simp
    ring
  have a : 0 ≤ L / M := by positivity
  have c : L / M ≤ 1 := (div_le_one hM').mpr hM
  have := add_nonneg (mul_nonneg (sub_nonneg.mpr c) h0) (mul_nonneg a h1)
  linarith

/-- The kernel test of a leaf. -/
def leafB (wd V g b S w0 w1 : ℕ) (P0 P1 : ℤ) : Prop :=
  nonneg wd 660 (box0 intAr V g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) = true ∧
  nonneg wd 660 (box1 intAr V g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) = true

theorem eval_box {S : Type} [CommRing S] (f : MvPolynomial (Fin 3) ℤ →+* S) (V g b N w0 w1 : ℕ) (P0 P1 : ℤ) :
    f (box0 (ringAr _) V g b N w0 w1 P0 P1 (X 0) (X 1) (X 2)) = box0 (ringAr S) V g b N w0 w1 P0 P1 (f (X 0)) (f (X 1)) (f (X 2)) ∧
    f (box1 (ringAr _) V g b N w0 w1 P0 P1 (X 0) (X 1) (X 2)) = box1 (ringAr S) V g b N w0 w1 P0 P1 (f (X 0)) (f (X 1)) (f (X 2)) :=
  ⟨map_box0 f .., map_box1 f ..⟩

theorem leaf {V g b S w0 w1 : ℕ} {P0 P1 : ℤ} (hg : g ≤ 100) (z : Sz V S w0 w1 P0 P1) (h : leafB 417 V g b S w0 w1 P0 P1)
    {s u w t : ℝ} (hs0 : 0 < s) (hr0 : 0 < s + u) (hs1 : (S : ℝ) ≤ 2 ^ 20 * s) (hs2 : 2 ^ 20 * s < S + 2)
    (hu1 : (P0 : ℝ) ≤ 2 ^ 20 * u) (hu2 : 2 ^ 20 * u < P1) (hw1 : (w0 : ℝ) ≤ w) (hw2 : w < w1)
    (ht : w * (V - (2 ^ 20 * u) ^ 2) = 64 * (2 ^ 40 * t)) : Pt V g b s u t := by
  obtain ⟨v, hv, ev⟩ := mob hs1 hs2
  obtain ⟨x, hx, ex⟩ := mob hu1 hu2
  obtain ⟨y, hy, ey⟩ := mob hw1 hw2
  have pt : ∀ i, 0 ≤ (![x, y, v] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> assumption
  have pe : (pw 417 : ℤ) = eval (fun i => (2 : ℤ) ^ (417 * gs i)) (X 0 : MvPolynomial (Fin 3) ℤ) ∧
      pw (Nat.mul 417 12) = eval (fun i => (2 : ℤ) ^ (417 * gs i)) (X 1 : MvPolynomial (Fin 3) ℤ) ∧
      pw (Nat.mul 417 60) = eval (fun i => (2 : ℤ) ^ (417 * gs i)) (X 2 : MvPolynomial (Fin 3) ℤ) := by
    simp only [eval_X]
    exact ⟨pw_cast _, pw_cast _, pw_cast _⟩
  unfold leafB at h
  rw [intAr_eq, pe.1, pe.2.1, pe.2.2, ← (eval_box (eval _) V g b S w0 w1 P0 P1).1, ← (eval_box (eval _) V g b S w0 w1 P0 P1).2] at h
  have a0 := nonneg_sound (T.box0 hg z) (by norm_num) h.1 pt
  have a1 := nonneg_sound (T.box1 hg z) (by norm_num) h.2 pt
  rw [show aeval (![x, y, v] : Fin 3 → ℝ) (box0 (ringAr _) V g b S w0 w1 P0 P1 (X 0) (X 1) (X 2)) = _ from
    (eval_box (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom V g b S w0 w1 P0 P1).1] at a0
  rw [show aeval (![x, y, v] : Fin 3 → ℝ) (box1 (ringAr _) V g b S w0 w1 P0 P1 (X 0) (X 1) (X 2)) = _ from
    (eval_box (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom V g b S w0 w1 P0 P1).2] at a1
  have q0 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 0) = x := aeval_X _ _
  have q1 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 1) = y := aeval_X _ _
  have q2 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 2) = v := aeval_X _ _
  rw [q0, q1, q2] at a0 a1
  have d1 : 0 < 1 + v := by linarith
  have d2 : 0 < 1 + x := by linarith
  have d3 : 0 < 1 + y := by linarith
  unfold box0 at a0
  unfold box1 at a1
  rw [boxB_eq ev ex ey ht _ _ _ _ rfl rfl rfl, dif0_eq g b hs0.ne' hr0.ne'] at a0
  rw [boxB_eq ev ex ey ht _ _ _ _ rfl rfl rfl] at a1
  change 0 ≤ dif0 (ringAr ℝ) g b _ + _ * dif1 (ringAr ℝ) g b _ at a1
  rw [dif0_eq g b hs0.ne' hr0.ne', dif1_eq g b hs0.ne' hr0.ne', ← mul_add] at a1
  have a0 := nonneg_of_mul_nonneg_right a0 (by positivity)
  have a1 := nonneg_of_mul_nonneg_right a1 (by positivity)
  intro L hL hM
  exact affine_end a0 (by linarith) hL hM

theorem cover_sound {V g b S : ℕ} (hg : g ≤ 100) (hV : V ≤ 2 ^ 40) (hS : S ≤ 2 ^ 21) {s u w t : ℝ} (hs0 : 0 < s) (hr0 : 0 < s + u)
    (hs1 : (S : ℝ) ≤ 2 ^ 20 * s) (hs2 : 2 ^ 20 * s < S + 2) (ht : w * (V - (2 ^ 20 * u) ^ 2) = 64 * (2 ^ 40 * t)) :
    ∀ (T : Tr) (w0 w1 : ℕ) (P0 P1 : ℤ), cover 417 V g b S T w0 w1 P0 P1 = true → (P0 : ℝ) ≤ 2 ^ 20 * u → 2 ^ 20 * u < P1 →
      (w0 : ℝ) ≤ w → w < w1 → Pt V g b s u t := by
  intro T
  induction T with
  | l =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    change (Nat.ble w1 64 && (decide (Int.natAbs P0 ≤ 1048576) && decide (Int.natAbs P1 ≤ 1048576)) && (Nat.ble w0 64) && _ && _) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨c1, c2, c3⟩, c4⟩, c5⟩, c6⟩ := h
    exact leaf hg ⟨hV, hS, Nat.le_of_ble_eq_true c4, Nat.le_of_ble_eq_true c1, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩ ⟨c5, c6⟩ hs0 hr0 hs1 hs2 hu1 hu2 hw1 hw2 ht
  | r m a b ia ib =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_ge (2 ^ 20 * u) (m : ℝ) with c | c
    · exact ia _ _ _ _ h1 hu1 c hw1 hw2
    · exact ib _ _ _ _ h2 c hu2 hw1 hw2
  | w m a b ia ib =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_ge w (m : ℝ) with c | c
    · exact ia _ _ _ _ h1 hu1 hu2 hw1 c
    · exact ib _ _ _ _ h2 hu1 hu2 c hw2

/-- The scalar inequality of a class. -/
theorem slot_sound {C T V g c lo hi : ℕ} {t : Tr} {l h : ℤ} (H : slotClass C T V g c lo hi t l h = true) (hg : g ≤ 100) (hV : V ≤ 2 ^ 40)
    {R2 : ℝ} (hR : 2 * R2 * 2 ^ 40 < V) (hlo : 0 < lo) {s : ℝ} (hs1 : (CAP.slot 24 C c : ℝ) < 2 ^ 20 * s) (hs2 : 2 ^ 20 * s < CAP.slot 24 C c + 2) :
    SlotOK (g / 100) R2 (fun k => wt (CAP.slot 484 T c) k) s (lo / 10000) (hi / 10000) := by
  unfold slotClass at H
  rw [frcN_eq, frcN_eq] at H
  generalize CAP.slot 484 T c = b at H ⊢
  generalize CAP.slot 24 C c = S at H hs1 hs2
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨S1, S2⟩, rg⟩, cv⟩ := H
  have S1 := Nat.le_of_ble_eq_true S1
  have S2 := Nat.le_of_ble_eq_true S2
  have hs0 : 0 < s := by
    have : (1 : ℝ) ≤ S := by exact_mod_cast S1
    linarith
  intro r q L h1 h2 hq hL hM
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) h1
  have q0 : 0 ≤ q := (sq_nonneg _).trans hq
  have qV : 2 ^ 40 * q < V := by linarith
  have uV : (2 ^ 20 * (r - s)) ^ 2 < V := by nlinarith
  have pos : 0 < V - (2 ^ 20 * (r - s)) ^ 2 := by linarith
  simp only [rangeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at rg
  have r1 : (l : ℝ) ≤ 2 ^ 20 * (r - s) := by
    rcases rg.1 with e | ⟨e1, e2⟩
    · have : 10000 * ((l : ℝ) + S + 2) ≤ lo * 1048576 := by exact_mod_cast e
      have : (lo : ℝ) / 10000 * 1048576 ≤ r * 1048576 := by linarith
      linarith
    · have e1 : (l : ℝ) ≤ 0 := by exact_mod_cast e1
      have e2 : (V : ℝ) ≤ l * l := by exact_mod_cast e2
      nlinarith
  have r2 : 2 ^ 20 * (r - s) < h := by
    rcases rg.2 with e | ⟨e1, e2⟩
    · have : (hi : ℝ) * 1048576 < 10000 * (h + S) := by exact_mod_cast e
      linarith
    · have e1 : (0 : ℝ) ≤ h := by exact_mod_cast e1
      have e2 : (V : ℝ) ≤ h * h := by exact_mod_cast e2
      nlinarith
  have P := cover_sound hg hV (by omega) hs0 (u := r - s) (w := 64 * (2 ^ 40 * (q - (r - s) ^ 2)) / (V - (2 ^ 20 * (r - s)) ^ 2)) (t := q - (r - s) ^ 2)
    (by linarith) hs1.le hs2 (div_mul_cancel₀ _ pos.ne') t 0 64 l h cv r1 r2
    (by rw [Nat.cast_zero]; exact div_nonneg (by linarith) pos.le)
    (by rw [div_lt_iff₀ pos]; push_cast; linarith) L hL (by
      rw [show (r - s) ^ 2 + (q - (r - s) ^ 2) = q by ring, le_div_iff₀ two_pos, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      nlinarith)
  rw [show (r - s) ^ 2 + (q - (r - s) ^ 2) = q by ring, show s + (r - s) = r by ring] at P
  exact P

end T21.Ref.Cert
