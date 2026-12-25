import T21.LiftSum

/-! **Positivity** of the sum of the pair polynomials from the lift certificate, with the factor `θ` of the quartic loss. -/

namespace T21.Ref.Lift
open Finset CAP CAP.PSD T21.Ref.Cert
open scoped RealInnerProductSpace

/-! ### The pairs -/

theorem quad3 {a b c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ^ 2 ≤ 4 * a * c) : 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  rcases ha.eq_or_lt with e | p
  · have : b = 0 := by rw [← e] at h; nlinarith [sq_nonneg b]
    rw [← e, this]; nlinarith [sq_nonneg y]
  · have k : 0 ≤ (4 * a) * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
      nlinarith [sq_nonneg (2 * a * x + b * y), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]
    exact nonneg_of_mul_nonneg_right k (by positivity)

theorem pair_alg {B : ℕ → ℝ} {fa fb ta Yi Yj Ri Rj P q x y m : ℝ} (h2 : 2 * B 2 = B 8) (h3 : B 3 = 0) (h10 : B 10 = 0) (h6 : B 6 = -(fa * fa))
    (h5 : B 5 = 2 * (fa * fb)) (hu : 0 ≤ 2 * B 4 + 2 * (fb * fb) - B 9) (h9 : B 9 * B 9 ≤ 2 * ((2 * B 4 + 2 * (fb * fb) - B 9) * ta)) (ht : 0 ≤ ta)
    (hi : 2 ^ 34 * x + 2 * Yi = Ri) (hj : 2 ^ 34 * y + 2 * Yj = Rj) (he : |B 8 * P * (Ri + Rj)| ≤ m) :
    2 ^ 68 * B 0 * q + B 1 * P ^ 2 + 2 ^ 68 * B 7 * (x + y - q / 2) - 2 * B 8 * P * (Yi + Yj) - (fa * P ^ 2 - 2 ^ 68 * fb * q) ^ 2 / 2 ^ 68 -
      2 ^ 69 * ta * (x ^ 2 + y ^ 2) - m ≤ 2 ^ 102 * pol (fun k : Fin 11 => B k / 2 ^ 34) (P / 2 ^ 34) q (x + y - q / 2) := by
  have a := quad3 (x := q) (y := x + y) (a := (2 * B 4 + 2 * (fb * fb) - B 9) / 2) (b := B 9) (c := ta) (by linarith) ht (by nlinarith)
  have b := mul_nonneg ht (sq_nonneg (x - y))
  have c := (abs_le.mp he).1
  have e : 2 ^ 102 * pol (fun k : Fin 11 => B k / 2 ^ 34) (P / 2 ^ 34) q (x + y - q / 2) =
      2 ^ 68 * B 0 * q + B 1 * P ^ 2 + 2 ^ 68 * B 7 * (x + y - q / 2) - 2 * B 8 * P * (Yi + Yj) - (fa * P ^ 2 - 2 ^ 68 * fb * q) ^ 2 / 2 ^ 68 +
      2 ^ 68 * ((2 * B 4 + 2 * (fb * fb) - B 9) / 2 * q ^ 2 + B 9 * q * (x + y)) + B 8 * P * (Ri + Rj) := by
    unfold pol
    simp only [show ((0 : Fin 11) : ℕ) = 0 from rfl, show ((1 : Fin 11) : ℕ) = 1 from rfl, show ((2 : Fin 11) : ℕ) = 2 from rfl,
      show ((3 : Fin 11) : ℕ) = 3 from rfl, show ((4 : Fin 11) : ℕ) = 4 from rfl, show ((5 : Fin 11) : ℕ) = 5 from rfl, show ((6 : Fin 11) : ℕ) = 6 from rfl,
      show ((7 : Fin 11) : ℕ) = 7 from rfl, show ((8 : Fin 11) : ℕ) = 8 from rfl, show ((9 : Fin 11) : ℕ) = 9 from rfl, show ((10 : Fin 11) : ℕ) = 10 from rfl]
    rw [h3, h10, h6, h5, ← h2, ← hi, ← hj]
    ring
  rw [e]
  nlinarith

variable {D : Dat} {L : Lft}

/-- The numbers of a class. -/
structure CoefOk (D : Dat) (L : Lft) (c : ℕ) : Prop where
  h2 : 2 * Bk D c 2 = Bk D c 8
  h3 : Bk D c 3 = 0
  h10 : Bk D c 10 = 0
  h6 : Bk D c 6 = -((faN L c : ℝ) * faN L c)
  h5 : Bk D c 5 = 2 * ((faN L c : ℝ) * fbN L c)
  le : ∀ k < 11, |Bk D c k| ≤ 2 ^ 41
  u : 0 ≤ 2 * Bk D c 4 + 2 * ((fbN L c : ℝ) * fbN L c) - Bk D c 9
  h9 : Bk D c 9 * Bk D c 9 ≤ 2 * ((2 * Bk D c 4 + 2 * ((fbN L c : ℝ) * fbN L c) - Bk D c 9) * taN L c)

theorem coef_sound {c : ℕ} (h : coefOk D L c = true) : CoefOk D L c := by
  unfold coefOk at h
  simp only [frcI_eq] at h
  simp only [show ∀ a b : Bool, and a b = (a && b) from fun _ _ => rfl, Bool.and_eq_true] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  have a1 := le_sound a1
  have a2 := le_sound a2
  have a3 := nea_sound a3
  have a4 := nea_sound a4
  have a5 := nea_sound a5
  have a6 := nea_sound a6
  have a8 := le_sound a8
  have a9 := le_sound a9
  simp only [isub, imul, iadd, abs_nonpos_iff] at a1 a2 a3 a4 a5 a6 a8 a9
  have e : 2 * bk D c 2 = bk D c 8 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun k hk => ?_, ?_, ?_⟩
  · unfold Bk; exact_mod_cast e
  · unfold Bk; exact_mod_cast a3
  · unfold Bk; exact_mod_cast a4
  · unfold Bk; rw [eq_neg_iff_add_eq_zero]; exact_mod_cast a5
  · unfold Bk; rw [← sub_eq_zero]; exact_mod_cast a6
  · have := nea_real (allN_sound a7 hk)
    unfold Bk
    refine this.trans (le_of_eq ?_)
    norm_num
  · unfold Bk; exact_mod_cast a8
  · unfold Bk; exact_mod_cast a9

theorem l1_le_norm (u : V) : l1 (v3 u) ≤ 2 * ‖u‖ := by
  have a := l1_sq (v3 u)
  rw [nn_v3] at a
  nlinarith [l1_nonneg (v3 u), norm_nonneg u]

/-- The feature of a pair. -/
noncomputable def psi (D : Dat) (L : Lft) (i j : ℕ) (u v : V3 ℝ) : ℝ :=
  faN L (cls D i j) * (dx D i j u - dx D i j v) ^ 2 - 2 ^ 68 * fbN L (cls D i j) * (Cert.nn u + Cert.nn v - 2 * dt u v)

theorem relP_dz (x : V3 ℤ) (u : V3 ℝ) : relP (ringAr ℝ) x u = 2 ^ 34 * Cert.nn u + 2 * dz x u := by
  simp only [relP, dot3, sq3, cst3, ar_add, ar_mul, ar_int, pw_cast, Cert.nn, dz]
  push_cast
  ring

theorem pair_low {i j : Fin 21} {X d : Config} (hc : CoefOk D L (cls D i j)) (ci : Close (xP D i) (X i)) (cj : Close (xP D j) (X j)) (hi : ‖X i‖ = 1)
    (hj : ‖X j‖ = 1) (hi' : ‖X i + d i‖ = 1) (hj' : ‖X j + d j‖ = 1) (hs : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ 1 / 2) :
    pairQ D i j (v3 (d i)) (v3 (d j)) - psi D L i j (v3 (d i)) (v3 (d j)) ^ 2 / 2 ^ 68 -
        2 ^ 69 * taN L (cls D i j) * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2) - (2 ^ 85 + 2 ^ 80) * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) ≤
      2 ^ 102 * pol (wf D i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) := by
  have par : ‖d i - d j‖ ^ 2 + ‖d i + d j‖ ^ 2 = 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ (d i) (d j); nlinarith
  have q : Cert.nn (v3 (d i)) + Cert.nn (v3 (d j)) - 2 * dt (v3 (d i)) (v3 (d j)) = ‖d i - d j‖ ^ 2 := by
    rw [norm_xyz]; simp only [Cert.nn, dt, v3, PiLp.sub_apply]; ring
  have n0 := norm_nonneg (d i - d j)
  have n1 : ‖X i - X j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hi, hj]; norm_num)
  have hD : ‖d i - d j‖ ≤ 1 := by nlinarith [sq_nonneg ‖d i + d j‖]
  have ip : |⟪X i - X j, d i - d j⟫| ≤ 2 * ‖d i - d j‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right n1 n0)
  set P := dx D i j (v3 (d i)) - dx D i j (v3 (d j)) with hP
  have ph : pHat (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) = P := by
    rw [hP]; simp only [pHat, dx, dz, ptD]; push_cast; ring
  have pn := pHat_near (D := D) ci cj (d := d)
  rw [ph] at pn
  -- the rounded product
  have near := pol_near (b := fun k => 4 * wf D i j k) (fun k => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : wf D i j k = Bk D (cls D i j) k / 2 ^ 34 := rfl
      have h := hc.le k k.isLt
      rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34)]
      have := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 34)
      norm_num at this ⊢; linarith) (p := ⟪X i - X j, d i - d j⟫)
    (p' := P / 2 ^ 34) (D := ‖d i - d j‖) (L := ‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)
    (W := ‖d i‖ ^ 2 + ‖d j‖ ^ 2) n0 hD ip pn (by nlinarith [sq_nonneg ‖d i + d j‖]) (by linarith)
  have four : ∀ p q L : ℝ, pol (fun k => 4 * wf D i j k) p q L = 4 * pol (wf D i j) p q L := fun p q L => by unfold pol; ring
  rw [four, four] at near
  -- the cubic term
  have ri := rel_le ci hi hi'
  have rj := rel_le cj hj hj'
  have er : |Bk D (cls D i j) 8 * P * (relP (ringAr ℝ) (xP D i) (v3 (d i)) + relP (ringAr ℝ) (xP D j) (v3 (d j)))| ≤ 2 ^ 80 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
    have p : |P| ≤ 2 ^ 36 * ‖d i - d j‖ := by
      have a : |P / 2 ^ 34| ≤ |⟪X i - X j, d i - d j⟫| + |⟪X i - X j, d i - d j⟫ - P / 2 ^ 34| := by
        have := abs_sub ⟪X i - X j, d i - d j⟫ (⟪X i - X j, d i - d j⟫ - P / 2 ^ 34)
        rwa [sub_sub_cancel] at this
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34), div_le_iff₀ (by positivity)] at a
      have b : ‖d i - d j‖ / 2 ^ 32 ≤ ‖d i - d j‖ := div_le_self n0 (by norm_num)
      nlinarith
    have r : |relP (ringAr ℝ) (xP D i) (v3 (d i)) + relP (ringAr ℝ) (xP D j) (v3 (d j))| ≤ 4 * (‖d i‖ + ‖d j‖) := by
      refine (abs_add_le _ _).trans ?_
      have := l1_le_norm (d i); have := l1_le_norm (d j)
      linarith
    have t : ‖d i - d j‖ ≤ ‖d i‖ + ‖d j‖ := norm_sub_le _ _
    have s0 : 0 ≤ ‖d i‖ + ‖d j‖ := by positivity
    rw [abs_mul, abs_mul]
    calc _ ≤ 2 ^ 41 * (2 ^ 36 * (‖d i‖ + ‖d j‖)) * (4 * (‖d i‖ + ‖d j‖)) := by
          refine mul_le_mul (mul_le_mul (hc.le 8 (by norm_num)) (p.trans (mul_le_mul_of_nonneg_left t (by positivity))) (abs_nonneg _) (by positivity)) r (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (‖d i‖ - ‖d j‖)]
  have alg := pair_alg (B := Bk D (cls D i j)) (ta := taN L (cls D i j)) (q := ‖d i - d j‖ ^ 2) hc.h2 hc.h3 hc.h10 hc.h6 hc.h5 hc.u hc.h9 (Int.cast_nonneg (Int.natCast_nonneg _))
    (relP_dz _ _).symm (relP_dz _ _).symm er
  rw [nn_v3, nn_v3] at alg
  have w : pol (wf D i j) = pol (fun k : Fin 11 => Bk D (cls D i j) k / 2 ^ 34) := rfl
  rw [w] at near ⊢
  have f : pairQ D i j (v3 (d i)) (v3 (d j)) - psi D L i j (v3 (d i)) (v3 (d j)) ^ 2 / 2 ^ 68 =
      2 ^ 68 * Bk D (cls D i j) 0 * ‖d i - d j‖ ^ 2 + Bk D (cls D i j) 1 * P ^ 2 + 2 ^ 68 * Bk D (cls D i j) 7 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) -
        2 * Bk D (cls D i j) 8 * P * (dz (xP D i) (v3 (d i)) + dz (xP D j) (v3 (d j))) -
        (faN L (cls D i j) * P ^ 2 - 2 ^ 68 * fbN L (cls D i j) * ‖d i - d j‖ ^ 2) ^ 2 / 2 ^ 68 := by
    unfold pairQ psi
    rw [q, ← hP, nn_v3, nn_v3]
  rw [f]
  linarith

/-! ### All features -/

theorem pi_le (s : Fin 231) : pi s ≤ pj s := by revert s; decide +kernel
theorem ps_fi (s : Fin 231) : ps (fi s) (fj s) = s := by revert s; decide +kernel
theorem ps_ok (i j : Fin 21) (h : i ≤ j) : ps i j < 231 ∧ fi (ps i j) = i ∧ fj (ps i j) = j := by revert i j; decide +kernel

theorem sum_feat (g : Fin 21 → Fin 21 → ℝ) : ∑ s : Fin 231, g (pi s) (pj s) = pairSum g + ∑ i, g i i := by
  have a : pairSum g + ∑ i, g i i = ∑ p ∈ univ.filter (fun p : Fin 21 × Fin 21 => p.1 ≤ p.2), g p.1 p.2 := by
    rw [sum_filter, Fintype.sum_prod_type, pairSum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ∀ j, (if i ≤ j then g i j else 0) = (if i < j then g i j else 0) + if i = j then g i j else 0 := by
      intro j
      rcases lt_trichotomy i j with c | c | c
      · rw [if_pos c.le, if_pos c, if_neg c.ne, add_zero]
      · subst c; simp
      · rw [if_neg c.not_ge, if_neg c.not_gt, if_neg c.ne', add_zero]
    simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [a]
  refine sum_bij' (fun s _ => (pi s, pj s)) (fun p hp => ⟨ps p.1 p.2, (ps_ok p.1 p.2 (mem_filter.mp hp).2).1⟩) ?_ ?_ ?_ ?_ ?_
  · intro s _; exact mem_filter.mpr ⟨mem_univ _, pi_le s⟩
  · intro p _; exact mem_univ _
  · intro s _; exact Fin.ext (ps_fi s)
  · intro p hp
    have := (ps_ok p.1 p.2 (mem_filter.mp hp).2).2
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  · intro s _; rfl

/-- The value of a feature. -/
theorem zf_val (d : Config) (s : Fin 231) : zf (prodF (Xr D L) (Ar D L)) (flat d) s ^ 2 =
    if pi s = pj s then (naN L (pi s) * 2 ^ 68 * ‖d (pi s)‖ ^ 2) ^ 2 else psi D L (pi s) (pj s) (v3 (d (pi s))) (v3 (d (pj s))) ^ 2 := by
  rw [zf_prod]
  have w : ∀ e, ∑ p, Xr D L s p * flat d (p, e) = d (pi s) e + (ft D L s).c * d (pj s) e := fun e => sum_Xr s fun p => flat d (p, e)
  simp only [w, Fin.sum_univ_three, Ar, vc, show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl, comp0, comp1, comp2]
  simp only [show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide, show (1 : Fin 3) = 0 ↔ False by decide,
    show (1 : Fin 3) = 2 ↔ False by decide, show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide, if_true, if_false]
  split_ifs with q
  · have f : ft D L s = ⟨fi s, fi s, 0, xP D (fi s), 0, naN L (fi s)⟩ := by
      have : fi s = fj s := congrArg Fin.val q
      unfold ft ftr; rw [← this, Nat.beq_refl]; rfl
    rw [f, norm_xyz]
    simp only [pi]
    push_cast
    ring
  · have f : ft D L s = ⟨fi s, fj s, -1, sub3 intAr (xP D (fi s)) (xP D (fj s)), faN L (cls D (fi s) (fj s)), fbN L (cls D (fi s) (fj s))⟩ := by
      have : fi s ≠ fj s := fun h => q (Fin.ext h)
      unfold ft ftr; rw [nbeq this]; rfl
    rw [f]
    simp only [psi, dx, dz, Cert.nn, dt, v3, sub3, asub, pi, pj]
    push_cast
    ring

/-- **All checks of a lift certificate** (without the scalar inequalities of the classes): `n` classes, the matrices are definite with the
factors `cols` and `cols'`. -/
structure LiftOk (D : Dat) (L : Lft) (n cols cols' : ℕ) : Prop where
  n1 : L.P.n = 126
  n2 : L.Q.n = 231
  psd1 : check L.P L.rows cols = true
  psd2 : check L.Q L.gows cols' = true
  coef : allN (coefOk D L) n = true
  node : allN (nodeOk D L) 21 = true
  coup : allN (coupOk L) 63 = true
  own : allN (ownOk D L) 21 = true
  cross : ∀ i j : Fin 21, i < j → crossOk D L i j = true
  row : ∀ s : Fin 231, rowOk D L s = true
  lt : ∀ i j : Fin 21, i < j → cls D i j < n
  mu : 0 ≤ L.mu ∧ L.mu ≤ 2 ^ 40
  om : 0 ≤ L.om ∧ L.om ≤ 2 ^ 60

/-- The definite form of the certificate: the quadratic part of the comparison with the penalty, minus the margin. -/
noncomputable def Kf (L : Lft) (d : Config) : ℝ := formK L (flat d) / 2 ^ 41

set_option profiler true
set_option profiler.threshold 1500
namespace LiftOk
variable {n cols cols' : ℕ}

theorem kf_nonneg (K : LiftOk D L n cols cols') (d : Config) : 0 ≤ Kf L d :=
  div_nonneg (formK_nonneg K.n1 K.psd1 K.coup _) (by positivity)

/-- **Positivity**, for every `θ` with `gam |d|² ≤ θ`. -/
theorem pos (K : LiftOk D L n cols cols') {X d : Config} (hX : ∀ i, ‖X i‖ = 1) (hc : ∀ i : Fin 21, Close (xP D i) (X i))
    (hd : ∀ i, ‖X i + d i‖ = 1) (g : Gauge X d) (hm : mass d ≤ 1 / 2) {θ : ℝ} (hθ : ((L.ga : ℝ) + 231) / 2 ^ 20 * mass d ≤ θ) :
    (1 - θ) * Kf L d + ((D.la : ℝ) - 170) / 2 ^ 20 * mass d ≤ polSum X (wf D) d + D.W.kap / 2 ^ 20 * soft (softV D) d := by
  have m0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have two : ∀ i j : Fin 21, i < j → ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ mass d := fun i j hij => by
    rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have one : ∀ i, ‖d i‖ ^ 2 ≤ mass d := fun i => single_le_sum (f := fun k => ‖d k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have co : ∀ i j : Fin 21, i < j → CoefOk D L (cls D i j) := fun i j h => coef_sound (allN_sound K.coef (K.lt i j h))
  -- the pairs
  have pr := pairSum_le fun i j hij => pair_low (co i j hij) (hc i) (hc j) (hX i) (hX j) (hd i) (hd j) ((two i j hij).trans hm)
  -- the squares
  have sq := squares_le K.n1 K.psd1 K.coup K.n2 K.psd2 K.row (flat d)
  have fm : ∑ r, flat d r ^ 2 = mass d := by
    rw [Fintype.sum_prod_type, mass]
    exact sum_congr rfl fun i _ => by rw [norm_xyz, Fin.sum_univ_three]; rfl
  rw [fm, sum_congr rfl fun s _ => zf_val d s,
    sum_feat fun i j => if i = j then (naN L i * 2 ^ 68 * ‖d i‖ ^ 2) ^ 2 else psi D L i j (v3 (d i)) (v3 (d j)) ^ 2,
    show pairSum (fun i j => if i = j then (naN L i * 2 ^ 68 * ‖d i‖ ^ 2) ^ 2 else psi D L i j (v3 (d i)) (v3 (d j)) ^ 2) =
      pairSum fun i j => psi D L i j (v3 (d i)) (v3 (d j)) ^ 2 from pairSum_congr fun i j hij => if_neg hij.ne,
    sum_congr rfl fun i _ => if_pos rfl] at sq
  have kn := formK_nonneg K.n1 K.psd1 K.coup (flat d)
  -- the fourth powers of the points
  have no : pairSum (fun i j => 2 ^ 69 * taN L (cls D i j) * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2)) + 2 ^ 68 * L.mu * ∑ i, (‖d i‖ ^ 2) ^ 2 ≤
      (∑ i : Fin 21, (naN L i * 2 ^ 68 * ‖d i‖ ^ 2) ^ 2) / 2 ^ 68 := by
    have f := full_split fun i j : Fin 21 => if j = i then 0 else 2 ^ 69 * taN L (cl2 D i j) * (‖d i‖ ^ 2) ^ 2
    have z : ∑ i : Fin 21, (if i = i then (0 : ℝ) else 2 ^ 69 * taN L (cl2 D i i) * (‖d i‖ ^ 2) ^ 2) = 0 := sum_eq_zero fun i _ => if_pos rfl
    rw [z, zero_add] at f
    have g : pairSum (fun i j => (if j = i then (0 : ℝ) else 2 ^ 69 * taN L (cl2 D i j) * (‖d i‖ ^ 2) ^ 2) + if i = j then 0 else 2 ^ 69 * taN L (cl2 D j i) * (‖d j‖ ^ 2) ^ 2) =
        pairSum fun i j => 2 ^ 69 * taN L (cls D i j) * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2) :=
      pairSum_congr fun i j hij => by rw [if_neg hij.ne', if_neg hij.ne, cl2_lt (Fin.lt_def.mp hij), cl2_gt (Fin.lt_def.mp hij)]; ring
    rw [← g, ← f, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_le_sum fun i _ => ?_
    have a := le_sound (allN_sound K.node i.isLt)
    have e : ((sumN intAr (fun j => cond (Nat.beq j i) 0 (taN L (cl2 D i j))) 21 : ℤ) : ℝ) = ∑ j : Fin 21, if j = i then 0 else (taN L (cl2 D i j) : ℝ) := by
      rw [intAr_eq, sumN_eq, sum_range]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      split_ifs with q
      · rw [q, Nat.beq_refl]; exact Int.cast_zero
      · rw [nbeq fun w => q (Fin.ext w)]; rfl
    simp only [iadd, imul] at a
    have a : 2 * ((sumN intAr (fun j => cond (Nat.beq j i) 0 (taN L (cl2 D i j))) 21 : ℤ) : ℝ) + L.mu ≤ (naN L i : ℝ) * naN L i := by exact_mod_cast a
    rw [e] at a
    have b : ∑ j : Fin 21, (if j = i then (0 : ℝ) else 2 ^ 69 * taN L (cl2 D i j) * (‖d i‖ ^ 2) ^ 2) = 2 ^ 69 * (‖d i‖ ^ 2) ^ 2 * ∑ j : Fin 21, if j = i then 0 else (taN L (cl2 D i j) : ℝ) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [b]
    have := mul_le_mul_of_nonneg_left a (mul_nonneg (by norm_num) (sq_nonneg _) : (0 : ℝ) ≤ (2 : ℝ) ^ 68 * (‖d i‖ ^ 2) ^ 2)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  -- the radial terms
  have ra : 4 * L.mu * ∑ i : Fin 21, dz (xP D i) (v3 (d i)) ^ 2 ≤ 2 ^ 68 * L.mu * ∑ i, (‖d i‖ ^ 2) ^ 2 + 2 ^ 80 * mass d := by
    have m1 : (0 : ℝ) ≤ L.mu := by exact_mod_cast K.mu.1
    have m2 : (L.mu : ℝ) ≤ 2 ^ 40 := by exact_mod_cast K.mu.2
    have one' : ∀ i : Fin 21, 4 * dz (xP D i) (v3 (d i)) ^ 2 ≤ 2 ^ 68 * (‖d i‖ ^ 2) ^ 2 + 2 ^ 38 * ‖d i‖ ^ 2 := fun i => by
      have a := relP_dz (xP D i) (v3 (d i))
      have b := (rel_le (hc i) (hX i) (hd i)).trans (mul_le_mul_of_nonneg_left (l1_le_norm (d i)) two_pos.le)
      rw [nn_v3] at a
      set ρ := relP (ringAr ℝ) (xP D i) (v3 (d i))
      have n0 := norm_nonneg (d i)
      have n1 : ‖d i‖ ≤ 1 := by nlinarith [one i]
      have e : 4 * dz (xP D i) (v3 (d i)) ^ 2 = 2 ^ 68 * (‖d i‖ ^ 2) ^ 2 - 2 ^ 35 * ‖d i‖ ^ 2 * ρ + ρ ^ 2 := by
        rw [show dz (xP D i) (v3 (d i)) = (ρ - 2 ^ 34 * ‖d i‖ ^ 2) / 2 by linarith]; ring
      have b' := abs_le.mp b
      have s : ρ ^ 2 ≤ 16 * ‖d i‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
      have t : -(2 ^ 35 * ‖d i‖ ^ 2 * ρ) ≤ 2 ^ 37 * ‖d i‖ ^ 2 := by nlinarith [sq_nonneg ‖d i‖]
      rw [e]; nlinarith [sq_nonneg ‖d i‖]
    have s := sum_le_sum fun i (_ : i ∈ univ) => one' i
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at s
    change _ ≤ _ + 2 ^ 38 * mass d at s
    have t := mul_le_mul_of_nonneg_left s m1
    have u := mul_le_mul_of_nonneg_right m2 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 38) m0)
    nlinarith
  -- the gauge and the soft vectors
  have ga := gauge_small (x := fun i : Fin 21 => xP D i) hc g
  have ga' : L.om * ((∑ i : Fin 21, (Cv D i (v3 (d i))).x) ^ 2 + (∑ i : Fin 21, (Cv D i (v3 (d i))).y) ^ 2 + (∑ i : Fin 21, (Cv D i (v3 (d i))).z) ^ 2) ≤ 2 ^ 68 * mass d := by
    have o1 : (0 : ℝ) ≤ L.om := by exact_mod_cast K.om.1
    have o2 : (L.om : ℝ) ≤ 2 ^ 60 := by exact_mod_cast K.om.2
    refine (mul_le_mul_of_nonneg_left ga o1).trans ?_
    nlinarith
  have so := soft_eq D d
  have tf := total_form (D := D) (L := L) fun i => v3 (d i)
  have kl := formK_le K.n1 K.psd1 K.cross (fun i => allN_sound K.own i.isLt) d
  rw [← tf] at kl
  have so' : (∑ i : Fin 21, (Tv D i (v3 (d i))).x) ^ 2 + (∑ i : Fin 21, (Tv D i (v3 (d i))).y) ^ 2 + (∑ i : Fin 21, (Tv D i (v3 (d i))).z) ^ 2 = 2 ^ 68 * soft (softV D) d := so
  rw [so', show ∑ i : Fin 21, Cert.nn (v3 (d i)) = mass d from sum_congr rfl fun i _ => nn_v3 _] at kl
  -- all together
  have s1 : pairSum (fun i j => pairQ D i j (v3 (d i)) (v3 (d j)) - psi D L i j (v3 (d i)) (v3 (d j)) ^ 2 / 2 ^ 68 -
        2 ^ 69 * taN L (cls D i j) * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2) - (2 ^ 85 + 2 ^ 80) * (‖d i‖ ^ 2 + ‖d j‖ ^ 2)) +
      pairSum (fun i j => psi D L i j (v3 (d i)) (v3 (d j)) ^ 2) / 2 ^ 68 + pairSum (fun i j => 2 ^ 69 * taN L (cls D i j) * ((‖d i‖ ^ 2) ^ 2 + (‖d j‖ ^ 2) ^ 2)) +
      (2 ^ 85 + 2 ^ 80) * (20 * mass d) = pairSum fun i j => pairQ D i j (v3 (d i)) (v3 (d j)) := by
    rw [mass, ← pairSum_one, ← pairSum_mul, div_eq_inv_mul, ← pairSum_mul, ← pairSum_add, ← pairSum_add, ← pairSum_add]
    exact pairSum_congr fun i j _ => by ring
  have s2 : pairSum (fun i j => 2 ^ 102 * pol (wf D i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)) =
      2 ^ 102 * polSum X (wf D) d := pairSum_mul _ _
  rw [s2] at pr
  have th : 2 ^ 109 * ((L.ga : ℝ) + 231) * mass d * formK L (flat d) ≤ 2 ^ 129 * θ * formK L (flat d) := by
    refine mul_le_mul_of_nonneg_right ?_ kn
    have := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 ^ 129)
    linarith
  have sq := sq.trans th
  have dv := div_le_div_of_nonneg_right sq (by positivity : (0 : ℝ) ≤ 2 ^ 68)
  rw [add_div] at dv
  unfold Kf
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 102)
  have e1 : 2 ^ 102 * ((1 - θ) * (formK L (flat d) / 2 ^ 41) + ((D.la : ℝ) - 170) / 2 ^ 20 * mass d) =
      2 ^ 61 * formK L (flat d) - 2 ^ 129 * θ * formK L (flat d) / 2 ^ 68 + 2 ^ 82 * ((D.la : ℝ) - 170) * mass d := by ring
  have e2 : (2 : ℝ) ^ 102 * (polSum X (wf D) d + D.W.kap / 2 ^ 20 * soft (softV D) d) = 2 ^ 102 * polSum X (wf D) d + D.W.kap * 2 ^ 14 * (2 ^ 68 * soft (softV D) d) := by ring
  rw [e1, e2]
  linarith

end LiftOk
end T21.Ref.Lift
