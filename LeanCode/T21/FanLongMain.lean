import T21.FanLongEnd

/-! S24c, long edges: `Long.no_data`, the energy certificate applied to a minimizer. -/
noncomputable section
namespace T21.Long
open Finset Two
open scoped RealInnerProductSpace

variable {D : Da}

theorem lower_sum (L : List Pl) (t u w : ℝ) :
    (L.map fun p => ((p.α : ℝ) + p.β * (p.S * t + p.A * u + p.B * w) / 1000000 + p.γ * t) / 1000000000).sum =
      ((sumI (L.map (·.α)) : ℝ) + ((sumI (L.map fun p => p.β * p.S) : ℝ) * t + (sumI (L.map fun p => p.β * p.A) : ℝ) * u +
        (sumI (L.map fun p => p.β * p.B) : ℝ) * w) / 1000000 + (sumI (L.map (·.γ)) : ℝ) * t) / 1000000000 := by
  induction L with
  | nil => simp [sumI]
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, sumI]; push_cast; ring

theorem const_split (L : List Pl) : (L.map fun p => -(19 * D.g p 0) + D.hI p).sum = -(19 * (L.map fun p => D.g p 0).sum) + (L.map D.hI).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem excl (B : Base D) {mi mj : ℤ} {li li' lj lj' : List Pc} (i0 : 4800 < mi) (i1 : mi < 16000) (j0 : 4800 < mj) (j1 : mj < 16000)
    (a1 : freeOk D D.I 100 8160 4800 mi li = true) (a2 : freeOk D D.I 100 8160 mi 16000 li' = true)
    (b1 : freeOk D D.J 92 0 4800 mj lj = true) (b2 : freeOk D D.J 92 0 mj 16000 lj' = true)
    {sl : List Sl} (all : slsOk D 1020 sl = true) (h7 : S07) : NoData := by
  intro Y i j e f hY ij long d
  have o := B.ok
  have S0 := o.S
  have un := hY.1.2
  obtain ⟨eU, sep⟩ := h7 Y hY
  have F := d.fr
  have one := F.unit (un j)
  have ru : ∀ a b, chord Y a b ≤ 2 := fun a b => by
    have := norm_sub_le (Y a) (Y b); rw [un, un] at this; rw [chord]; linarith
  have tt : ∀ a b, ⟪Y a, Y b⟫ = 1 - chord Y a b^2 / 2 := fun a b => by rw [chord_sq un]; ring
  have rp : 0 < chord Y i j := by linarith
  have ht := tt i j
  obtain ⟨r0, r1, b, c, hc, e0, e1, m, ul⟩ := sls_sound one d.u0 d.w0 rp ht d.reg sl 1020 (by norm_num) all (by push_cast; linarith)
  have t1 : ⟪Y i, Y j⟫ < 1 := by rw [ht]; have := pow_pos rp 2; linarith
  have uw : ⟪e, Y j⟫^2 ≤ 1 - ⟪Y i, Y j⟫^2 := by have := sq_nonneg ⟪f, Y j⟫; linarith
  have T0 : 0 < 1 - ⟪Y i, Y j⟫^2 := lt_of_lt_of_le (pow_pos d.u0 2) uw
  have T1 : 1 - ⟪Y i, Y j⟫^2 ≤ 0.92 := by
    have h : (1 - ⟪Y i, Y j⟫)^2 ≤ 0.54476 * (1 - ⟪Y i, Y j⟫^2) := by
      have a := d.reg
      have b : (1 - ⟪Y i, Y j⟫)^2 ≤ (1 - ⟪Y i, Y j⟫ - 0.31448 * ⟪f, Y j⟫)^2 := pow_le_pow_left₀ (by linarith) (by linarith [d.w0]) 2
      linarith
    have : 0.294 ≤ ⟪Y i, Y j⟫ := by
      by_contra n
      push Not at n
      nlinarith only [h, n, t1]
    nlinarith only [this]
  simp only [ceOk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨_, pls, ⟨pr, prl⟩, tot⟩ := hc
  have ok : ∀ p ∈ c.pl, plOk D b p = true := fun p hp => List.all_eq_true.mp pls p hp
  have VV := fun p hp => valid_sound (by have := ok p hp; simp only [plOk, Bool.and_eq_true] at this; exact this.1 : validOk b p = true) m t1.le
  have M0 : ∀ p ∈ c.pl, (0 : ℝ) < p.M := fun p hp => (VV p hp).1
  -- the normals of the planes
  obtain ⟨nv, hnv⟩ : ∃ nv : Pl → V, ∀ p, nv p = ((p.S : ℝ) / p.M) • Y i + ((p.A : ℝ) / p.M) • e + ((p.B : ℝ) / p.M) • f := ⟨_, fun _ => rfl⟩
  have ev : ∀ p z, ⟪nv p, z⟫ = (p.S * ⟪Y i, z⟫ + p.A * ⟪e, z⟫ + p.B * ⟪f, z⟫) / p.M := fun p z => by
    rw [hnv]; simp only [inner_add_left, real_inner_smul_left]; ring
  have xx : ⟪Y i, Y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un]; norm_num
  have yy : ⟪Y j, Y j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un]; norm_num
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.ee]; norm_num
  have ff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.ff]; norm_num
  have ex : ⟪e, Y i⟫ = 0 := by rw [real_inner_comm, F.xe]
  have fx : ⟪f, Y i⟫ = 0 := by rw [real_inner_comm, F.xf]
  have fe : ⟪f, e⟫ = 0 := by rw [real_inner_comm, F.ef]
  have nx : ∀ p, ⟪nv p, Y i⟫ = p.S / p.M := fun p => by rw [ev, xx, ex, fx]; ring
  have ne' : ∀ p, ⟪nv p, e⟫ = p.A / p.M := fun p => by rw [ev, F.xe, ee, fe]; ring
  have nf : ∀ p, ⟪nv p, f⟫ = p.B / p.M := fun p => by rw [ev, F.xf, F.ef, ff]; ring
  have nn : ∀ p p', ⟪nv p, nv p'⟫ = (p.S * p'.S + p.A * p'.A + p.B * p'.B) / (p.M * p'.M) := fun p p' => by
    rw [ev, real_inner_comm, nx, real_inner_comm (nv p') e, ne', real_inner_comm (nv p') f, nf, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div, ← add_div, div_div, mul_comm (p'.M : ℝ)]
  have hn : ∀ p ∈ c.pl, ‖nv p‖ = 1 := fun p hp => by
    have a := nn p p
    have q := (VV p hp).2.2.1
    have M := M0 p hp
    rw [real_inner_self_eq_norm_sq, show (p.S * p.S + p.A * p.A + p.B * p.B : ℝ) = p.M * p.M by linarith, div_self (by positivity)] at a
    have := norm_nonneg (nv p); nlinarith
  have below : ∀ p ∈ c.pl, ∀ z, ⟪nv p, Y z⟫ ≤ p.S / p.M := fun p hp z => by
    obtain ⟨M, Sp, _, _, h1, h2, _⟩ := VV p hp
    have a := d.cap _ _ h1 h2 z
    rw [ev, div_le_div_iff_of_pos_right M]
    have := mul_le_mul_of_nonneg_left a Sp.le
    have e : (p.S : ℝ) * (⟪Y i, Y z⟫ + p.A / p.S * ⟪e, Y z⟫ + p.B / p.S * ⟪f, Y z⟫) = p.S * ⟪Y i, Y z⟫ + p.A * ⟪e, Y z⟫ + p.B * ⟪f, Y z⟫ := by
      field_simp
    linarith
  -- the direction at `j`
  obtain ⟨γ, γ0, γ2⟩ : ∃ γ : ℝ, 0 < γ ∧ γ^2 = 1 - ⟪Y i, Y j⟫^2 := ⟨√(1 - ⟪Y i, Y j⟫^2), Real.sqrt_pos.mpr T0, Real.sq_sqrt T0.le⟩
  obtain ⟨e', he'⟩ : ∃ e' : V, γ • e' = Y i - ⟪Y i, Y j⟫ • Y j := ⟨γ⁻¹ • (Y i - ⟪Y i, Y j⟫ • Y j), by rw [smul_smul, mul_inv_cancel₀ γ0.ne', one_smul]⟩
  have g1 : ∀ z, γ * ⟪e', z⟫ = ⟪Y i, z⟫ - ⟪Y i, Y j⟫ * ⟪Y j, z⟫ := fun z => by
    rw [← real_inner_smul_left, he', inner_sub_left, real_inner_smul_left]
  have O : Ortho (Y j) e' := by
    have a : ⟪Y j, e'⟫ = 0 := by
      have := g1 (Y j); rw [yy, mul_one, sub_self] at this
      rw [real_inner_comm]; exact (mul_eq_zero.mp this).resolve_left γ0.ne'
    refine ⟨un j, ?_, a⟩
    have b : γ^2 * ‖e'‖^2 = γ^2 * 1 := by
      have h : ⟪γ • e', γ • e'⟫ = γ^2 := by
        rw [he', inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right, xx, yy, real_inner_comm (Y i) (Y j), γ2]; ring
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
      linarith
    have b := mul_left_cancel₀ (pow_pos γ0 2).ne' b
    have := norm_nonneg e'; nlinarith
  have Ox : Ortho (Y i) e := ⟨F.xx, F.ee, F.xe⟩
  have E := two_energy hY ij (coefs D.S D.m) (fun a b ab => by
      rw [hs_serD D.S D.m 15 B.m, tt a b]
      exact (B.ser _ (by have := sep a b ab; linarith) (ru a b)).le)
    (mshift D.bI (Y i) e 1) (mshift D.bJ (Y j) e' γ) (D.W nv c.pl) D.r B.rho ((D.I.c / D.S : ℝ) • e) ((D.J.c / D.S : ℝ) • (γ • e'))
    (by rw [real_inner_smul_left, ex, mul_zero]) (by rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm, O.hxe, mul_zero, mul_zero])
    (D.I.mu / D.S) (D.J.mu / D.S) (c.pl.map fun p => D.g p 0).sum
    (fun z hz => by
      have a := free_sound B.X2 S0 (by norm_num : (8160 : ℤ) ≤ 8160) i0 i1 a1 a2 (r := chord Y i z) (u := ⟪e, Y z⟫)
        (by have := sep i z hz.symm; linarith) (ru i z) (tt i z) (by norm_num)
        (by have := bessel Ox (un z); push_cast; linarith)
        (fun h => d.rule z hz (by push_cast at h; linarith))
      rw [mark_eval D.I.b0 D.I.b1 D.I.b2 D.bI (fun l _ => ⟨rfl, rfl, rfl⟩) Ox (un z), one_mul, one_pow, one_mul, real_inner_smul_left]
      refine a.le.trans_eq ?_
      rw [chord]; ring)
    (fun z hz => by
      have a := free_sound B.X2 S0 (by norm_num : (0 : ℤ) ≤ 8160) j0 j1 b1 b2 (r := chord Y j z) (u := γ * ⟪e', Y z⟫)
        (by have := sep j z hz.symm; linarith) (ru j z) (tt j z) (by norm_num)
        (by
          have := bessel O (un z)
          rw [mul_pow, γ2]
          push_cast
          have h0 := mul_le_mul_of_nonneg_left this T0.le
          have h1 := mul_le_mul_of_nonneg_right T1 ((sq_nonneg ⟪e', Y z⟫).trans this)
          linarith)
        (fun h => by push_cast at h; have := sep j z hz.symm; linarith)
      have z2 : ∀ k t, Zz D.J.b2 k t = 0 := fun k t => sum_eq_zero fun l hl => by rw [B.j2 l hl]; simp
      rw [mark_eval D.J.b0 D.J.b1 D.J.b2 D.bJ (fun l hl => ⟨rfl, rfl, by rw [Da.c, B.j2 l hl]; simp [Da.bJ]⟩) O (un z), real_inner_smul_left, real_inner_smul_left]
      refine a.le.trans_eq ?_
      rw [chord, z2]; ring)
    (fun z => planes_pos B nv c.pl (un z) hn M0 (fun p hp => (VV p hp).2.2.2.1) (fun p hp => below p hp z))
  have SQ := square_sum (D := D) F (un j) O he' γ2 nv c.pl hn (fun p _ => nx p) (fun p _ => ne' p) (fun p _ p' _ => nn p p')
  have P := pair_sound o pr prl rp e0 e1 ht m.u0 ul
  have C := constI_le o M0
  have J : (c.pl.map fun p => ((p.α : ℝ) + p.β * (p.S * ⟪Y i, Y j⟫ + p.A * ⟪e, Y j⟫ + p.B * ⟪f, Y j⟫) / 1000000 + p.γ * ⟪Y i, Y j⟫) / 1000000000).sum ≤
      (c.pl.map fun p => D.hJ p ⟪nv p, Y j⟫ ⟪Y i, Y j⟫).sum := by
    refine sum_map_le fun p hp => ?_
    obtain ⟨M, _, _, _, _, _, h⟩ := VV p hp
    have q1 : ⟪nv p, Y j⟫ ≤ 1 := by
      have := real_inner_le_norm (nv p) (Y j); rwa [hn p hp, un, one_mul] at this
    have q : ⟪nv p, Y j⟫ = 1 - (√(2 - 2 * ⟪nv p, Y j⟫))^2/2 := by rw [Real.sq_sqrt (by linarith)]; ring
    have Mq : (p.M : ℝ) * ⟪nv p, Y j⟫ = p.S * ⟪Y i, Y j⟫ + p.A * ⟪e, Y j⟫ + p.B * ⟪f, Y j⟫ := by rw [ev, mul_div_cancel₀ _ M.ne']
    obtain ⟨x0, x1⟩ := h _ (Real.sqrt_nonneg _) (by rw [← q]; exact Mq)
    have := plane_sound o (ok p hp) M q x0 x1 m.t0 m.t1
    rw [Mq] at this
    exact this.le
  rw [lower_sum] at J
  rw [const_split] at C
  have L := linOk_sound tot m
  have v := B.val
  have g2 : ⟪(D.I.c / D.S : ℝ) • e, Y j⟫ + ⟪(D.J.c / D.S : ℝ) • (γ • e'), Y i⟫ = D.I.c / D.S * ⟪e, Y j⟫ + D.J.c / D.S * (1 - ⟪Y i, Y j⟫^2) := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, g1, xx, real_inner_comm (Y i) (Y j)]; ring
  rw [g2, sub_eq_add_neg _ (∑ l ∈ Icc 1 15, D.r l * _), SQ] at E
  push_cast at L
  rw [show ‖Y i - Y j‖ = chord Y i j from rfl] at E
  generalize chord Y i j = r at *
  linarith

theorem no_data (h7 : S07) : NoData :=
  excl (base_sound base_ok) (by norm_num) (by norm_num) (by norm_num) (by norm_num) free_ia free_ib free_j1 free_j2 all_ok h7

end T21.Long
