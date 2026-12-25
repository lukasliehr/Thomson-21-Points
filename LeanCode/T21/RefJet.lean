import T21.RefKernel
import CAP.Interval.Ball
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The jets of `T21/RefKernel.lean` over the real numbers: value, gradient and Hessian in the ten parameters. They contain the
derivatives, and the balls contain their components. -/

namespace T21.Ref
open CAP CAP.Interval
noncomputable section

def realO : Ops ℝ := ⟨fun n => (n : ℝ), (· + ·), (· - ·), (· * ·), (·⁻¹), Real.sqrt⟩

/-- Ten parameters. -/
abbrev PN := Fin 10 → ℝ

/-- Value, gradient, Hessian. -/
structure R2 where
  v : ℝ
  g : PN
  h : Fin 10 → PN

/-- The linear form with the coefficients `x`. -/
def lin (x e : PN) : ℝ := ∑ k, x k * e k

theorem lin_comb (A B C D : ℝ) (x y z w e : PN) :
    lin (fun k => A * x k + B * y k + C * z k + D * w k) e = A * lin x e + B * lin y e + C * lin z e + D * lin w e := by
  simp only [lin, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## The operations -/

def rcst (c : ℝ) : R2 := ⟨c, fun _ => realO.nat 0, fun _ _ => realO.nat 0⟩
def rnat (n : ℕ) : R2 := rcst (realO.nat n)
/-- The parameter number `q`. -/
def par (p : PN) (q : ℕ) : ℝ := if h : q < 10 then p ⟨q, h⟩ else 0
def rvar (p : PN) (q : ℕ) : R2 := ⟨par p q, fun k => realO.nat (dl q k), fun _ _ => realO.nat 0⟩
def radd (u w : R2) : R2 := ⟨u.v + w.v, fun k => u.g k + w.g k, fun k l => u.h k l + w.h k l⟩
def rsub (u w : R2) : R2 := ⟨u.v - w.v, fun k => u.g k - w.g k, fun k l => u.h k l - w.h k l⟩
def rmul (u w : R2) : R2 := ⟨u.v * w.v, fun k => mul1 realO u.v w.v (u.g k) (w.g k),
  fun k l => mul2 realO u.v w.v (u.g k) (u.g l) (w.g k) (w.g l) (u.h k l) (w.h k l)⟩
def rinv (u : R2) : R2 := ⟨u.v⁻¹, fun k => inv1 realO (u.v⁻¹ * u.v⁻¹) (u.g k),
  fun k l => inv2 realO u.v⁻¹ (u.v⁻¹ * u.v⁻¹) (u.g k) (u.g l) (u.h k l)⟩
/-- `1 / (2 √x)`. -/
def rw1 (x : ℝ) : ℝ := (realO.nat 2 * Real.sqrt x)⁻¹
def rsqrt (u : R2) : R2 := ⟨Real.sqrt u.v, fun k => u.g k * rw1 u.v,
  fun k l => sqrt2J realO (rw1 u.v) (realO.nat 2 * (rw1 u.v * rw1 u.v)) (u.g k) (u.g l) (u.h k l)⟩

/-! ## Derivatives -/

/-- The jet contains the derivatives of its components of order at most one, along every curve. -/
structure Smooth (f : PN → R2) (p : PN) : Prop where
  cont : ContinuousAt (fun p => (f p).v) p
  symm : ∀ k l, (f p).h k l = (f p).h l k
  dv : ∀ (γ : ℝ → PN) (e : PN) (s : ℝ), γ s = p → (∀ k, HasDerivAt (fun t => γ t k) (e k) s) →
    HasDerivAt (fun t => (f (γ t)).v) (lin (f p).g e) s
  dg : ∀ (γ : ℝ → PN) (e : PN) (s : ℝ), γ s = p → (∀ k, HasDerivAt (fun t => γ t k) (e k) s) → ∀ k,
    HasDerivAt (fun t => (f (γ t)).g k) (lin ((f p).h k) e) s

variable {f g : PN → R2} {p : PN}

private theorem lin_zero (e : PN) : lin (fun _ => realO.nat 0) e = 0 := by simp [lin, realO]

theorem smooth_cst (c : ℝ) : Smooth (fun _ => rcst c) p where
  cont := continuousAt_const
  symm _ _ := rfl
  dv _ e s _ _ := (hasDerivAt_const s _).congr_deriv (lin_zero e).symm
  dg _ e s _ _ _ := (hasDerivAt_const s _).congr_deriv (lin_zero e).symm

theorem smooth_var (q : ℕ) : Smooth (fun p => rvar p q) p where
  cont := by
    by_cases h : q < 10
    · simp only [rvar, par, dif_pos h]; exact (continuous_apply _).continuousAt
    · simp only [rvar, par, dif_neg h]; exact continuousAt_const
  symm _ _ := rfl
  dv γ e s _ hd := by
    by_cases h : q < 10
    · simp only [rvar, par, dif_pos h]
      refine (hd ⟨q, h⟩).congr_deriv ?_
      rw [lin, Finset.sum_eq_single ⟨q, h⟩]
      · simp [dl, realO]
      · intro k _ hk
        have : Nat.beq q k = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun e => hk (Fin.ext e.symm)
        simp [dl, this, realO]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [rvar, par, dif_neg h]
      refine (hasDerivAt_const s _).congr_deriv ?_
      rw [lin, Finset.sum_eq_zero]
      intro k _
      have : Nat.beq q k = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; have := k.isLt; omega
      simp [dl, this, realO]
  dg _ e s _ _ _ := (hasDerivAt_const s _).congr_deriv (lin_zero e).symm

theorem Smooth.add (hf : Smooth f p) (hg : Smooth g p) : Smooth (fun p => radd (f p) (g p)) p where
  cont := hf.cont.add hg.cont
  symm k l := by simp only [radd, hf.symm k l, hg.symm k l]
  dv γ e s hp h := ((hf.dv γ e s hp h).fun_add (hg.dv γ e s hp h)).congr_deriv (by
    have := lin_comb 1 1 0 0 (f p).g (g p).g 0 0 e
    simp only [one_mul, zero_mul, add_zero] at this; exact this.symm)
  dg γ e s hp h k := ((hf.dg γ e s hp h k).fun_add (hg.dg γ e s hp h k)).congr_deriv (by
    have := lin_comb 1 1 0 0 ((f p).h k) ((g p).h k) 0 0 e
    simp only [one_mul, zero_mul, add_zero] at this; exact this.symm)

theorem Smooth.sub (hf : Smooth f p) (hg : Smooth g p) : Smooth (fun p => rsub (f p) (g p)) p where
  cont := hf.cont.sub hg.cont
  symm k l := by simp only [rsub, hf.symm k l, hg.symm k l]
  dv γ e s hp h := ((hf.dv γ e s hp h).fun_sub (hg.dv γ e s hp h)).congr_deriv (by
    have := lin_comb 1 (-1) 0 0 (f p).g (g p).g 0 0 e
    simp only [one_mul, zero_mul, add_zero, neg_one_mul, ← sub_eq_add_neg] at this; exact this.symm)
  dg γ e s hp h k := ((hf.dg γ e s hp h k).fun_sub (hg.dg γ e s hp h k)).congr_deriv (by
    have := lin_comb 1 (-1) 0 0 ((f p).h k) ((g p).h k) 0 0 e
    simp only [one_mul, zero_mul, add_zero, neg_one_mul, ← sub_eq_add_neg] at this; exact this.symm)

theorem Smooth.mul (hf : Smooth f p) (hg : Smooth g p) : Smooth (fun p => rmul (f p) (g p)) p where
  cont := hf.cont.mul hg.cont
  symm k l := by simp only [rmul, mul2, realO, hf.symm k l, hg.symm k l]; ring
  dv γ e s hp h := by
    have f0 := hf.dv γ e s hp h
    have g0 := hg.dv γ e s hp h
    subst hp
    refine (f0.fun_mul g0).congr_deriv ?_
    have : (rmul (f (γ s)) (g (γ s))).g = fun k => (g (γ s)).v * (f (γ s)).g k + (f (γ s)).v * (g (γ s)).g k + 0 * (0 : PN) k + 0 * (0 : PN) k := by
      funext k; simp only [rmul, mul1, realO, Pi.zero_apply]; ring
    rw [this, lin_comb]; ring
  dg γ e s hp h k := by
    have f0 := hf.dv γ e s hp h
    have g0 := hg.dv γ e s hp h
    have f1 := hf.dg γ e s hp h k
    have g1 := hg.dg γ e s hp h k
    subst hp
    refine ((f1.fun_mul g0).fun_add (f0.fun_mul g1)).congr_deriv ?_
    have : (rmul (f (γ s)) (g (γ s))).h k = fun l => (g (γ s)).v * (f (γ s)).h k l + (f (γ s)).g k * (g (γ s)).g l +
        (g (γ s)).g k * (f (γ s)).g l + (f (γ s)).v * (g (γ s)).h k l := by
      funext l; simp only [rmul, mul2, realO]; ring
    rw [this, lin_comb]; ring

theorem Smooth.inv (hf : Smooth f p) (h0 : (f p).v ≠ 0) : Smooth (fun p => rinv (f p)) p where
  cont := hf.cont.inv₀ h0
  symm k l := by simp only [rinv, inv2, realO, hf.symm k l]; ring
  dv γ e s hp h := by
    have f0 := hf.dv γ e s hp h
    subst hp
    refine (f0.fun_inv h0).congr_deriv ?_
    have : (rinv (f (γ s))).g = fun k => (-((f (γ s)).v⁻¹ * (f (γ s)).v⁻¹)) * (f (γ s)).g k + 0 * (0 : PN) k + 0 * (0 : PN) k + 0 * (0 : PN) k := by
      funext k; simp only [rinv, inv1, realO, Pi.zero_apply]; push_cast; ring
    rw [this, lin_comb]; field_simp; ring
  dg γ e s hp h k := by
    have f0 := hf.dv γ e s hp h
    have f1 := hf.dg γ e s hp h k
    subst hp
    have i1 := f0.fun_inv h0
    refine ((hasDerivAt_const s ((0 : ℕ) : ℝ)).fun_sub (f1.fun_mul (i1.fun_mul i1))).congr_deriv ?_
    have : (rinv (f (γ s))).h k = fun l => (2 * (f (γ s)).g k * ((f (γ s)).v⁻¹ * (f (γ s)).v⁻¹ * (f (γ s)).v⁻¹)) * (f (γ s)).g l +
        (-((f (γ s)).v⁻¹ * (f (γ s)).v⁻¹)) * (f (γ s)).h k l + 0 * (0 : PN) l + 0 * (0 : PN) l := by
      funext l; simp only [rinv, inv2, realO, Pi.zero_apply]; push_cast; ring
    rw [this, lin_comb]; field_simp; ring

theorem Smooth.sqrt (hf : Smooth f p) (h0 : 0 < (f p).v) : Smooth (fun p => rsqrt (f p)) p where
  cont := hf.cont.sqrt
  symm k l := by simp only [rsqrt, sqrt2J, realO, hf.symm k l]; ring
  dv γ e s hp h := by
    have f0 := hf.dv γ e s hp h
    subst hp
    have r0 : Real.sqrt (f (γ s)).v ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    refine (f0.sqrt h0.ne').congr_deriv ?_
    have : (rsqrt (f (γ s))).g = fun k => rw1 (f (γ s)).v * (f (γ s)).g k + 0 * (0 : PN) k + 0 * (0 : PN) k + 0 * (0 : PN) k := by
      funext k; simp only [rsqrt, Pi.zero_apply]; ring
    rw [this, lin_comb, rw1]; simp only [realO]; push_cast; field_simp; ring
  dg γ e s hp h k := by
    have f0 := hf.dv γ e s hp h
    have f1 := hf.dg γ e s hp h k
    subst hp
    have r0 : Real.sqrt (f (γ s)).v ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have i1 := f0.sqrt h0.ne'
    have i2 := (i1.const_mul ((2 : ℕ) : ℝ)).fun_inv (by simpa using r0)
    refine (f1.fun_mul i2).congr_deriv ?_
    have : (rsqrt (f (γ s))).h k = fun l => rw1 (f (γ s)).v * (f (γ s)).h k l +
        (-(2 * (rw1 (f (γ s)).v * rw1 (f (γ s)).v) * (f (γ s)).g k * rw1 (f (γ s)).v)) * (f (γ s)).g l + 0 * (0 : PN) l + 0 * (0 : PN) l := by
      funext l; simp only [rsqrt, sqrt2J, realO, Pi.zero_apply]; push_cast; ring
    rw [this, lin_comb, rw1]; simp only [realO]; push_cast; field_simp; ring

/-! ## Jets that do not depend on a parameter -/

/-- The derivatives in the direction `k` vanish. -/
def Free (k : Fin 10) (u : R2) : Prop := u.g k = 0 ∧ ∀ l, u.h k l = 0 ∧ u.h l k = 0
section
variable {k : Fin 10} {u w : R2}
theorem free_cst (c : ℝ) : Free k (rcst c) := by simp [Free, rcst, realO]
theorem free_var {q : ℕ} (h : q ≠ k) : Free k (rvar p q) := by
  have : Nat.beq q k = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
  simp [Free, rvar, realO, dl, this]
theorem Free.add (h : Free k u) (h' : Free k w) : Free k (radd u w) :=
  ⟨by simp [radd, h.1, h'.1], fun l => by simp [radd, (h.2 l).1, (h.2 l).2, (h'.2 l).1, (h'.2 l).2]⟩
theorem Free.sub (h : Free k u) (h' : Free k w) : Free k (rsub u w) :=
  ⟨by simp [rsub, h.1, h'.1], fun l => by simp [rsub, (h.2 l).1, (h.2 l).2, (h'.2 l).1, (h'.2 l).2]⟩
theorem Free.mul (h : Free k u) (h' : Free k w) : Free k (rmul u w) :=
  ⟨by simp [rmul, mul1, realO, h.1, h'.1], fun l => by simp [rmul, mul2, realO, h.1, h'.1, (h.2 l).1, (h.2 l).2, (h'.2 l).1, (h'.2 l).2]⟩
theorem Free.inv (h : Free k u) : Free k (rinv u) :=
  ⟨by simp [rinv, inv1, realO, h.1], fun l => by simp [rinv, inv2, realO, h.1, (h.2 l).1, (h.2 l).2]⟩
theorem Free.sqrt (h : Free k u) : Free k (rsqrt u) :=
  ⟨by simp [rsqrt, h.1], fun l => by simp [rsqrt, sqrt2J, realO, h.1, (h.2 l).1, (h.2 l).2]⟩
end

/-! ## Balls -/

theorem frcB_eq {β : Type} (x : Ball) (F : Ball → β) : frcB x F = F x := by
  obtain ⟨b, r, f⟩ := x
  cases f <;> rfl

theorem frcN_eq {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := by
  cases v <;> exact Eq.trans rfl rfl

theorem hforce_eq (u : HD Ball) : hforce u = u := by simp only [hforce, frcB_eq]

variable {q B : ℕ}

theorem fenc_nat (n : ℕ) : FEnc q B ((ballO q B).nat n) (n : ℝ) := by
  intro _
  have h := nat_sound q B n
  rw [← Nat.shiftLeft_eq] at h
  exact h

variable {k l : Fin 10}

/-- The balls contain the components of the jet that belong to `k` and `l`, and an accepted value implies that the jet contains the derivatives. -/
structure Has (q B : ℕ) (k l : Fin 10) (u : HD Ball) (f : PN → R2) (p : PN) : Prop where
  v : FEnc q B u.v (f p).v
  a : FEnc q B u.a ((f p).g k)
  b : FEnc q B u.b ((f p).g l)
  c : FEnc q B u.c ((f p).h k l)
  smooth : u.v.2.2 = true → Smooth f p

variable {u w : HD Ball}

theorem has_cst {c : Ball} {r : ℝ} (h : FEnc q B c r) : Has q B k l (hcst (ballO q B) c) (fun _ => rcst r) p :=
  have z := fenc_nat (q := q) (B := B) 0
  ⟨h, z, z, z, fun _ => smooth_cst r⟩

theorem has_nat (n : ℕ) : Has q B k l (hnat (ballO q B) n) (fun _ => rnat n) p := has_cst (fenc_nat n)

theorem has_var {c : Ball} (n : ℕ) (h : FEnc q B c (par p n)) :
    Has q B k l (hvar (ballO q B) c (dl n k) (dl n l)) (fun p => rvar p n) p :=
  ⟨h, fenc_nat _, fenc_nat _, fenc_nat 0, fun _ => smooth_var n⟩

theorem Has.add (h : Has q B k l u f p) (h' : Has q B k l w g p) :
    Has q B k l (hadd (ballO q B) u w) (fun p => radd (f p) (g p)) p :=
  ⟨fadd_sound h.v h'.v, fadd_sound h.a h'.a, fadd_sound h.b h'.b, fadd_sound h.c h'.c,
    fun t => (h.smooth (fadd_flag t).1).add (h'.smooth (fadd_flag t).2)⟩

theorem Has.sub (h : Has q B k l u f p) (h' : Has q B k l w g p) :
    Has q B k l (hsub (ballO q B) u w) (fun p => rsub (f p) (g p)) p :=
  ⟨fsub_sound h.v h'.v, fsub_sound h.a h'.a, fsub_sound h.b h'.b, fsub_sound h.c h'.c,
    fun t => (h.smooth (fsub_flag t).1).sub (h'.smooth (fsub_flag t).2)⟩

section
variable {x y xi yi xj yj xij yij : Ball} {r s ri si rj sj rij sij : ℝ}
theorem mul1_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (ki : FEnc q B yi si) :
    FEnc q B (mul1 (ballO q B) x y xi yi) (mul1 realO r s ri si) := fadd_sound (fmul_sound hi k) (fmul_sound h ki)
theorem mul2_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (hj : FEnc q B xj rj) (ki : FEnc q B yi si)
    (kj : FEnc q B yj sj) (hh : FEnc q B xij rij) (kk : FEnc q B yij sij) :
    FEnc q B (mul2 (ballO q B) x y xi xj yi yj xij yij) (mul2 realO r s ri rj si sj rij sij) :=
  fadd_sound (fadd_sound (fmul_sound hh k) (fadd_sound (fmul_sound hi kj) (fmul_sound hj ki))) (fmul_sound h kk)
theorem inv1_sound (h : FEnc q B y s) (hi : FEnc q B xi ri) : FEnc q B (inv1 (ballO q B) y xi) (inv1 realO s ri) :=
  fsub_sound (fenc_nat 0) (fmul_sound hi h)
theorem inv2_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (hj : FEnc q B xj rj) (hh : FEnc q B xij rij) :
    FEnc q B (inv2 (ballO q B) x y xi xj xij) (inv2 realO r s ri rj rij) :=
  fsub_sound (fmul_sound (fenc_nat 2) (fmul_sound (fmul_sound hi hj) (fmul_sound k h))) (fmul_sound hh k)
theorem sqrt2J_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (hj : FEnc q B xj rj) (hh : FEnc q B xij rij) :
    FEnc q B (sqrt2J (ballO q B) x y xi xj xij) (sqrt2J realO r s ri rj rij) :=
  fsub_sound (fmul_sound hh h) (fmul_sound k (fmul_sound hi (fmul_sound hj h)))
end

theorem Has.mul (h : Has q B k l u f p) (h' : Has q B k l w g p) :
    Has q B k l (hmul (ballO q B) u w) (fun p => rmul (f p) (g p)) p :=
  ⟨fmul_sound h.v h'.v, mul1_sound h.v h'.v h.a h'.a, mul1_sound h.v h'.v h.b h'.b,
    mul2_sound h.v h'.v h.a h.b h'.a h'.b h.c h'.c,
    fun t => (h.smooth (fmul_flag t).1).mul (h'.smooth (fmul_flag t).2)⟩

theorem Has.inv (h : Has q B k l u f p) : Has q B k l (hinv (ballO q B) u) (fun p => rinv (f p)) p :=
  let w := finv_sound h.v
  let s := fmul_sound w w
  ⟨w, inv1_sound s h.a, inv1_sound s h.b, inv2_sound w s h.a h.b h.c,
    fun t => (h.smooth (withFlag_ok t).2).inv (finv_ne_zero h.v t)⟩

theorem Has.sqrt (h : Has q B k l u f p) : Has q B k l (hsqrt (ballO q B) u) (fun p => rsqrt (f p)) p :=
  let two := fenc_nat (q := q) (B := B) 2
  let s : FEnc q B ((ballO q B).sqrt u.v) (Real.sqrt (f p).v) := fsqrt_sound h.v
  let w := finv_sound (fmul_sound two s)
  let z := fmul_sound two (fmul_sound w w)
  ⟨s, fmul_sound h.a w, fmul_sound h.b w, sqrt2J_sound w z h.a h.b h.c,
    fun t => (h.smooth (withFlag_ok t).2).sqrt (fsqrt_pos h.v t)⟩

theorem Has.force (h : Has q B k l u f p) : Has q B k l (hforce u) f p := (hforce_eq u).symm ▸ h

/-! ## Points, inner products and terms of the energy -/

/-- The coordinate with the code `c`. -/
def rx (p : PN) (c : ℕ) : R2 :=
  (fun u => cond (Nat.beq (c % 2) 1) (rsub (rnat 0) u) u) (cond (Nat.ble 2 (c / 2)) (rvar p (c / 2 - 2)) (rnat (c / 2)))
def rz (p : PN) (i m : ℕ) : R2 := rx p (crd i m)
def rrad (p : PN) (i : ℕ) : R2 :=
  rinv (rsqrt (radd (radd (rmul (rz p i 0) (rz p i 0)) (rmul (rz p i 1) (rz p i 1))) (rmul (rz p i 2) (rz p i 2))))
def rdot (p : PN) (i j : ℕ) : R2 := rmul (rmul (rrad p i) (rrad p j))
  (radd (radd (rmul (rz p i 0) (rz p j 0)) (rmul (rz p i 1) (rz p j 1))) (rmul (rz p i 2) (rz p j 2)))
def rterm (p : PN) (i j : ℕ) : R2 := rinv (rsqrt (rsub (rnat 2) (rmul (rnat 2) (rdot p i j))))

/-- The balls `e` contain the parameters. -/
def EnvRel (q B : ℕ) (e : List Ball) (p : PN) : Prop := ∀ n, FEnc q B (pick e n) (par p n)

variable {e : List Ball}

theorem has_x (he : EnvRel q B e p) (c : ℕ) : Has q B k l (bx (ballO q B) e k l c) (fun p => rx p c) p := by
  simp only [bx, frcN_eq, hforce_eq]
  have h : Has q B k l (cond (Nat.ble 2 (Nat.div c 2)) (hvar (ballO q B) (pick e (Nat.sub (Nat.div c 2) 2))
      (dl (Nat.sub (Nat.div c 2) 2) k) (dl (Nat.sub (Nat.div c 2) 2) l)) (hnat (ballO q B) (Nat.div c 2)))
      (fun p => cond (Nat.ble 2 (c / 2)) (rvar p (c / 2 - 2)) (rnat (c / 2))) p := by
    change Has q B k l (cond (Nat.ble 2 (c / 2)) _ _) _ p
    cases Nat.ble 2 (c / 2)
    · exact has_nat _
    · exact has_var _ (he _)
  unfold rx
  change Has q B k l (cond (Nat.beq (c % 2) 1) _ _) _ p
  cases Nat.beq (c % 2) 1
  · exact h
  · exact (has_nat 0).sub h

theorem has_z (he : EnvRel q B e p) (i m : ℕ) : Has q B k l (bz (ballO q B) e k l i m) (fun p => rz p i m) p := by
  rw [bz, frcN_eq]; exact has_x he _

theorem has_rad (he : EnvRel q B e p) (i : ℕ) : Has q B k l (brad (ballO q B) e k l i) (fun p => rrad p i) p :=
  have z := has_z he i
  ((((((z 0).mul (z 0)).force.add ((z 1).mul (z 1)).force).force.add ((z 2).mul (z 2)).force).force.sqrt).force.inv).force

theorem has_dot (he : EnvRel q B e p) (i j : ℕ) : Has q B k l (bdot (ballO q B) e k l i j) (fun p => rdot p i j) p :=
  have z := has_z he
  (((has_rad he i).mul (has_rad he j)).force.mul
    ((((z i 0).mul (z j 0)).force.add ((z i 1).mul (z j 1)).force).force.add ((z i 2).mul (z j 2)).force).force).force

theorem has_term (he : EnvRel q B e p) (i j : ℕ) : Has q B k l (bterm (ballO q B) e k l i j) (fun p => rterm p i j) p :=
  ((has_nat 2).sub ((has_nat 2).mul (has_dot he i j)).force).force.sqrt.force.inv.force

/-- The codes of a point show its parameters. -/
theorem msk_ok : ∀ (i : Fin 21) (k : Fin 10) (m : Fin 3), (msk i).testBit k = false → Nat.ble 2 (crd i m / 2) = true →
    crd i m / 2 - 2 ≠ k.val := by decide +kernel

theorem free_z {i : ℕ} (hi : i < 21) (h : (msk i).testBit k = false) {m : ℕ} (hm : m < 3) : Free k (rz p i m) := by
  have c := msk_ok ⟨i, hi⟩ k ⟨m, hm⟩ h
  simp only at c
  unfold rz rx
  have t : Free k (cond (Nat.ble 2 (crd i m / 2)) (rvar p (crd i m / 2 - 2)) (rnat (crd i m / 2))) := by
    revert c
    cases Nat.ble 2 (crd i m / 2)
    · exact fun _ => free_cst _
    · exact fun c => free_var (c rfl)
  cases Nat.beq (crd i m % 2) 1
  · exact t
  · exact (free_cst _).sub t

theorem free_term {i j : ℕ} (hi : i < 21) (hj : j < 21) (h : ((msk i).lor (msk j)).testBit k = false) : Free k (rterm p i j) := by
  have h' : ((msk i) ||| (msk j)).testBit k = false := h
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at h'
  have a (m) (hm : m < 3) := free_z (p := p) hi h'.1 hm
  have b (m) (hm : m < 3) := free_z (p := p) hj h'.2 hm
  have r {i : ℕ} (a : ∀ m, m < 3 → Free k (rz p i m)) : Free k (rrad p i) :=
    ((((a 0 (by norm_num)).mul (a 0 (by norm_num))).add ((a 1 (by norm_num)).mul (a 1 (by norm_num)))).add
      ((a 2 (by norm_num)).mul (a 2 (by norm_num)))).sqrt.inv
  exact ((free_cst _).sub ((free_cst _).mul (((r a).mul (r b)).mul
    ((((a 0 (by norm_num)).mul (b 0 (by norm_num))).add ((a 1 (by norm_num)).mul (b 1 (by norm_num)))).add
      ((a 2 (by norm_num)).mul (b 2 (by norm_num))))))).sqrt.inv

/-! ## Sums over the pairs -/

/-- The sum over the pairs `i < j < n`. -/
def psum (n : ℕ) (t : ℕ → ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, t i j

theorem bsum_sound {F : ℕ → ℕ → Bool} {t : ℕ → ℕ → Ball} {r : ℕ → ℕ → ℝ} (n : ℕ) (h : ∀ i j, i < j → j < n → FEnc q B (t i j) (r i j))
    (h0 : ∀ i j, i < j → j < n → F i j = false → r i j = 0) : FEnc q B (bsum (ballO q B) F t n) (psum n r) := by
  induction n with
  | zero =>
    have z := fenc_nat (q := q) (B := B) 0
    rw [Nat.cast_zero] at z
    exact z
  | succ n ih =>
    have ih := ih (fun i j a b => h i j a (b.trans (Nat.lt_succ_self n))) (fun i j a b => h0 i j a (b.trans (Nat.lt_succ_self n)))
    rw [psum, Finset.sum_range_succ]
    change FEnc q B (Nat.rec (motive := fun _ => Ball) (bsum (ballO q B) F t n)
      (fun i s => cond (F i n) (frcB ((ballO q B).add s (t i n)) fun b => b) s) n) _
    have key : ∀ m ≤ n, FEnc q B (Nat.rec (motive := fun _ => Ball) (bsum (ballO q B) F t n)
        (fun i s => cond (F i n) (frcB ((ballO q B).add s (t i n)) fun b => b) s) m)
        (psum n r + ∑ i ∈ Finset.range m, r i n) := by
      intro m
      induction m with
      | zero => intro _; simpa using ih
      | succ m im =>
        intro hm
        have im := im (Nat.le_of_succ_le hm)
        rw [Finset.sum_range_succ, ← add_assoc]
        change FEnc q B (cond (F m n) (frcB ((ballO q B).add _ (t m n)) fun b => b) _) _
        cases hF : F m n
        · rw [h0 m n hm (Nat.lt_succ_self n) hF, add_zero]; exact im
        · rw [cond_true, frcB_eq]
          exact fadd_sound im (h m n hm (Nat.lt_succ_self n))
    exact key n le_rfl

/-- The energy with gradient and Hessian. -/
def E (p : PN) : R2 :=
  ⟨psum 21 fun i j => (rterm p i j).v, fun k => psum 21 fun i j => (rterm p i j).g k, fun k l => psum 21 fun i j => (rterm p i j).h k l⟩

theorem eV_sound (he : EnvRel q B e p) : FEnc q B (eV (ballO q B) e) (E p).v :=
  bsum_sound 21 (fun i j _ _ => (has_term (k := 0) (l := 0) he i j).v) (fun _ _ _ _ h => Bool.noConfusion h)

theorem eG_sound (he : EnvRel q B e p) (k : Fin 10) : FEnc q B (eG (ballO q B) e k) ((E p).g k) := by
  refine bsum_sound 21 (fun i j _ _ => (has_term (k := k) (l := k) he i j).a) fun i j hij hj h => ?_
  have h' : ((msk i).lor (msk j)).testBit k = false := by
    unfold meets at h; rwa [Bool.and_self] at h
  exact (free_term (hij.trans hj) hj h').1

theorem eH_sound (he : EnvRel q B e p) (k l : Fin 10) : FEnc q B (eH (ballO q B) e k l) ((E p).h k l) := by
  refine bsum_sound 21 (fun i j _ _ => (has_term (k := k) (l := l) he i j).c) fun i j hij hj h => ?_
  unfold meets at h
  rcases Bool.and_eq_false_iff.mp h with h | h
  · exact ((free_term (hij.trans hj) hj h).2 l).1
  · exact ((free_term (hij.trans hj) hj h).2 k).2

theorem smooth_E (h : ∀ i j, i < j → j < 21 → Smooth (fun p => rterm p i j) p) : Smooth E p where
  cont := by
    change ContinuousAt (fun p => ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range j, (rterm p i j).v) p
    refine tendsto_finsetSum _ fun j hj => tendsto_finsetSum _ fun i hi => ?_
    exact (h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).cont
  symm k l := Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi =>
    (h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).symm k l
  dv γ e s hp hd := by
    refine (HasDerivAt.fun_sum fun j hj => HasDerivAt.fun_sum fun i hi =>
      (h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).dv γ e s hp hd).congr_deriv ?_
    simp only [lin, E, psum, Finset.sum_mul]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  dg γ e s hp hd k := by
    refine (HasDerivAt.fun_sum fun j hj => HasDerivAt.fun_sum fun i hi =>
      (h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).dg γ e s hp hd k).congr_deriv ?_
    simp only [lin, E, psum, Finset.sum_mul]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]

/-! ## Tests -/

theorem ltQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : ltQ q B x n d = true) (hx : FEnc q B x r) :
    r < n / d := by
  rw [ltQ, Bool.and_eq_true] at h
  have hx := hx h.1
  have h2 : d * (x.1 + x.2.1) < d * B + n * 2 ^ q := by
    have := h.2; rw [Nat.blt_eq] at this; rw [← Nat.shiftLeft_eq]; exact this
  have h3 : (d : ℝ) * (x.1 + x.2.1) < d * B + n * 2 ^ q := by exact_mod_cast h2
  unfold Enc at hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hd'.le
  rw [lt_div_iff₀ hd']
  refine lt_of_mul_lt_mul_right ?_ hp.le
  linarith only [this, h3]

theorem gtQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : gtQ q B x n d = true) (hx : FEnc q B x r) :
    (n : ℝ) / d < r := by
  rw [gtQ, Bool.and_eq_true] at h
  have hx := hx h.1
  have h2 : d * B + n * 2 ^ q + d * x.2.1 < d * x.1 := by
    have := h.2; rw [Nat.blt_eq] at this; rw [← Nat.shiftLeft_eq]; exact this
  have h3 : (d : ℝ) * B + n * 2 ^ q + d * x.2.1 < d * x.1 := by exact_mod_cast h2
  unfold Enc at hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hd'.le
  rw [div_lt_iff₀ hd']
  refine lt_of_mul_lt_mul_right ?_ hp.le
  linarith only [this, h3]

theorem negB_sound {x : Ball} {r : ℝ} (hx : FEnc q B x r) : FEnc q B (negB B x) (-r) := by
  have z : FEnc q B (Nat.add B 0, 0, true) (0 : ℝ) := by
    have h := fenc_nat (q := q) (B := B) 0
    rw [Nat.cast_zero] at h
    have e : (ballO q B).nat 0 = (Nat.add B 0, 0, true) :=
      congrArg (fun k => ((Nat.add B k, 0, true) : Ball)) (Nat.zero_shiftLeft q)
    exact e ▸ h
  have h := fsub_sound z hx
  rwa [zero_sub] at h

theorem absQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : absQ q B x n d = true) (hx : FEnc q B x r) :
    |r| < n / d := by
  rw [absQ, Bool.and_eq_true] at h
  have h1 := ltQ_sound hd h.1 hx
  have h2 := ltQ_sound hd h.2 (negB_sound hx)
  exact abs_lt.mpr ⟨by linarith only [h2], h1⟩

theorem ivQ_sound {x : Ball} {r : ℝ} {m w d : ℕ} (hd : 0 < d) (c : ivQ q B x m w d = true) (hx : FEnc q B x r) :
    (m : ℝ) / d - 100 < r ∧ r < (m + w) / d - 100 := by
  have s : FEnc q B (fadd B (Nat.add B (Nat.shiftLeft 100 q), 0, true) x) (((100 : ℕ) : ℝ) + r) :=
    fadd_sound (fenc_nat (q := q) (B := B) 100) hx
  rw [ivQ, Bool.and_eq_true] at c
  have h1 := gtQ_sound hd c.1 s
  have h2 := ltQ_sound hd c.2 s
  rw [Nat.add_eq] at h2
  push_cast at h1 h2
  constructor <;> linarith

theorem all1_sound {n : ℕ} {f : ℕ → Bool} (h : all1 n f = true) {k : ℕ} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (all1 n f && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    exacts [ih h'.1 hk, h'.2]

theorem pairsAll_sound {n : ℕ} {f : ℕ → ℕ → Bool} (h : pairsAll n f = true) {i j : ℕ} (hij : i < j) (hj : j < n) :
    f i j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (pairsAll n f && Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i n) n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h'.1 hj
    · have key : ∀ m, Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i j) m = true → ∀ i < m, f i j = true := by
        intro m
        induction m with
        | zero => intro _ i hi; omega
        | succ m im =>
          intro hm i hi
          have hm' : (Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i j) m && f m j) = true := hm
          rw [Bool.and_eq_true] at hm'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact im hm'.1 i hi
          · exact hm'.2
      exact key j h'.2 i hij

end
end T21.Ref
