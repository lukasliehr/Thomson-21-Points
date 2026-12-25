import T21.RefPoint
import T21.RefCheck
import T21.RefPosD
import T21.RefStatement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.Chebyshev

/-! Existence, uniqueness and enclosure of the critical point of the reference family, from the checks of
`T21/RefCheck.lean`. The energy is strongly convex on the box of `Critical`, and its gradient at the stored centre is tiny. -/

namespace T21.Ref
open Set Filter CAP CAP.Interval
open scoped Topology
set_option exponentiation.threshold 1000
noncomputable section

/-! ## The boxes -/

/-- The centre of the box of `Critical`. -/
def bc : PN := fun k => (![690824, 623170, 973874, -621340, 976558, 983694, 1004496, 527675, -73094, -69308] : Fin 10 → ℝ) k / 10 ^ 6
def InQ (p : PN) : Prop := ∀ k, |p k - bc k| ≤ 1 / 10 ^ 6

theorem inQ_iff {p : PN} : InQ p ↔ p ∈ Icc (fun k => bc k - 1 / 10 ^ 6) (fun k => bc k + 1 / 10 ^ 6) := by
  rw [mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun k => ?_
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem pick_around (r : ℕ) (l : List ℕ) (n : ℕ) (h : n < l.length) : pick (around r l) n = (l.getD n 0, r, true) := by
  induction l generalizing n with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons c l ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ h)

theorem pick_none (r : ℕ) (l : List ℕ) (n : ℕ) (h : l.length ≤ n) : (pick (around r l) n).2.2 = false := by
  induction l generalizing n with
  | nil => rfl
  | cons c l ih =>
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ n => exact ih n (Nat.le_of_succ_le_succ h)

theorem env_rel {r : ℕ} {l : List ℕ} {p : PN} (hl : l.length = 10)
    (h : ∀ k : Fin 10, |p k * 2 ^ pr - ((l.getD k 0 : ℝ) - bi)| ≤ r) : EnvRel pr bi (around r l) p := by
  intro n
  by_cases hn : n < 10
  · rw [pick_around r l n (hl ▸ hn), par, dif_pos hn]
    exact fun _ => h ⟨n, hn⟩
  · intro t
    rw [pick_none r l n (by omega)] at t
    exact Bool.noConfusion t

theorem wide_num (k : Fin 10) : |bc k * 2 ^ pr - ((wides.getD k 0 : ℝ) - bi)| ≤ 1 := by
  rw [abs_le]
  fin_cases k <;> constructor <;> norm_num [wides, bc, pr, bi]

theorem wide_rel {p : PN} (h : InQ p) : EnvRel pr bi envWide p := by
  refine env_rel rfl fun k => ?_
  have h1 := wide_num k
  have h2 := h k
  have e : p k * 2 ^ pr - ((wides.getD k 0 : ℝ) - bi) = (p k - bc k) * 2 ^ pr + (bc k * 2 ^ pr - ((wides.getD k 0 : ℝ) - bi)) := by ring
  have hp : (0 : ℝ) < 2 ^ pr := by positivity
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hp]
  refine (add_le_add (mul_le_mul_of_nonneg_right h2 hp.le) h1).trans ?_
  norm_num [pr]

/-! ## The bounds on the box -/

private theorem flag_eq : flagCheck = pairsAll 21 (fun i j => (bterm ops envWide 0 0 i j).v.2.2) := rfl
private theorem flag_ij {i j : ℕ} (hij : i < j) (hj : j < 21) : (bterm ops envWide 0 0 i j).v.2.2 = true :=
  pairsAll_sound (flag_eq.symm.trans flag_ok) hij hj

theorem smooth_box {p : PN} (h : InQ p) : Smooth E p := smooth_E fun i j hij hj => by
  have t : Has pr bi 0 0 (bterm ops envWide 0 0 i j) (fun p => rterm p i j) p := has_term (k := 0) (l := 0) (wide_rel h) i j
  exact t.smooth (flag_ij hij hj)

/-- The entries of the Hessian. -/
theorem hess_iv {p : PN} (h : InQ p) (k l : Fin 10) :
    (lo k l : ℝ) / 1000000 - 100 < (E p).h k l ∧ (E p).h k l < (lo k l + wd k l) / 1000000 - 100 := by
  wlog hkl : k ≤ l generalizing k l
  · have := this l k (le_of_not_ge hkl)
    rwa [(smooth_box h).symm k l, lo_symm k l, wd_symm k l]
  have c := all1_sound (hess_ok l) (Nat.lt_succ_of_le hkl)
  exact_mod_cast ivQ_sound (by norm_num) c (eH_sound (wide_rel h) k l)

/-- A symmetric interval matrix is positive definite if the midpoint minus the row sums of the radii has a factorization. -/
theorem posdef_cert {n : ℕ} (H m w : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (c mu : ℝ)
    (hH : ∀ k l, |c * H k l - m k l| ≤ w k l) (ws : ∀ k l, w k l = w l k) (d0 : ∀ j, 0 ≤ d j)
    (eq : ∀ k l, m k l = (if k = l then (∑ j, w k j) + mu else 0) + ∑ j, d j * L j k * L j l) (x : Fin n → ℝ) :
    mu * ∑ k, x k ^ 2 ≤ c * ∑ k, (∑ l, H k l * x l) * x k := by
  have t (k l) : m k l * (x k * x l) - w k l * ((x k ^ 2 + x l ^ 2) / 2) ≤ c * H k l * (x l * x k) := by
    have h1 : |(c * H k l - m k l) * (x k * x l)| ≤ w k l * ((x k ^ 2 + x l ^ 2) / 2) := by
      rw [abs_mul]
      have a : |x k * x l| ≤ (x k ^ 2 + x l ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x k + x l), sq_nonneg (x k - x l)]
      exact mul_le_mul (hH k l) a (abs_nonneg _) ((abs_nonneg _).trans (hH k l))
    have h2 := (abs_le.mp h1).1
    nlinarith
  have s1 : ∑ k, ∑ l, (m k l * (x k * x l) - w k l * ((x k ^ 2 + x l ^ 2) / 2)) ≤ c * ∑ k, (∑ l, H k l * x l) * x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (t k l).trans (le_of_eq (by ring))
  refine le_trans ?_ s1
  have r1 : ∑ k, ∑ l, w k l * ((x k ^ 2 + x l ^ 2) / 2) = ∑ k, (∑ l, w k l) * x k ^ 2 := by
    have a : ∑ k, ∑ l, w k l * x l ^ 2 = ∑ k, ∑ l, w k l * x k ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [ws]
    have b : ∑ k, ∑ l, w k l * ((x k ^ 2 + x l ^ 2) / 2) = 1 / 2 * (∑ k, ∑ l, w k l * x k ^ 2) + 1 / 2 * ∑ k, ∑ l, w k l * x l ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [b, a]
    simp only [Finset.sum_mul]
    ring
  have r2 : ∑ k, ∑ l, m k l * (x k * x l) = ∑ k, ((∑ j, w k j) + mu) * x k ^ 2 + ∑ j, d j * (∑ k, L j k * x k) ^ 2 := by
    have a (k l) : m k l * (x k * x l) = (if k = l then ((∑ j, w k j) + mu) * x k ^ 2 else 0) + ∑ j, d j * (L j k * x k) * (L j l * x l) := by
      rw [eq, add_mul, Finset.sum_mul]
      congr 1
      · split_ifs with h
        · subst h; ring
        · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    simp only [a, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by simp
    · have b (k) : ∑ l, ∑ j, d j * (L j k * x k) * (L j l * x l) = ∑ j, d j * (L j k * x k) * ∑ l, L j l * x l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      simp only [b]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  simp only [Finset.sum_sub_distrib]
  rw [r1, r2]
  have r3 : 0 ≤ ∑ j, d j * (∑ k, L j k * x k) ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (d0 j) (sq_nonneg _)
  have r4 : ∑ k, ((∑ j, w k j) + mu) * x k ^ 2 = (∑ k, (∑ l, w k l) * x k ^ 2) + mu * ∑ k, x k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [r4]
  linarith

/-- The gradient, its product with a direction, and the derivative of the gradient. -/
def gr (p : PN) : PN := (E p).g
def slope (p e : PN) : ℝ := ∑ k, gr p k * e k
def hess (p e : PN) : PN := fun k => ∑ l, (E p).h k l * e l
def nsq (e : PN) : ℝ := ∑ k, e k ^ 2

/-- The second derivative is at least 1/100 in every direction. -/
theorem convex_bound {p : PN} (h : InQ p) (e : PN) : 1 / 100 * nsq e ≤ ∑ k, hess p e k * e k := by
  have q := posdef_cert (E p).h (fun k l => (midQ k l : ℝ)) (fun k l => (wd k l : ℝ)) (fun j => (posD j : ℝ)) (fun j k => (posL j k : ℝ))
    2000000 20000 (fun k l => by
      obtain ⟨h1, h2⟩ := hess_iv h k l
      rw [midQ, abs_le]
      push_cast
      constructor <;> linarith)
    (fun k l => by rw [wd_symm]) (fun j => by exact_mod_cast posD_nonneg j)
    (fun k l => by rw [pos_eq k l]; split_ifs <;> push_cast <;> rfl) e
  change _ ≤ 2000000 * ∑ k, hess p e k * e k at q
  change 1 / 100 * ∑ k, e k ^ 2 ≤ _
  linarith

theorem curve {p : PN} (w : InQ p) (γ : ℝ → PN) (e : PN) (s : ℝ) (h : γ s = p) (hd : ∀ k, HasDerivAt (fun t => γ t k) (e k) s) :
    HasDerivAt (fun t => (E (γ t)).v) (slope p e) s ∧ ∀ k, HasDerivAt (fun t => gr (γ t) k) (hess p e k) s :=
  ⟨(smooth_box w).dv γ e s h hd, (smooth_box w).dg γ e s h hd⟩

theorem mono_ray {f : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : MonotoneOn f (Icc (0:ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨d, hd, _⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Icc] at hx
    obtain ⟨d, hd, _⟩ := h x (Ioo_subset_Icc_self hx)
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    obtain ⟨d, hd, h0⟩ := h x (Ioo_subset_Icc_self hx)
    rw [hd.deriv]; exact h0

theorem ray_estimate (f g H : ℝ → ℝ) (L : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (H t) t)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, L ≤ H t) : f 0 + g 0 + L/2 ≤ f 1 ∧ L ≤ g 1 - g 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have m : MonotoneOn (fun t => g t-t*L) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨H t-L, ?_, sub_nonneg.mpr (hL t ht)⟩
    exact ((hg t ht).fun_sub ((hasDerivAt_id' t).mul_const L)).congr_deriv (by ring)
  have b (t) (ht : t ∈ Icc (0:ℝ) 1) : g 0+t*L ≤ g t := by
    have e := m h0 ht ht.1
    change g 0-0*L ≤ g t-t*L at e
    linarith
  have n : MonotoneOn (fun t => f t-t*g 0-t^2*(L/2)) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨g t-g 0-t*L, ?_, by linarith [b t ht]⟩
    apply (HasDerivAt.fun_sub ((hf t ht).fun_sub ((hasDerivAt_id' t).mul_const (g 0))) (((hasDerivAt_id' t).pow 2).mul_const (L/2))).congr_deriv
    norm_num <;> ring
  have e := n h0 h1 zero_le_one
  change f 0-0*g 0-0^2*(L/2) ≤ f 1-1*g 0-1^2*(L/2) at e
  constructor <;> linarith [b 1 h1]

theorem estimates {p r : PN} (h : InQ p) (k : InQ r) :
    (E p).v + slope p (r - p) + 1 / 200 * nsq (r - p) ≤ (E r).v ∧ 1 / 100 * nsq (r - p) ≤ slope r (r - p) - slope p (r - p) := by
  have q (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : InQ (fun k => p k + u * (r - p) k) := by
    intro i
    have h1 := abs_le.mp (h i)
    have k1 := abs_le.mp (k i)
    show |p i + u * (r i - p i) - _| ≤ _
    rw [abs_le]
    constructor <;> nlinarith [hu.1, hu.2]
  have line (c d u : ℝ) : HasDerivAt (fun u => c + u * d) d u :=
    (((hasDerivAt_id' u).mul_const d).const_add c).congr_deriv (one_mul d)
  have D (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :=
    curve (q u hu) (fun u k => p k + u * (r - p) k) (r - p) u rfl fun k => line _ _ _
  have t := ray_estimate (fun u => (E fun k => p k + u * (r - p) k).v)
    (fun u => slope (fun k => p k + u * (r - p) k) (r - p)) _ (1 / 100 * nsq (r - p))
    (fun u hu => (D u hu).1)
    (fun u hu => HasDerivAt.fun_sum fun i _ => ((D u hu).2 i).mul_const ((r - p) i))
    (fun u hu => convex_bound (q u hu) _)
  have e0 : (fun k => p k + 0 * (r - p) k) = p := by funext k; simp
  have e1 : (fun k => p k + 1 * (r - p) k) = r := by funext k; simp
  simp only [e0, e1] at t
  exact ⟨by linarith [t.1], t.2⟩

private theorem deriv_k {p : PN} (h : InQ p) (k : Fin 10) :
    HasDerivAt (fun t => F (Function.update p k t)) (gr p k) (p k) := by
  simp only [F_eqE]
  refine ((curve h (fun t => Function.update p k t) (Pi.single k 1) (p k) (Function.update_eq_self k p) fun j => ?_).1).congr_deriv ?_
  · by_cases e : j = k
    · subst e
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id' _
    · simp only [Function.update_of_ne e, Pi.single_eq_of_ne e]
      exact hasDerivAt_const _ _
  · rw [slope, Finset.sum_eq_single k (fun j _ e => by rw [Pi.single_eq_of_ne e, mul_zero]) (fun e => absurd (Finset.mem_univ k) e),
      Pi.single_eq_same, mul_one]

/-- The critical points are the zeros of the gradient. -/
theorem critical_iff {p : PN} : Critical p ↔ InQ p ∧ ∀ k, gr p k = 0 :=
  ⟨fun h => ⟨h.1, fun k => (deriv_k h.1 k).unique (h.2 k)⟩, fun h => ⟨h.1, fun k => h.2 k ▸ deriv_k h.1 k⟩⟩

theorem nsq_zero {e : PN} (h : nsq e ≤ 0) : e = 0 := by
  funext k
  have := (Finset.single_le_sum (fun i _ => sq_nonneg (e i)) (Finset.mem_univ k)).trans h
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))

theorem slope_zero {p : PN} (h : ∀ k, gr p k = 0) (e : PN) : slope p e = 0 :=
  Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem critical_unique {p q : PN} (h : Critical p) (k : Critical q) : q = p := by
  obtain ⟨h1, h2⟩ := critical_iff.mp h
  obtain ⟨k1, k2⟩ := critical_iff.mp k
  have e := (estimates h1 k1).2
  rw [slope_zero h2, slope_zero k2] at e
  exact sub_eq_zero.mp (nsq_zero (by linarith))

/-! ## The centre -/

/-- The stored centre. -/
def ctr : PN := fun k => ((seeds.getD k 0 : ℝ) - bi) / 2 ^ pr

theorem ctr_margin : (∀ k, bc k - 1 / 10 ^ 6 + 1 / 10 ^ 7 < ctr k) ∧ ∀ k, ctr k + 1 / 10 ^ 7 < bc k + 1 / 10 ^ 6 := by
  constructor <;> intro k <;> fin_cases k <;> norm_num [ctr, seeds, bc, pr, bi]

theorem seed_rel {r : ℕ} {p : PN} (h : ∀ k, |p k - ctr k| * 2 ^ pr ≤ r) : EnvRel pr bi (around r seeds) p := by
  refine env_rel rfl fun k => ?_
  have e : p k * 2 ^ pr - ((seeds.getD k 0 : ℝ) - bi) = (p k - ctr k) * 2 ^ pr := by
    rw [ctr, sub_mul, div_mul_cancel₀ _ (by positivity)]
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ pr)]
  exact h k

/-- `2 ^ (-359)`. -/
def ep : ℝ := 1 / 2 ^ 359

theorem mid_slope (k : Fin 10) : |gr ctr k| < 1 / 2 ^ 370 := by
  have c := all1_sound mid_ok k.isLt
  have H := absQ_sound (by norm_num) c (eG_sound (seed_rel (p := ctr) (r := 0) fun k => by simp) k)
  refine H.trans_eq ?_
  norm_num

private theorem slope_abs {p : PN} {M : ℝ} (h : ∀ k, |gr p k| ≤ M) (e : PN) : |slope p e| ≤ M * ∑ k, |e k| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h k) (abs_nonneg _)

theorem exists_near : ∃ p : PN, Critical p ∧ ∀ k, |p k - ctr k| ≤ ep := by
  obtain ⟨m1, m2⟩ := ctr_margin
  have epl : ep < 1 / 10 ^ 7 := by norm_num [ep]
  have hs : InQ ctr := inQ_iff.mpr ⟨fun k => by linarith [m1 k], fun k => by linarith [m2 k]⟩
  have cont : ContinuousOn (fun p : PN => (E p).v) (Icc (fun k => bc k - 1 / 10 ^ 6) (fun k => bc k + 1 / 10 ^ 6)) :=
    fun p hp => (smooth_box (inQ_iff.mpr hp)).cont.continuousWithinAt
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨ctr, inQ_iff.mp hs⟩ cont
  have low : (E p).v ≤ (E ctr).v := isMinOn_iff.mp hmin ctr (inQ_iff.mp hs)
  have e := (estimates hs (inQ_iff.mpr hp)).1
  have close : ∀ k, |p k - ctr k| ≤ ep := by
    have a1 := slope_abs (fun k => (mid_slope k).le) (p - ctr)
    have a2 := neg_abs_le (slope ctr (p - ctr))
    have a3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => |(p - ctr) k|)
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at a3
    change _ ≤ ((10 : ℕ) : ℝ) * nsq (p - ctr) at a3
    have a4 (k : Fin 10) : |(p - ctr) k| ≤ ∑ k, |(p - ctr) k| :=
      Finset.single_le_sum (f := fun k => |(p - ctr) k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
    generalize ∑ k, |(p - ctr) k| = S at *
    have t : S ≤ ep := by
      by_contra! hn
      have eps : (0:ℝ) < 1 / 2 ^ 370 := by positivity
      have e6 : ep = 2048 * (1 / 2 ^ 370) := by norm_num [ep]
      rw [e6] at hn
      generalize (1 / 2 ^ 370 : ℝ) = g at *
      have h0 : 0 < S := by linarith
      push_cast at a3
      nlinarith only [mul_pos h0 (sub_pos.mpr hn), mul_pos h0 eps, a1, a2, a3, e, low]
    exact fun k => (a4 k).trans t
  refine ⟨p, critical_iff.mpr ⟨inQ_iff.mpr hp, fun k => ?_⟩, close⟩
  have lm : IsLocalMin (fun t => F (Function.update p k t)) (p k) := by
    have c := abs_le.mp (close k)
    have n : ∀ᶠ t in 𝓝 (p k), t ∈ Icc (bc k - 1 / 10 ^ 6) (bc k + 1 / 10 ^ 6) :=
      Icc_mem_nhds (by linarith [c.1, m1 k]) (by linarith [c.2, m2 k])
    refine n.mono fun t ht => ?_
    simp only [F_eqE]
    have : (E p).v ≤ (E (Function.update p k t)).v := by
      refine isMinOn_iff.mp hmin _ ⟨fun j => ?_, fun j => ?_⟩
      · by_cases h : j = k
        · subst h; rw [Function.update_self]; exact ht.1
        · rw [Function.update_of_ne h]; exact hp.1 j
      · by_cases h : j = k
        · subst h; rw [Function.update_self]; exact ht.2
        · rw [Function.update_of_ne h]; exact hp.2 j
    simpa only [Function.update_eq_self] using this
  exact lm.hasDerivAt_eq_zero (deriv_k (inQ_iff.mpr hp) k)

theorem exists_critical : ∃ p, Critical p := exists_near.imp fun _ h => h.1

/-! ## Digits -/

/-- The small box contains the critical point. -/
theorem near_env {p : PN} (h : Critical p) : EnvRel pr bi envNear p := by
  obtain ⟨r, h', close⟩ := exists_near
  obtain rfl := critical_unique h' h
  refine seed_rel fun k => (mul_le_mul_of_nonneg_right (close k) (by positivity)).trans ?_
  norm_num [ep, pr]

private theorem ten_pos : 0 < ten := by decide +kernel
private theorem ten_eq : (ten : ℝ) = 10 ^ 100 := by norm_num [ten]

private theorem up {x : Ball} {r l : ℝ} {n : ℕ} (hx : FEnc pr bi x r) (c1 : gtQ pr bi x n ten = true)
    (c2 : ltQ pr bi x (n + 1) ten = true) (e : l = n / 10 ^ 100) : l < r ∧ r < l + 1 / 10 ^ 100 := by
  have h1 := gtQ_sound ten_pos c1 hx
  have h2 := ltQ_sound ten_pos c2 hx
  subst e
  rw [ten_eq] at h1 h2
  push_cast at h2
  exact ⟨h1, h2.trans_eq (by ring)⟩

private theorem dn {x : Ball} {r l : ℝ} {n : ℕ} (hx : FEnc pr bi x r) (c1 : gtQ pr bi (negB bi x) n ten = true)
    (c2 : ltQ pr bi (negB bi x) (n + 1) ten = true) (e : l = -(n + 1) / 10 ^ 100) : l < r ∧ r < l + 1 / 10 ^ 100 := by
  obtain ⟨h1, h2⟩ := up (negB_sound hx) c1 c2 rfl
  subst e
  constructor
  · rw [neg_div, add_div]; linarith
  · rw [neg_div, add_div]; linarith

/-- The digits of the critical point and of its energy. -/
theorem digits {p : PN} (h : Critical p) : (∀ k, p0 k < p k ∧ p k < p0 k + 1 / 10 ^ 100) ∧ e0 < F p ∧ F p < e0 + 1 / 10 ^ 100 := by
  have N := near_env h
  have c := digit_ok
  have c' := energy_ok
  have H := eV_sound N
  rw [← F_eqE] at H
  simp only [energyCheck, Bool.and_eq_true] at c'
  refine ⟨?_, up H c'.1 c'.2 (by norm_num [e0])⟩
  simp only [digitCheck, Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩ := c
  intro k
  fin_cases k
  · exact up (N 0) d0.1 d0.2 (by norm_num [p0])
  · exact up (N 1) d1.1 d1.2 (by norm_num [p0])
  · exact up (N 2) d2.1 d2.2 (by norm_num [p0])
  · exact dn (N 3) d3.1 d3.2 (by norm_num [p0])
  · exact up (N 4) d4.1 d4.2 (by norm_num [p0])
  · exact up (N 5) d5.1 d5.2 (by norm_num [p0])
  · exact up (N 6) d6.1 d6.2 (by norm_num [p0])
  · exact up (N 7) d7.1 d7.2 (by norm_num [p0])
  · exact dn (N 8) d8.1 d8.2 (by norm_num [p0])
  · exact dn (N 9) d9.1 d9.2 (by norm_num [p0])

end
end T21.Ref
