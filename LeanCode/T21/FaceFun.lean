import T21.FaceSide
import T21.TwoRadial

/-! # The functions of one variable and the products -/
noncomputable section
namespace T21.Face
open Real CaseGeometry

/-! ### Piecewise linear functions -/
open Classical in
def plf (L : List K.Nd) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  if h : ∃ i, i + 1 < L.length ∧ t ∈ Set.Icc (pt L i) (pt L (i+1)) then
    lerp (pos (pt L (Nat.find h)) (pt L (Nat.find h + 1)) t) (v (Nat.find h)) (v (Nat.find h + 1)) else 0

theorem pt_mono {L : List K.Nd} (A : Axis L) {i j : ℕ} (h : i ≤ j) (hj : j < L.length) : pt L i ≤ pt L j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (pt_lt A hj).le

theorem pos_left {a b : ℝ} : pos a b a = 0 := by simp [pos]
theorem pos_right {a b : ℝ} (h : a < b) : pos a b b = 1 := div_self (sub_ne_zero.mpr h.ne')
theorem lerp_zero (a b : ℝ) : lerp 0 a b = a := by simp [lerp]
theorem lerp_one (a b : ℝ) : lerp 1 a b = b := by simp [lerp]

theorem plf_eq {L : List K.Nd} (A : Axis L) (v : ℕ → ℝ) {i : ℕ} (hi : i + 1 < L.length) {t : ℝ}
    (ht : t ∈ Set.Icc (pt L i) (pt L (i+1))) : plf L v t = lerp (pos (pt L i) (pt L (i+1)) t) (v i) (v (i+1)) := by
  classical
  have h : ∃ i, i + 1 < L.length ∧ t ∈ Set.Icc (pt L i) (pt L (i+1)) := ⟨i, hi, ht⟩
  rw [plf, dif_pos h]
  have s := Nat.find_spec h
  have m : Nat.find h ≤ i := Nat.find_min' h ⟨hi, ht⟩
  generalize Nat.find h = n at *
  rcases m.eq_or_lt with rfl | m
  · rfl
  · have l1 := pt_mono A (i := n + 1) (j := i) m (by omega)
    have e : t = pt L i := le_antisymm (s.2.2.trans l1) ht.1
    have e' : pt L (n+1) = pt L i := le_antisymm l1 (e ▸ s.2.2)
    have : n + 1 = i := by
      rcases Nat.lt_or_ge (n+1) i with g | g
      · have := (pt_lt A (i := n+1) (by omega)).trans_le (pt_mono A (i := n+1+1) (j := i) g (by omega)); linarith
      · omega
    subst this
    rw [e, pos_left, pos_right (pt_lt A s.1), lerp_zero, lerp_one]

theorem cell_exists {L : List K.Nd} {n : ℕ} (hn : n + 1 < L.length) {t : ℝ} (h0 : pt L 0 ≤ t) (h1 : t ≤ pt L (n+1)) :
    ∃ i ≤ n, t ∈ Set.Icc (pt L i) (pt L (i+1)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, h0, h1⟩
  | succ n ih =>
    rcases le_total t (pt L (n+1)) with h | h
    · obtain ⟨i, hi, e⟩ := ih (by omega) h; exact ⟨i, by omega, e⟩
    · exact ⟨n+1, le_rfl, h, h1⟩

theorem One.pl {L : List K.Nd} (A : Axis L) (v : ℕ → ℝ) {i : ℕ} (hi : i + 1 < L.length) : One L i (plf L v) v 0 := fun t ht => by
  rw [plf_eq A v hi ht]; linarith

/-- A piecewise linear function times `α + β t`. -/
theorem One.pl_mul {L : List K.Nd} (A : Axis L) (v : ℕ → ℝ) (α β : ℝ) {i : ℕ} (hi : i + 1 < L.length) :
    One L i (fun t => plf L v t * (α + β * t)) (fun a => v a * (α + β * pt L a))
      (2 * β * (v (i+1) - v i) / (pt L (i+1) - pt L i)) := fun t ht => by
  show _ ≤ plf L v t * (α + β * t)
  rw [plf_eq A v hi ht]
  have w := sub_pos.mpr (pt_lt A hi)
  refine le_of_eq ?_
  unfold lerp pos bump
  field_simp
  ring

/-! ### The inverse chord -/
theorem inv_curved {a b : ℝ} (hab : a < b) (hb : b < 1) {q : ℝ} (hq : 0 < q) (h : q ^ 2 ≤ (2 - 2 * b) ^ 5) :
    Curved (fun t => (√(2 - 2 * t))⁻¹) a b (3 / q) := by
  have p : ∀ t ∈ Set.Icc a b, 0 < 2 - 2 * t := fun t ht => by linarith [ht.2]
  refine curved_of_deriv hab (f1 := fun t => (√(2 - 2 * t))⁻¹ ^ 3) (f2 := fun t => 3 * (√(2 - 2 * t))⁻¹ ^ 5) (fun t ht => ?_) (fun t ht => ?_)
    fun t ht => ?_
  · have d : HasDerivAt (fun t : ℝ => 2 - 2 * t) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
    have s := sqrt_pos.mpr (p t ht)
    refine ((d.sqrt (p t ht).ne').inv s.ne').congr_deriv ?_
    field_simp
  · have d : HasDerivAt (fun t : ℝ => 2 - 2 * t) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
    have s := sqrt_pos.mpr (p t ht)
    refine (((d.sqrt (p t ht).ne').inv s.ne').pow 3).congr_deriv ?_
    simp only [Pi.inv_apply]
    push_cast
    generalize √(2 - 2 * t) = S at *
    field_simp
  · have s := sqrt_pos.mpr (p t ht)
    have e : √(2 - 2 * t) ^ 2 = 2 - 2 * t := sq_sqrt (p t ht).le
    have k : q ≤ √(2 - 2 * t) ^ 5 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc q ^ 2 ≤ (2 - 2 * b) ^ 5 := h
        _ ≤ (2 - 2 * t) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith [ht.2]) 5
        _ = (√(2 - 2 * t) ^ 2) ^ 5 := by rw [e]
        _ = _ := by ring
    show 3 * (√(2 - 2 * t))⁻¹ ^ 5 ≤ 3 / q
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hq k

/-! ### Legendre polynomials -/
theorem leg_curved (l : ℕ) {a b m : ℝ} (hab : a < b) (h : ∀ t ∈ Set.Icc a b, -m ≤ Zonal.D l 2 t) :
    Curved (fun t => -Zonal.P l t) a b m := by
  refine curved_of_deriv hab (fun t _ => (Two.D_deriv_all l 0 t).neg) (fun t _ => (Two.D_deriv_all l 1 t).neg) fun t ht => ?_
  have := h t ht; linarith

/-! ### Products of functions of different variables -/
/-- Interpolation of `α + β t`. -/
theorem lerp_lin {a b : ℝ} (h : a < b) (α β t : ℝ) : lerp (pos a b t) (α + β * a) (α + β * b) = α + β * t := by
  have := pos_point h t
  unfold lerp at *
  linear_combination β * this

theorem Tri.mul12 {L1 L2 L3 : List K.Nd} (A1 : Axis L1) (A2 : Axis L2) (v : ℕ → ℝ) (α β : ℝ) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) :
    Tri L1 L2 L3 i j k (fun x y _ => plf L1 v x * (α + β * y)) (fun a b _ => v a * (α + β * pt L2 b)) 0 0 0 := fun x hx y hy z _ => by
  show _ ≤ plf L1 v x * (α + β * y)
  rw [plf_eq A1 v hi hx, ← lerp_lin (pt_lt A2 hj) α β y]
  refine le_of_eq ?_
  simp only [lerp3, lerp]; ring

theorem Tri.swap {L1 L2 L3 : List K.Nd} {i j k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {V : ℕ → ℕ → ℕ → ℝ} {A B C : ℝ}
    (h : Tri L1 L2 L3 i j k f V A B C) : Tri L2 L1 L3 j i k (fun y x z => f x y z) (fun b a c => V a b c) B A C :=
  fun y hy x hx z hz => by have := h x hx y hy z hz; rw [lerp3_swap12] at this; linarith
theorem Tri.rot {L1 L2 L3 : List K.Nd} {i j k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {V : ℕ → ℕ → ℕ → ℝ} {A B C : ℝ}
    (h : Tri L3 L1 L2 k i j f V C A B) : Tri L1 L2 L3 i j k (fun x y z => f z x y) (fun a b c => V c a b) A B C :=
  fun x hx y hy z hz => by
    have := h z hz x hx y hy
    rw [lerp3_rot]; linarith
end T21.Face
#print axioms T21.Face.plf_eq
#print axioms T21.Face.One.pl_mul
#print axioms T21.Face.inv_curved
#print axioms T21.Face.leg_curved
#print axioms T21.Face.Tri.mul12
#print axioms T21.Face.Tri.rot
