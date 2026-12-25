import T21.ZonalRotation

noncomputable section
namespace T21.Zonal
open Finset

theorem Q_cont {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (w : ℝ) :
    ∀ k, Continuous (fun t => Q k (u t) (v t) w)
  | 0 => continuous_const
  | 1 => continuous_const.sub (hu.mul hv)
  | k+2 => ((continuous_const.mul (continuous_const.sub (hu.mul hv))).mul
    (Q_cont hu hv w (k+1))).sub (((continuous_const.sub (hu.pow 2)).mul
      (continuous_const.sub (hv.pow 2))).mul (Q_cont hu hv w k))

theorem D_cont {n k : ℕ} (h : k ≤ n) : Continuous (D n k) :=
  continuous_iff_continuousAt.mpr fun x => (D_deriv h x).continuousAt

theorem S_cont {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (w : ℝ) {n : ℕ} :
    ∀ k, k ≤ n → Continuous (fun t => S n k (u t) (v t) w)
  | 0, h => ((D_cont h).comp hu).mul ((D_cont h).comp hv)
  | k+1, h => (S_cont hu hv w k (Nat.le_of_succ_le h)).add
      (((continuous_const.mul ((D_cont h).comp hu)).mul ((D_cont h).comp hv)).mul
        (Q_cont hu hv w (k+1)))

theorem Q_pole (w : ℝ) : ∀ k, Q (k+1) 1 w w = 0
  | 0 => by simp [Q]
  | _+1 => by simp [Q_step]

theorem S_pole (n : ℕ) (w : ℝ) : ∀ k, S n k 1 w w = P n w
  | 0 => (congrArg (· * P n w) (P_one n)).trans (one_mul _)
  | k+1 => by rw [S, Q_pole, mul_zero, add_zero, S_pole n w k]

def meridian (w d t : ℝ) : ℝ := w*t + d*Real.sqrt (1-t^2)

theorem meridian_cont (w d : ℝ) : Continuous (meridian w d) :=
  (continuous_const.mul continuous_id').add
    (continuous_const.mul ((continuous_const.sub (continuous_id'.pow 2)).sqrt))

theorem meridian_deriv (w d : ℝ) {x : ℝ} (h : 0 < 1-x^2) :
    HasDerivAt (meridian w d) ((1-x^2)⁻¹ * (w-x * meridian w d x)) x :=
  let hx := hasDerivAt_id' x
  let hr := (((hasDerivAt_const x (1:ℝ)).sub (hx.pow 2)).sqrt h.ne')
  ((hx.const_mul w).add (hr.const_mul d)).congr_deriv
    ((eq_inv_mul_iff_mul_eq₀ h.ne').mpr (by
      have hs := Real.sqrt_pos.mpr h
      simp only [Pi.sub_apply, Pi.pow_apply, meridian, Nat.cast_ofNat]
      field_simp
      linear_combination 2 * d * x * Real.sq_sqrt h.le))

theorem S_meridian_deriv (n : ℕ) (w d : ℝ) {x : ℝ} (h : 0 < 1-x^2) :
    HasDerivAt (fun t => S n n t (meridian w d t) w) 0 x :=
  let hu : HasDerivAt (fun t => t) ((1-x^2)⁻¹ * (1-x^2)) x :=
    (hasDerivAt_id' x).congr_deriv (inv_mul_cancel₀ h.ne').symm
  (S_deriv hu (meridian_deriv w d h) n le_rfl).congr_deriv
    (by simp [flux, D_hi (Nat.lt_succ_self n)])

theorem rad_pos {x : ℝ} (h : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1-x^2 :=
  (mul_pos (sub_pos.mpr h.2) (neg_lt_iff_pos_add.mp h.1)).trans_eq
    (by ring)

theorem S_open (n : ℕ) (v w : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    S n n u v w = P n w :=
  let d := (v-w*u) / Real.sqrt (1-u^2)
  let h1 : meridian w d 1 = w := by simp [meridian]
  let h0 : meridian w d u = v := by
    rw [meridian, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (rad_pos hu)).ne', add_sub_cancel]
  let g := fun t => S n n t (meridian w d t) w
  let hc : Continuous g := S_cont continuous_id' (meridian_cont w d) w n le_rfl
  let ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hu.2 hc.continuousOn
    (fun t ht => S_meridian_deriv n w d (rad_pos ⟨hu.1.trans ht.1, ht.2⟩))
  let hn : g u = g 1 :=
    (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hu.2).ne')).symm
  (show S n n u v w = g u from congrArg (fun z => S n n u z w) h0.symm).trans
    (hn.trans ((congrArg (fun z => S n n 1 z w) h1).trans (S_pole n w n)))

/-- Legendre addition formula including the closed endpoints. -/
theorem addition (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (v w : ℝ) :
    S n n u v w = P n w :=
  let ho : Set.EqOn (fun t => S n n t v w) (fun _ => P n w) (Set.Ioo (-1 : ℝ) 1) :=
    fun _ h => S_open n v w h
  let he := ho.closure (S_cont continuous_id' continuous_const w n le_rfl) continuous_const
  he ((closure_Ioo (show (-1 : ℝ) ≠ 1 by norm_num)).symm ▸ hu)

end T21.Zonal
