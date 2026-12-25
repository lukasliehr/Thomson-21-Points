import T21.TwoBound
import T21.Stationary

/-! Lower bound for the energy with three marked points in the plane `⟪n, x⟫ = H`. The shifts are
functions of the height and of the azimuth about `n`. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace ComplexConjugate

/-- `(1 - z²)^(k/2) cos (k φ)` as a polynomial in `z` and `X = √(1 - z²) cos φ`. -/
def Az : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, X => X
  | k+2, z, X => 2*X*Az (k+1) z X - (1-z^2)*Az k z X

theorem Az_re (c : ℂ) {z X : ℝ} (hr : c.re = X) (hn : c.normSq = 1 - z^2) : ∀ k, Az k z X = (c^k).re
  | 0 => by simp [Az]
  | 1 => by simp [Az, hr]
  | k+2 => by
      rw [Az, Az_re c hr hn (k+1), Az_re c hr hn k, pow_step, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, hr, hn]

theorem wt_pos {n k : ℕ} (h : k ≤ n) : 0 < wt n k := by
  unfold wt; split_ifs
  · exact zero_lt_one
  · refine mul_pos two_pos (prod_pos fun j hj => inv_pos.mpr (μ_pos ?_))
    have := mem_range.mp hj; omega

/-- The shift of degree `l` of a mark with the azimuth `e`, `|e| = 1`. -/
def wv (l : ℕ) (g : ℕ → ℝ) (e : ℂ) : Feat l :=
  WithLp.toLp 2 fun q => g q.1 / √(wt l q.1) * part q.2 (e^(q.1 : ℕ))

theorem conj_pow_re (a b : ℂ) (k : ℕ) :
    ((conj a * b)^k).re = (a^k).re * (b^k).re + (a^k).im * (b^k).im := by
  rw [mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

theorem wv_inner (l : ℕ) (g : ℕ → ℝ) (e f : ℂ) :
    ⟪wv l g e, wv l g f⟫ = ∑ k ∈ range (l+1), g k^2 / wt l k * ((conj e * f)^k).re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  have p := wt_pos (Nat.lt_succ_iff.mp j.2)
  have s := Real.mul_self_sqrt p.le
  have s0 := (Real.sqrt_pos.mpr p).ne'
  rw [Fin.sum_univ_two, conj_pow_re]
  simp only [wv, part, if_true, if_neg (by decide : ¬(1 : Fin 2) = 0), RCLike.inner_apply, conj_trivial]
  nth_rewrite 5 [← s]
  field_simp

theorem wv_feat (l : ℕ) (g : ℕ → ℝ) (e : ℂ) (y : V) :
    ⟪wv l g e, feat l y⟫ = ∑ k ∈ range (l+1), g k * (D l k (y 2) * ((conj e * az y)^k).re) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  have s0 := (Real.sqrt_pos.mpr (wt_pos (Nat.lt_succ_iff.mp j.2))).ne'
  rw [Fin.sum_univ_two, conj_pow_re]
  simp only [wv, feat, part, if_true, if_neg (by decide : ¬(1 : Fin 2) = 0), RCLike.inner_apply, conj_trivial]
  field_simp

/-- The shift at one free point. -/
def Sg (N : ℕ) (g : ℕ → ℕ → ℝ) (z X : ℝ) : ℝ :=
  ∑ l ∈ Icc 1 N, ∑ k ∈ range (l+1), g l k * (D l k z * Az k z X)

/-- The function of one free point, `u` and `z` are its products with the mark and with `n`. -/
def markTerm (N : ℕ) (g : ℕ → ℕ → ℝ) (lam H s u z r : ℝ) : ℝ :=
  r⁻¹ + lam * ((z - H*u) * r⁻¹^3) + Sg N g z ((u - H*z) / s)

/-- The cost of the shifts, `x j` are the cosines of the azimuth differences. -/
def costN (N : ℕ) (g : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ l ∈ Icc 1 N, ρ l * ∑ k ∈ range (l+1), g l k^2 / wt l k * (3 + 2 * ∑ j, Az k 0 (x j))

theorem three_sum (e : Fin 3 → ℂ) (he : ∀ j, (e j).normSq = 1) (k : ℕ) :
    ∑ i, ∑ j, ((conj (e i) * e j)^k).re = 3 + 2 * ∑ j, ((conj (e j) * e (j+1))^k).re := by
  have d : ∀ j, (e j^k).re * (e j^k).re + (e j^k).im * (e j^k).im = 1 := fun j => by
    rw [← Complex.normSq_apply, map_pow, he, one_pow]
  simp only [conj_pow_re, Fin.sum_univ_three]
  have d0 := d 0; have d1 := d 1; have d2 := d 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  linear_combination d0 + d1 + d2

theorem cube_pair {r u H : ℝ} (h : r^2 = 2 - 2*u) : r⁻¹^3 * (H - u*H) = H / 2 * r⁻¹ := by
  by_cases r0 : r = 0
  · simp [r0]
  · field_simp; linear_combination (-H) * h

theorem normal_axis {Y : Config} (hY : minimizes Y) (a : Fin 3 → Label) (inj : Function.Injective a)
    {H s : ℝ} (s0 : 0 < s) (hs2 : s^2 = 1 - H^2) (ha : ∀ j, Y (a j) 2 = H)
    (N : ℕ) (p : ℕ → ℝ) (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹)
    (g : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ k, g l k = 0)) (lam : ℝ) :
    18 / 2 * (18 * p 0 - ∑ l ∈ range (N+1), p l) - 1 / 2 * costN N g ρ (fun j => (⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) +
      (1 + lam * H) * ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ +
      ∑ z ∈ (univ.map ⟨a, inj⟩)ᶜ, ∑ j, markTerm N g lam H s ⟪Y (a j), Y z⟫ (Y z 2) ‖Y (a j) - Y z‖ ≤ energy Y ∧
      ∀ k, 0 ≤ 3 + 2 * ∑ j, Az k 0 ((⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) := by
  have hy := hY.1.2
  set m : Finset Label := univ.map ⟨a, inj⟩ with hm
  have summ : ∀ f : Label → ℝ, ∑ i ∈ m, f i = ∑ j, f (a j) := fun f => by rw [hm, sum_map]; rfl
  let e : Fin 3 → ℂ := fun j => ((s⁻¹ : ℝ) : ℂ) * az (Y (a j))
  have e1 : ∀ j, (e j).normSq = 1 := fun j => by
    simp only [e]
    rw [Complex.normSq_mul, Complex.normSq_ofReal, az_norm (hy _), ha, ← hs2]; field_simp
  have ey : ∀ j (y : V), ‖y‖ = 1 → ∀ k, ((conj (e j) * az y)^k).re = Az k (y 2) ((⟪Y (a j), y⟫ - H * y 2) / s) := by
    intro j y h k
    refine (Az_re _ ?_ ?_ k).symm
    · have := az_hr (Y (a j)) y
      rw [ha] at this
      simp only [e]
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, this]; field_simp
    · rw [Complex.normSq_mul, Complex.normSq_conj, e1, az_norm h, one_mul]
  have ee : ∀ i j k, ((conj (e i) * e j)^k).re = Az k 0 ((⟪Y (a i), Y (a j)⟫ - H^2) / s^2) := by
    intro i j k
    refine (Az_re _ ?_ ?_ k).symm
    · have := az_hr (Y (a i)) (Y (a j))
      rw [ha, ha] at this
      have h2 : conj (e i) * e j = ((s⁻¹ * s⁻¹ : ℝ) : ℂ) * (conj (az (Y (a i))) * az (Y (a j))) := by
        simp only [e]; rw [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [h2, Complex.re_ofReal_mul, this]; field_simp
    · rw [Complex.normSq_mul, Complex.normSq_conj, e1, e1]; norm_num
  refine ⟨?_, fun k => ?_⟩
  swap
  · simp only [← ee]
    rw [← three_sum e e1 k]
    simp only [conj_pow_re]
    have : ∑ i, ∑ j, ((e i^k).re * (e j^k).re + (e i^k).im * (e j^k).im) = (∑ i, (e i^k).re)^2 + (∑ i, (e i^k).im)^2 := by
      simp only [sq, sum_mul_sum, sum_add_distrib]
    rw [this]; positivity
  let W : ∀ l, Feat l := fun l => ∑ j, wv l (g l) (e j)
  have nW : ∀ l, ‖W l‖^2 = ∑ k ∈ range (l+1), g l k^2 / wt l k *
      (3 + 2 * ∑ j, Az k 0 ((⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2)) := by
    intro l
    rw [← real_inner_self_eq_norm_sq]
    simp only [W, sum_inner, inner_sum, wv_inner]
    rw [show (∑ i, ∑ j, ∑ k ∈ range (l+1), g l k^2 / wt l k * ((conj (e j) * e i)^k).re) =
        ∑ k ∈ range (l+1), ∑ i, ∑ j, g l k^2 / wt l k * ((conj (e j) * e i)^k).re from by
      rw [sum_comm]
      refine (sum_congr rfl fun i _ => sum_comm).trans ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [← mul_sum]
    rw [sum_comm, three_sum e e1 k]
    simp only [ee]
  have cd : mᶜ.card = 18 := by rw [card_compl, hm, card_map]; rfl
  have E := free_energy hy mᶜ N p W (fun l => ρ l * ‖W l‖^2)
    (by
      intro l hl
      rcases (hρ l hl).2 with h | h
      · exact pays_of (hρ l hl).1 h _
      · have z : W l = 0 := by
          simp only [W]
          refine sum_eq_zero fun j _ => ?_
          ext q; simp [wv, h]
        simp only [z]; simpa using pays_zero (n := l) (hρ l hl).1)
    (fun _ _ => 0) (fun i j hij => by simpa using hp i j hij)
  have S := energy_split Y m
  have st := stationary_of_minimizes hY
  have F : ∑ j, ((∑ z ∈ mᶜ, (‖Y (a j) - Y z‖⁻¹)^3 * (Y z 2 - H * ⟪Y (a j), Y z⟫)) +
      H / 2 * ∑ i, ‖Y (a j) - Y (a i)‖⁻¹) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have f := stationary_projection st (a j) (EuclideanSpace.single 2 (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, ha] at f
    rw [← sum_add_sum_compl m, summ] at f
    simp only [ha] at f
    rw [add_comm, mul_sum]
    rw [sum_congr rfl fun i _ => cube_pair (H := H) (show ‖Y (a j) - Y (a i)‖^2 = 2 - 2*⟪Y (a j), Y (a i)⟫ by
      rw [norm_sub_sq_real, hy, hy]; ring)] at f
    rw [← f]
    congr 1
    exact sum_congr rfl fun z _ => by ring
  have M : ∑ i ∈ m, ∑ j ∈ m, ‖Y i - Y j‖⁻¹ = 2 * ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ := by
    simp only [summ, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, sub_self, norm_zero, inv_zero]
    rw [norm_sub_rev (Y (a 1)) (Y (a 0)), norm_sub_rev (Y (a 2)) (Y (a 1)), norm_sub_rev (Y (a 0)) (Y (a 2))]; ring
  have M' : ∑ j, ∑ i, ‖Y (a j) - Y (a i)‖⁻¹ = 2 * ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ := by
    rw [← M]; simp only [summ]
  have T : ∑ z ∈ mᶜ, ∑ j, markTerm N g lam H s ⟪Y (a j), Y z⟫ (Y z 2) ‖Y (a j) - Y z‖ =
      (∑ z ∈ mᶜ, ∑ i ∈ m, ‖Y i - Y z‖⁻¹) + lam * (∑ j, ∑ z ∈ mᶜ, (‖Y (a j) - Y z‖⁻¹)^3 * (Y z 2 - H * ⟪Y (a j), Y z⟫)) +
      ∑ z ∈ mᶜ, ∑ l ∈ Icc 1 N, ⟪W l, feat l (Y z)⟫ := by
    rw [sum_comm (s := univ) (t := mᶜ), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [summ, mul_sum, ← sum_add_distrib]
    simp only [W, sum_inner, wv_feat, ey _ _ (hy z)]
    rw [sum_comm (s := Icc 1 N), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [markTerm, Sg]; ring
  rw [sum_add_distrib, ← mul_sum, M'] at F
  rw [T, costN]
  rw [M] at S
  rw [cd] at E
  simp only [nW, sum_const_zero, add_zero] at E
  push_cast at E
  have F' := congrArg (lam * ·) F
  simp only [mul_zero] at F'
  linarith

/-- The bound for an arbitrary direction `n`. -/
theorem normal_energy {Y : Config} (hY : minimizes Y) {n : V} (hn : ‖n‖ = 1) (a : Fin 3 → Label)
    (inj : Function.Injective a) {H s : ℝ} (s0 : 0 < s) (hs2 : s^2 = 1 - H^2) (ha : ∀ j, ⟪n, Y (a j)⟫ = H)
    (N : ℕ) (p : ℕ → ℝ) (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹)
    (g : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ k, g l k = 0)) (lam : ℝ) :
    18 / 2 * (18 * p 0 - ∑ l ∈ range (N+1), p l) - 1 / 2 * costN N g ρ (fun j => (⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) +
      (1 + lam * H) * ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ +
      ∑ z ∈ (univ.map ⟨a, inj⟩)ᶜ, ∑ j, markTerm N g lam H s ⟪Y (a j), Y z⟫ ⟪n, Y z⟫ ‖Y (a j) - Y z‖ ≤ energy Y ∧
      ∀ k, 0 ≤ 3 + 2 * ∑ j, Az k 0 ((⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) := by
  let k : V := EuclideanSpace.single 2 (1 : ℝ)
  have hk : ‖k‖ = 1 := by simp [k]
  let R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (n - k))ᗮ.reflection
  have Rn : R n = k := Submodule.reflection_sub (hn.trans hk.symm)
  have ax : ∀ y : V, (R y) 2 = ⟪n, y⟫ := fun y => by
    rw [← R.inner_map_map n y, Rn]; simp [k, EuclideanSpace.inner_single_left]
  have ii : ∀ x y : V, ⟪R x, R y⟫ = ⟪x, y⟫ := R.inner_map_map
  have nn : ∀ x y : V, ‖R x - R y‖ = ‖x - y‖ := fun x y => by rw [← map_sub, R.norm_map]
  have en : energy (R ∘ Y) = energy Y := by
    rw [energy_eq_pairs, energy_eq_pairs]; simp only [Function.comp_apply, nn]
  have hZ : minimizes (R ∘ Y) := ⟨⟨R.injective.comp hY.1.1, fun i => by simp [hY.1.2 i]⟩, fun Z hz => by
    rw [en]; exact hY.2 Z hz⟩
  have := normal_axis hZ a inj s0 hs2 (fun j => (ax _).trans (ha j)) N p
    (fun i j hij => by simpa only [Function.comp_apply, ii, nn] using hp i j hij) g ρ hρ lam
  simpa only [Function.comp_apply, ii, nn, ax, en] using this

end T21.Two
