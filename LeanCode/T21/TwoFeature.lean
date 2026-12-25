import T21.TwoLegendre
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Feature maps of the kernels `P n ⟪x, y⟫` and the vectors that are derivatives along great
circles. All polynomial shifts at marked points are combinations of these derivatives. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

abbrev Feat (n : ℕ) := EuclideanSpace ℝ (Fin (n+1) × Fin 2)

def wt (n k : ℕ) : ℝ := if k = 0 then 1 else 2 * coef n k
def part (b : Fin 2) (z : ℂ) : ℝ := if b = 0 then z.re else z.im

def feat (n : ℕ) (x : V) : Feat n :=
  WithLp.toLp 2 fun q => √(wt n q.1) * D n q.1 (x 2) * part q.2 (az x ^ (q.1 : ℕ))

theorem wt_nonneg {n k : ℕ} (h : k ≤ n) : 0 ≤ wt n k := by
  unfold wt; split_ifs
  · exact zero_le_one
  · exact mul_nonneg zero_le_two (coef_nonneg h)

theorem S_eq_sum (n k : ℕ) (u v w : ℝ) :
    S n k u v w = ∑ j ∈ range (k+1), wt n j * D n j u * D n j v * Q j u v w := by
  induction k with
  | zero => simp [S, wt, Q]
  | succ k ih => rw [sum_range_succ, ← ih, S]; simp [wt]

theorem inner_feat (n : ℕ) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪feat n x, feat n y⟫ = P n ⟪x, y⟫ := by
  rw [← addition n (mem_unit hx) (y 2) ⟪x, y⟫, S_eq_sum, PiLp.inner_apply,
    Fintype.sum_prod_type, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  have s := Real.mul_self_sqrt (wt_nonneg (n := n) (Nat.lt_succ_iff.mp j.2))
  rw [Fin.sum_univ_two, Q_point _ hx hy]
  simp only [feat, part, if_true, if_neg (by decide : ¬(1 : Fin 2) = 0), RCLike.inner_apply,
    conj_trivial]
  linear_combination (D n j (x 2) * D n j (y 2) *
    ((az x ^ (j:ℕ)).re * (az y ^ (j:ℕ)).re + (az x ^ (j:ℕ)).im * (az y ^ (j:ℕ)).im)) * s

theorem D_contDiff (N : WithTop ℕ∞) (n : ℕ) : ∀ m k, n < k + m → ContDiff ℝ N (D n k)
  | 0, k, h => by
    have e : D n k = fun _ => 0 := funext (D_hi (by omega))
    rw [e]; exact contDiff_const
  | m+1, k, h => by
    rcases lt_trichotomy k n with g | g | g
    · have e : D n k = fun x => (2 * ((k : ℝ)+1) * x * D n (k+1) x - (1-x^2) * D n (k+2) x) / μ n k :=
        funext (D_step g)
      rw [e]
      exact (((contDiff_const.mul contDiff_id).mul (D_contDiff N n m (k+1) (by omega))).sub
        ((contDiff_const.sub (contDiff_id.pow 2)).mul (D_contDiff N n m (k+2) (by omega)))).div_const _
    · subst g
      have e : D k k = fun _ => top k k := funext (D_eq_top k)
      rw [e]; exact contDiff_const
    · have e : D n k = fun _ => 0 := funext (D_hi g)
      rw [e]; exact contDiff_const

def cur (X e : V) (φ : ℝ) : V := Real.cos φ • X + Real.sin φ • e

theorem cur_contDiff (N : WithTop ℕ∞) (X e : V) : ContDiff ℝ N (cur X e) :=
  (ContDiff.smul Real.contDiff_cos contDiff_const).add (ContDiff.smul Real.contDiff_sin contDiff_const)

theorem coord_contDiff (N : WithTop ℕ∞) (i : Fin 3) : ContDiff ℝ N fun x : V => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem az_contDiff (N : WithTop ℕ∞) : ContDiff ℝ N az := by
  have e : az = fun x : V => ((x 0 : ℝ) : ℂ) + ((x 1 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [az]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (coord_contDiff N 0)).add
    ((Complex.ofRealCLM.contDiff.comp (coord_contDiff N 1)).mul contDiff_const)

theorem part_contDiff (N : WithTop ℕ∞) (b : Fin 2) : ContDiff ℝ N (part b) := by
  by_cases h : b = 0
  · have e : part b = Complex.reCLM := by funext z; simp [part, h]
    rw [e]; exact Complex.reCLM.contDiff
  · have e : part b = Complex.imCLM := by funext z; simp [part, h]
    rw [e]; exact Complex.imCLM.contDiff

theorem feat_contDiff (N : WithTop ℕ∞) (n : ℕ) : ContDiff ℝ N (feat n) := by
  rw [contDiff_euclidean]
  intro q
  exact (contDiff_const.mul ((D_contDiff N n (n+1) q.1 (by omega)).comp (coord_contDiff N 2))).mul
    ((part_contDiff N q.2).comp ((az_contDiff N).pow _))

/-- The image of a great circle. -/
def path (n : ℕ) (X e : V) (φ : ℝ) : Feat n := feat n (cur X e φ)

theorem path_contDiff (N : WithTop ℕ∞) (n : ℕ) (X e : V) : ContDiff ℝ N (path n X e) :=
  (feat_contDiff N n).comp (cur_contDiff N X e)

theorem path_iter (n : ℕ) (X e : V) (j : ℕ) (φ : ℝ) :
    HasDerivAt (iteratedDeriv j (path n X e)) (iteratedDeriv (j+1) (path n X e) φ) φ := by
  rw [iteratedDeriv_succ]
  exact ((path_contDiff ((j+1 : ℕ) : WithTop ℕ∞) n X e).differentiable_iteratedDeriv j
    (by exact_mod_cast Nat.lt_succ_self j) φ).hasDerivAt

/-- A chain of derivatives of `⟪v, path⟫` gives the inner products with the derivatives. -/
theorem inner_path_iter {n : ℕ} {X e : V} (v : Feat n) (g : ℕ → ℝ → ℝ)
    (h0 : ∀ φ, ⟪v, path n X e φ⟫ = g 0 φ) (N : ℕ)
    (hg : ∀ j < N, ∀ φ, HasDerivAt (g j) (g (j+1) φ) φ) (j : ℕ) (hj : j ≤ N) (φ : ℝ) :
    ⟪v, iteratedDeriv j (path n X e) φ⟫ = g j φ := by
  induction j generalizing φ with
  | zero => simpa using h0 φ
  | succ j ih =>
    have a := (hasDerivAt_const φ v).inner ℝ (path_iter n X e j φ)
    have b : (fun φ => ⟪v, iteratedDeriv j (path n X e) φ⟫) = g j :=
      funext fun φ => ih (by omega) φ
    rw [b] at a
    simpa using a.unique (hg j (by omega) φ)

/-- The derivatives at the base point. -/
def tay (n : ℕ) (X e : V) (j : ℕ) : Feat n := iteratedDeriv j (path n X e) 0

end T21.Two
