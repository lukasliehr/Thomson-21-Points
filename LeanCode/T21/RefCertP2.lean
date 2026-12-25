import T21.RefCertP1
import T21.RefCertR
import T21.RefXyz

/-! Positivity of the sum of the pair polynomials from the kernel checks. -/

namespace T21.Ref.Cert
open Finset
open scoped RealInnerProductSpace

theorem full_split (B : Fin 21 → Fin 21 → ℝ) : ∑ i, ∑ j, B i j = ∑ i, B i i + pairSum fun i j => B i j + B j i := by
  have a : pairSum (fun i j => B j i) = ∑ i, ∑ j, if j < i then B i j else 0 := by rw [pairSum, sum_comm]
  rw [pairSum_add, a, pairSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => _) (mem_univ i), if_neg (lt_irrefl i),
    add_zero, zero_add]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with c | c
  · rw [if_neg c.not_gt, if_pos c, zero_add]
  · rw [if_pos c, if_neg c.not_gt, add_zero]

/-! ### Bounds for the small parts -/

def l1 (u : V3 ℝ) : ℝ := |u.x| + |u.y| + |u.z|
def nn (u : V3 ℝ) : ℝ := u.x ^ 2 + u.y ^ 2 + u.z ^ 2

theorem l1_nonneg (u : V3 ℝ) : 0 ≤ l1 u := by unfold l1; positivity
theorem nn_nonneg (u : V3 ℝ) : 0 ≤ nn u := by unfold nn; positivity
theorem l1_sq (u : V3 ℝ) : l1 u ^ 2 ≤ 3 * nn u := by
  unfold l1 nn
  rw [← sq_abs u.x, ← sq_abs u.y, ← sq_abs u.z]
  nlinarith [sq_nonneg (|u.x| - |u.y|), sq_nonneg (|u.x| - |u.z|), sq_nonneg (|u.y| - |u.z|)]
theorem sq3_nn (u : V3 ℝ) : sq3 (ringAr ℝ) u = nn u := by simp only [sq3, ar_add, ar_mul, nn]; ring
theorem l1_le_two {u : V3 ℝ} (h : 2 * nn u ≤ 1) : l1 u ≤ 2 := by
  have := l1_sq u
  nlinarith [l1_nonneg u]

theorem dots_abs (w a z : ℕ) (ha : 1 ≤ a) (m : List ℝ) : ∀ i, |dots (ringAr ℝ) w a z m i| ≤ 2 ^ (a - 1) * (m.map fun x => |x|).sum := by
  induction m with
  | nil => intro i; rw [dots_nil]; simp
  | cons x m ih =>
    intro i
    rw [dots_cons, List.map_cons, List.sum_cons, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [ar_mul, ar_int, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← Int.cast_abs]
    exact_mod_cast dec_le (w := w) (a := a) (z := z) (i := i) ha

theorem dots_p9 (y s : ℕ) (u v : V3 ℝ) : |dots (ringAr ℝ) 44 44 y (p9 u v) s| ≤ 2 ^ 43 * (l1 u * l1 v) := by
  refine (dots_abs 44 44 y (by norm_num) _ s).trans (le_of_eq ?_)
  simp only [p9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_mul, l1]
  norm_num
  ring

/-- The rounded point is close to the point. -/
def Close (x : V3 ℤ) (z : V) : Prop :=
  |2 ^ 34 * z 0 - x.x| ≤ 1 ∧ |2 ^ 34 * z 1 - x.y| ≤ 1 ∧ |2 ^ 34 * z 2 - x.z| ≤ 1

def v3 (z : V) : V3 ℝ := ⟨z 0, z 1, z 2⟩
theorem nn_v3 (z : V) : nn (v3 z) = ‖z‖ ^ 2 := (norm_xyz z).symm

theorem mul3 {a b c x y z : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) : |a * x + b * y + c * z| ≤ |x| + |y| + |z| := by
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
  have := mul_le_mul_of_nonneg_right hb (abs_nonneg y)
  have := mul_le_mul_of_nonneg_right hc (abs_nonneg z)
  linarith

theorem rel_le {x : V3 ℤ} {z d : V} (c : Close x z) (h1 : ‖z‖ = 1) (h2 : ‖z + d‖ = 1) : |relP (ringAr ℝ) x (v3 d)| ≤ 2 * l1 (v3 d) := by
  have a := norm_xyz z
  have b := norm_xyz (z + d)
  rw [h1] at a
  rw [h2] at b
  simp only [PiLp.add_apply] at b
  have e : relP (ringAr ℝ) x (v3 d) = -(2 * ((2 ^ 34 * z 0 - x.x) * d 0 + (2 ^ 34 * z 1 - x.y) * d 1 + (2 ^ 34 * z 2 - x.z) * d 2)) := by
    simp only [relP, dot3, sq3, cst3, ar_add, ar_mul, ar_int, pw_cast, v3]
    push_cast
    linear_combination (-2 ^ 34) * (b - a)
  rw [e, abs_neg, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (mul3 c.1 c.2.1 c.2.2) two_pos.le

variable {D : Dat}

theorem mix_le (hD : D.Ok) {i j : ℕ} (h : mixOk D i j = true) {u v : V3 ℝ} (h1 : nn u + nn v ≤ 1) :
    |hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) u v| ≤ 1077 * 2 ^ 144 * (nn u + nn v) := by
  have n0 := add_nonneg (nn_nonneg u) (nn_nonneg v)
  have := mix_sound hD h (u := u) (v := v) (ρ := √(nn u + nn v)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) (fun k => by
    refine Real.abs_le_sqrt ?_
    have := sq_nonneg u.x; have := sq_nonneg u.y; have := sq_nonneg u.z
    have := sq_nonneg v.x; have := sq_nonneg v.y; have := sq_nonneg v.z
    fin_cases k <;> simp [six, nn] <;> linarith)
  rwa [Real.sq_sqrt n0] at this

theorem one_le (hD : D.Ok) {i : ℕ} (h : oneOk D i = true) {u : V3 ℝ} (h1 : nn u ≤ 1) :
    |onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i u| ≤ 101 * 2 ^ 144 * nn u := by
  have := one_sound hD h (u := u) (ρ := √(nn u)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) (fun k => by
    refine Real.abs_le_sqrt ?_
    have := sq_nonneg u.x; have := sq_nonneg u.y; have := sq_nonneg u.z
    fin_cases k <;> simp [three, nn] <;> linarith)
  rwa [Real.sq_sqrt (nn_nonneg u)] at this

/-- The weights of the comparison. -/
noncomputable def wf (D : Dat) (i j : Fin 21) (k : Fin 11) : ℝ := wt (CAP.slot 484 D.b (cls D i j)) k

theorem pHat_near {i j : Fin 21} {X d : Config} (ci : Close (xP D i) (X i)) (cj : Close (xP D j) (X j)) :
    |⟪X i - X j, d i - d j⟫ - pHat (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) / 2 ^ 34| ≤ ‖d i - d j‖ / 2 ^ 32 := by
  have n0 := norm_nonneg (d i - d j)
  rw [inner_xyz]
  simp only [PiLp.sub_apply, pHat, v3]
  have key := mul3 (x := d i 0 - d j 0) (y := d i 1 - d j 1) (z := d i 2 - d j 2)
    (a := ((2 ^ 34 * X i 0 - (xP D i).x) - (2 ^ 34 * X j 0 - (xP D j).x)) / 2) (b := ((2 ^ 34 * X i 1 - (xP D i).y) - (2 ^ 34 * X j 1 - (xP D j).y)) / 2)
    (c := ((2 ^ 34 * X i 2 - (xP D i).z) - (2 ^ 34 * X j 2 - (xP D j).z)) / 2)
    (by have := abs_le.mp ci.1; have := abs_le.mp cj.1; rw [abs_le]; constructor <;> linarith)
    (by have := abs_le.mp ci.2.1; have := abs_le.mp cj.2.1; rw [abs_le]; constructor <;> linarith)
    (by have := abs_le.mp ci.2.2; have := abs_le.mp cj.2.2; rw [abs_le]; constructor <;> linarith)
  have s : (|d i 0 - d j 0| + |d i 1 - d j 1| + |d i 2 - d j 2|) ≤ 2 * ‖d i - d j‖ := by
    have a := l1_sq (v3 (d i - d j))
    rw [nn_v3] at a
    change (|d i 0 - d j 0| + |d i 1 - d j 1| + |d i 2 - d j 2|) ^ 2 ≤ _ at a
    nlinarith [abs_nonneg (d i 0 - d j 0), abs_nonneg (d i 1 - d j 1), abs_nonneg (d i 2 - d j 2)]
  have key := key.trans s
  have e : (X i 0 - X j 0) * (d i 0 - d j 0) + (X i 1 - X j 1) * (d i 1 - d j 1) + (X i 2 - X j 2) * (d i 2 - d j 2) -
      ((((ptD D i).x.x - (ptD D j).x.x : ℤ) : ℝ) * (d i 0 - d j 0) + (((ptD D i).x.y - (ptD D j).x.y : ℤ) : ℝ) * (d i 1 - d j 1) +
        (((ptD D i).x.z - (ptD D j).x.z : ℤ) : ℝ) * (d i 2 - d j 2)) / 2 ^ 34 =
      (((2 ^ 34 * X i 0 - (xP D i).x) - (2 ^ 34 * X j 0 - (xP D j).x)) / 2 * (d i 0 - d j 0) + ((2 ^ 34 * X i 1 - (xP D i).y) - (2 ^ 34 * X j 1 - (xP D j).y)) / 2 * (d i 1 - d j 1)
        + ((2 ^ 34 * X i 2 - (xP D i).z) - (2 ^ 34 * X j 2 - (xP D j).z)) / 2 * (d i 2 - d j 2)) / 2 ^ 33 := by
    change _ - ((((xP D i).x - (xP D j).x : ℤ) : ℝ) * (d i 0 - d j 0) + (((xP D i).y - (xP D j).y : ℤ) : ℝ) * (d i 1 - d j 1) +
        (((xP D i).z - (xP D j).z : ℤ) : ℝ) * (d i 2 - d j 2)) / 2 ^ 34 = _
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 33), div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖d i - d j‖ * 2 ^ 32 := mul_le_mul_of_nonneg_right key (by positivity)
    _ = _ := by ring

theorem pair_le {i j : Fin 21} {X d : Config} (ci : Close (xP D i) (X i)) (cj : Close (xP D j) (X j)) (hi : ‖X i‖ = 1) (hj : ‖X j‖ = 1)
    (hs : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ 1 / 2) :
    polP (ringAr ℝ) (prD D i j).b (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) - 2 ^ 156 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) ≤
      2 ^ 171 * pol (wf D i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) := by
  have par : ‖d i - d j‖ ^ 2 + ‖d i + d j‖ ^ 2 = 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ (d i) (d j); nlinarith
  have q : (((v3 (d i)).x - (v3 (d j)).x) ^ 2 + ((v3 (d i)).y - (v3 (d j)).y) ^ 2 + ((v3 (d i)).z - (v3 (d j)).z) ^ 2) = ‖d i - d j‖ ^ 2 := by
    rw [norm_xyz]; rfl
  have l : (((v3 (d i)).x + (v3 (d j)).x) ^ 2 + ((v3 (d i)).y + (v3 (d j)).y) ^ 2 + ((v3 (d i)).z + (v3 (d j)).z) ^ 2) / 2
      = ‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2 := by
    rw [show ‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2 = ‖d i + d j‖ ^ 2 / 2 by linarith, norm_xyz]; rfl
  rw [polP_eq, q, l]
  have n0 := norm_nonneg (d i - d j)
  have n1 : ‖X i - X j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hi, hj]; norm_num)
  have hD : ‖d i - d j‖ ≤ 1 := by nlinarith [sq_nonneg ‖d i + d j‖]
  have near := pol_near (b := wf D i j) (fun k => wt_le _ _) (p := ⟪X i - X j, d i - d j⟫)
    (p' := pHat (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) / 2 ^ 34) (D := ‖d i - d j‖) (L := ‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)
    (W := ‖d i‖ ^ 2 + ‖d j‖ ^ 2) n0 hD
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right n1 n0)) ?_ (by nlinarith [sq_nonneg ‖d i + d j‖]) (by linarith)
  · have := mul_le_mul_of_nonneg_left near (by positivity : (0 : ℝ) ≤ 2 ^ 171)
    refine le_trans (le_of_eq ?_) this
    rw [mul_sub]
    refine congrArg₂ _ rfl ?_
    ring
  · exact pHat_near ci cj

/-- The constant `c` bounds `hi² - |X i - X j|²` with a small margin. -/
def WinC (c : ℕ) (hi s : ℝ) : Prop := hi ^ 2 - s ^ 2 + 1 / 2 ^ 30 ≤ c / 2 ^ 34

/-- The factor of the multiplier is nonnegative for chords up to `hi`. -/
theorem win_nonneg {i j : Fin 21} {X d : Config} (ci : Close (xP D i) (X i)) (cj : Close (xP D j) (X j)) (hs : ‖d i - d j‖ ≤ 1)
    {c : ℕ} {hi : ℝ} (hc : WinC c hi ‖X i - X j‖) (hh : ‖X i - X j + (d i - d j)‖ ≤ hi) :
    0 ≤ winP (ringAr ℝ) c (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) := by
  have near := pHat_near (D := D) ci cj (d := d)
  set P := pHat (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) with hP
  have n0 := norm_nonneg (d i - d j)
  have q : (d i 0 - d j 0) ^ 2 + (d i 1 - d j 1) ^ 2 + (d i 2 - d j 2) ^ 2 = ‖d i - d j‖ ^ 2 := by
    rw [norm_xyz]; rfl
  have e : winP (ringAr ℝ) c (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) =
      2 ^ 99 * (c / 2 ^ 34 - 2 * (P / 2 ^ 34) - ‖d i - d j‖ ^ 2) := by
    have s : ∀ a b : ℤ, intAr.sub a b = a - b := fun _ _ => rfl
    have t : ((Int.mul (Int.ofNat c) (pw 65) : ℤ) : ℝ) = c * 2 ^ 65 := by
      rw [pw_cast, show Int.mul (Int.ofNat c) (2 ^ 65) = (c : ℤ) * 2 ^ 65 from rfl, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [← q, hP]
    simp only [winP, ar_add, ar_mul, ar_sub, ar_int, t, dot3, cst3, sub3, sq3, s, pHat, v3]
    simp only [pw_cast]
    push_cast
    ring
  have r := norm_add_sq_real (X i - X j) (d i - d j)
  have h2 : ‖X i - X j + (d i - d j)‖ ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have a := (abs_le.mp near).2
  have b := (abs_le.mp near).1
  unfold WinC at hc
  rw [e]
  refine mul_nonneg (by positivity) ?_
  have : ‖d i - d j‖ / 2 ^ 32 ≤ 1 / 2 ^ 32 := div_le_div_of_nonneg_right hs (by positivity)
  linarith

theorem sigP_nonneg (y : ℕ) (u v : V3 ℝ) : 0 ≤ sigP (ringAr ℝ) y u v := by
  rw [sigP_eq]; exact sum_nonneg fun _ _ => sq_nonneg _

end T21.Ref.Cert
