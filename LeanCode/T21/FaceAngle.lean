import T21.Mask
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Second derivatives of the angles of a spherical triangle

`angle z x y` is the angle opposite the side with product `z`, between the sides with products `x` and
`y`. With `Δ = 1 + 2xyz - x² - y² - z²` its first and second derivatives in each product are rational
functions of `x, y, z, √Δ`. A bound for the second derivative on an interval gives a lower bound by
the linear interpolation of the end values (`interp`). -/
noncomputable section
namespace T21.Face
open Real CaseGeometry

def Δ (z x y : ℝ) : ℝ := 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2

theorem Δ_swap (z x y : ℝ) : Δ z y x = Δ z x y := by unfold Δ; ring
theorem Δ_rot (z x y : ℝ) : Δ x y z = Δ z x y := by unfold Δ; ring
theorem Δ_eq (z x y : ℝ) : Δ z x y = (1 - x ^ 2) * (1 - y ^ 2) - (z - x * y) ^ 2 := by unfold Δ; ring
theorem angle_swap (z x y : ℝ) : angle z y x = angle z x y := by
  unfold angle; rw [mul_comm y x, mul_comm (1 - y ^ 2)]

/-- Interpolation with an upper bound for the second derivative. -/
theorem interp {f f1 f2 : ℝ → ℝ} {a b C t : ℝ} (hab : a < b)
    (h1 : ∀ s ∈ Set.Icc a b, HasDerivAt f (f1 s) s) (h2 : ∀ s ∈ Set.Icc a b, HasDerivAt f1 (f2 s) s)
    (hC : ∀ s ∈ Set.Icc a b, f2 s ≤ C) (ht : t ∈ Set.Icc a b) :
    (b - t) / (b - a) * f a + (t - a) / (b - a) * f b - C * ((t - a) * (b - t) / 2) ≤ f t := by
  have sub : ∀ s ∈ interior (Set.Icc a b), s ∈ Set.Icc a b := fun s hs => interior_subset hs
  have conc : ConcaveOn ℝ (Set.Icc a b) (fun s => f s - C * (s ^ 2 / 2)) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun s => f1 s - C * s)
      (f'' := fun s => f2 s - C) (convex_Icc a b) ?_ ?_ ?_ ?_
    · intro s hs
      exact ((h1 s hs).continuousAt.sub (by fun_prop)).continuousWithinAt
    · intro s hs
      have e : HasDerivAt (fun s : ℝ => C * (s ^ 2 / 2)) (C * s) s := by
        exact (((hasDerivAt_pow 2 s).div_const 2).const_mul C).congr_deriv (by norm_num)
      exact ((h1 s (sub s hs)).sub e).hasDerivWithinAt
    · intro s hs
      have e : HasDerivAt (fun s : ℝ => C * s) C s := by simpa using (hasDerivAt_id s).const_mul C
      exact ((h2 s (sub s hs)).sub e).hasDerivWithinAt
    · intro s hs
      exact sub_nonpos.mpr (hC s (sub s hs))
  have hd : 0 < b - a := sub_pos.mpr hab
  have w := conc.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr ht.2) hd.le) (div_nonneg (sub_nonneg.mpr ht.1) hd.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at w
  have e : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by field_simp; ring
  rw [e] at w
  have q : (b - t) / (b - a) * (C * (a ^ 2 / 2)) + (t - a) / (b - a) * (C * (b ^ 2 / 2)) - C * (t ^ 2 / 2)
      = C * ((t - a) * (b - t) / 2) := by field_simp; ring
  linarith

section
variable {x y z : ℝ}

theorem side_pos (hx : x ^ 2 < 1) : 0 < 1 - x ^ 2 := sub_pos.mpr hx

theorem deriv_sq (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x :=
  (hasDerivAt_pow 2 x).congr_deriv (by norm_num)

theorem deriv_side (x : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x :=
  (deriv_sq x).const_sub 1

theorem hasDerivAt_Δ (z x y : ℝ) : HasDerivAt (fun z => Δ z x y) (2 * (x * y - z)) z := by
  have h := ((((hasDerivAt_id z).const_mul (2 * x * y)).const_add (1 : ℝ)).sub_const (x ^ 2)
    |>.sub_const (y ^ 2)).sub (deriv_sq z)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_Δx (z x y : ℝ) : HasDerivAt (fun x => Δ z x y) (2 * (y * z - x)) x := by
  have h := hasDerivAt_Δ x y z
  have e : (fun x => Δ z x y) = fun x => Δ x y z := funext fun s => (Δ_rot z s y).symm
  rw [e]; exact h

theorem sq_lt_of_Δ (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) (h : 0 < Δ z x y) :
    ((z - x * y) / √((1 - x ^ 2) * (1 - y ^ 2))) ^ 2 < 1 := by
  have p := mul_pos (side_pos hx) (side_pos hy)
  rw [div_pow, sq_sqrt p.le, div_lt_one p]
  rw [Δ_eq] at h; linarith

theorem sqrt_one_sub (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) :
    √(1 - ((z - x * y) / √((1 - x ^ 2) * (1 - y ^ 2))) ^ 2) =
      √(Δ z x y) / √((1 - x ^ 2) * (1 - y ^ 2)) := by
  have p := mul_pos (side_pos hx) (side_pos hy)
  rw [← sqrt_div' _ p.le, div_pow, sq_sqrt p.le, Δ_eq]
  congr 1
  rw [eq_div_iff p.ne', sub_mul, one_mul, div_mul_cancel₀ _ p.ne']

theorem angle_own (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) (h : 0 < Δ z x y) :
    HasDerivAt (fun z => angle z x y) (-(1 / √(Δ z x y))) z := by
  have p := mul_pos (side_pos hx) (side_pos hy)
  have sp := sqrt_pos.mpr p
  have l := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (sq_lt_of_Δ hx hy h))
  have d : HasDerivAt (fun z => (z - x * y) / √((1 - x ^ 2) * (1 - y ^ 2)))
      (1 / √((1 - x ^ 2) * (1 - y ^ 2))) z := ((hasDerivAt_id z).sub_const (x * y)).div_const _
  have r := (hasDerivAt_arccos l.1.ne' l.2.ne).comp z d
  have sd := sqrt_pos.mpr h
  refine r.congr_deriv ?_
  rw [sqrt_one_sub hx hy]; field_simp

theorem angle_off (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) (h : 0 < Δ z x y) :
    HasDerivAt (fun x => angle z x y) ((y - x * z) / ((1 - x ^ 2) * √(Δ z x y))) x := by
  have px := side_pos hx
  have py := side_pos hy
  have p := mul_pos px py
  have sp := sqrt_pos.mpr p
  have ss := sq_sqrt p.le
  have l := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (sq_lt_of_Δ hx hy h))
  have dn : HasDerivAt (fun x => z - x * y) (-y) x :=
    (((hasDerivAt_id x).mul_const y).const_sub z).congr_deriv (by ring)
  have dp : HasDerivAt (fun x => (1 - x ^ 2) * (1 - y ^ 2)) (-(2 * x) * (1 - y ^ 2)) x :=
    (deriv_side x).mul_const (1 - y ^ 2)
  have d := dn.div (dp.sqrt p.ne') sp.ne'
  have r := (hasDerivAt_arccos l.1.ne' l.2.ne).comp x d
  have sd := sqrt_pos.mpr h
  refine r.congr_deriv ?_
  rw [sqrt_one_sub hx hy]
  generalize √(Δ z x y) = D at *
  generalize √((1 - x ^ 2) * (1 - y ^ 2)) = S at *
  have e : -(1 / (D / S)) * ((-y * S - (z - x * y) * (-(2 * x) * (1 - y ^ 2) / (2 * S))) / S ^ 2) =
      (y * S ^ 2 - (z - x * y) * x * (1 - y ^ 2)) / (D * S ^ 2) := by field_simp; ring
  rw [e, ss, div_eq_div_iff (by positivity) (by positivity)]; ring

theorem second_own (h : 0 < Δ z x y) :
    HasDerivAt (fun z => -(1 / √(Δ z x y))) ((x * y - z) / (Δ z x y * √(Δ z x y))) z := by
  have sd := sqrt_pos.mpr h
  have ss := sq_sqrt h.le
  have d := (((hasDerivAt_const z (1 : ℝ)).div ((hasDerivAt_Δ z x y).sqrt h.ne') sd.ne')).neg
  refine d.congr_deriv ?_
  rw [ss]; field_simp; ring

theorem second_off (hx : x ^ 2 < 1) (h : 0 < Δ z x y) :
    HasDerivAt (fun x => (y - x * z) / ((1 - x ^ 2) * √(Δ z x y)))
      (((x * z - y) * (y * z - x) * (1 - x ^ 2) - (2 * x * (x * z - y) + z * (1 - x ^ 2)) * Δ z x y) /
        ((1 - x ^ 2) ^ 2 * (Δ z x y * √(Δ z x y)))) x := by
  have px := side_pos hx
  have sd := sqrt_pos.mpr h
  have ss := sq_sqrt h.le
  have dn : HasDerivAt (fun x => y - x * z) (-z) x :=
    (((hasDerivAt_id x).mul_const z).const_sub y).congr_deriv (by ring)
  have dm : HasDerivAt (fun x => (1 - x ^ 2) * √(Δ z x y))
      (-(2 * x) * √(Δ z x y) + (1 - x ^ 2) * (2 * (y * z - x) / (2 * √(Δ z x y)))) x :=
    (deriv_side x).mul ((hasDerivAt_Δx z x y).sqrt h.ne')
  have d := dn.div dm (mul_pos px sd).ne'
  refine d.congr_deriv ?_
  have k : Δ z x y = √(Δ z x y) ^ 2 := ss.symm
  generalize √(Δ z x y) = D at *
  rw [k]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp; ring
end

end T21.Face
#print axioms T21.Face.second_off
#print axioms T21.Face.interp
#print axioms T21.Face.angle_off
