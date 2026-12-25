import T21.Mask
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Taylor bounds for the cosine and lower bounds for the angles -/
noncomputable section
namespace T21.Face
open Real Finset CaseGeometry

def cosT (n : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range n, (-1) ^ i * t ^ (2 * i) / (2 * i).factorial
def sinT (n : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range n, (-1) ^ i * t ^ (2 * i + 1) / (2 * i + 1).factorial

theorem cosT_deriv (n : ℕ) (t : ℝ) : HasDerivAt (cosT (n + 1)) (-sinT n t) t := by
  have e : cosT (n + 1) = fun t : ℝ => ∑ i ∈ range n, (-1) ^ (i + 1) * t ^ (2 * (i + 1)) / (2 * (i + 1)).factorial + 1 := by
    funext s; rw [cosT, sum_range_succ']; simp
  rw [e, sinT, ← sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun i _ => ?_).add_const 1
  refine (((hasDerivAt_pow (2 * (i + 1)) t).const_mul ((-1) ^ (i + 1))).div_const _).congr_deriv ?_
  have f : ((2 * (i + 1)).factorial : ℝ) = (2 * i + 2) * (2 * i + 1).factorial := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have p : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  have q : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
  rw [f, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; push_cast
  field_simp; ring

theorem sinT_deriv (n : ℕ) (t : ℝ) : HasDerivAt (sinT n) (cosT n t) t := by
  unfold sinT cosT
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine (((hasDerivAt_pow (2 * i + 1) t).const_mul ((-1) ^ i)).div_const _).congr_deriv ?_
  have f : ((2 * i + 1).factorial : ℝ) = (2 * i + 1) * (2 * i).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have p : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
  have q : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  rw [f, Nat.add_sub_cancel]; push_cast
  field_simp

private theorem grow {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have m : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv]; rw [interior_Ici] at hs; exact hp s (le_of_lt hs)
  rw [← h0]; exact m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

theorem taylor (n : ℕ) : (∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (cos t - cosT (n + 1) t)) ∧
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (sin t - sinT (n + 1) t) := by
  have step : ∀ n, (∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (cos t - cosT (n + 1) t)) →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (sin t - sinT (n + 1) t) := fun n h t ht =>
    grow (f := fun t => (-1) ^ (n + 1) * (sin t - sinT (n + 1) t)) (by simp [sinT])
      (fun s => ((hasDerivAt_sin s).sub (sinT_deriv (n + 1) s)).const_mul _) h ht
  induction n with
  | zero =>
    have a : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (0 + 1) * (cos t - cosT (0 + 1) t) := fun t _ => by
      simp [cosT, cos_le_one]
    exact ⟨a, step 0 a⟩
  | succ n ih =>
    have a : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1 + 1) * (cos t - cosT (n + 1 + 1) t) := fun t ht =>
      grow (f := fun t => (-1) ^ (n + 1 + 1) * (cos t - cosT (n + 1 + 1) t))
        (by simp [cosT, sum_range_succ']) (fun s =>
          ((hasDerivAt_cos s).sub (cosT_deriv (n + 1) s)).const_mul _)
        (fun s hs => by have := ih.2 s hs; rw [pow_succ]; linarith) ht
    exact ⟨a, step (n + 1) a⟩

theorem cos_lower {t : ℝ} (ht : 0 ≤ t) : cosT 12 t ≤ cos t := by
  have := (taylor 11).1 t ht; norm_num at this; linarith

/-- A lower bound for an angle from a lower bound for the cosine of the claimed value. -/
theorem angle_lower {z x y t c : ℝ} (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) (h0 : 0 ≤ t) (h1 : t ≤ π)
    (hc : c ≤ cos t)
    (h : (0 ≤ c ∧ (z - x * y ≤ 0 ∨ (z - x * y) ^ 2 ≤ c ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)))) ∨
      (z - x * y ≤ 0 ∧ c ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) ≤ (z - x * y) ^ 2)) : t ≤ angle z x y := by
  have p := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  have sp := sqrt_pos.mpr p
  have ss := sq_sqrt p.le
  have key : (z - x * y) / √((1 - x ^ 2) * (1 - y ^ 2)) ≤ c := by
    rw [div_le_iff₀ sp]
    generalize √((1 - x ^ 2) * (1 - y ^ 2)) = S at *
    rw [← ss, ← mul_pow] at h
    rcases h with ⟨c0, h | h⟩ | ⟨n, h⟩
    · exact h.trans (mul_nonneg c0 sp.le)
    · exact abs_le_of_sq_le_sq' h (mul_nonneg c0 sp.le) |>.2
    · have := sq_le_sq.mp h
      rw [abs_of_nonpos n] at this
      have := neg_abs_le (c * S); linarith
  unfold angle
  rw [← arccos_cos h0 h1]
  exact arccos_le_arccos (key.trans hc)
end T21.Face
#print axioms T21.Face.angle_lower
#print axioms T21.Face.cos_lower
