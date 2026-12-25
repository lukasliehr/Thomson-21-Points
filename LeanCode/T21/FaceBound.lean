import T21.FaceCell

/-! # Bounds for the second derivatives of the angles and of the angle sum on a cell -/
noncomputable section
namespace T21.Face
open Real CaseGeometry

theorem sqrt_ge {D d : ℝ} (hd : 0 < d) (h : d ^ 2 ≤ D) : d ≤ √D := le_sqrt_of_sq_le h

theorem own_le {q D d K : ℝ} (hd : 0 < d) (hD : d ^ 2 ≤ D) (hK : 0 ≤ K) (hq : q ≤ K) :
    q / (D * √D) ≤ K / d ^ 3 := by
  have r := sqrt_ge hd hD
  have p : d ^ 3 ≤ D * √D := by
    calc d ^ 3 = d ^ 2 * d := by ring
      _ ≤ D * √D := mul_le_mul hD r hd.le ((sq_nonneg d).trans hD)
  exact div_le_div₀ hK hq (pow_pos hd 3) p

theorem off_le {a b s D d P B s0 : ℝ} (hd : 0 < d) (hD : d ^ 2 ≤ D) (h0 : 0 < s0) (hs : s0 ≤ s)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (ha : a ≤ P) (hb : -b ≤ B) :
    (a * s - b * D) / (s ^ 2 * (D * √D)) ≤ P / (s0 * d ^ 3) + B / (s0 ^ 2 * d) := by
  have r := sqrt_ge hd hD
  have Dp : 0 < D := (pow_pos hd 2).trans_le hD
  have sp : 0 < s := h0.trans_le hs
  have rp : 0 < √D := hd.trans_le r
  have e : (a * s - b * D) / (s ^ 2 * (D * √D)) = a / (s * (D * √D)) + -b / (s ^ 2 * √D) := by
    field_simp; ring
  have p : d ^ 3 ≤ D * √D := by
    calc d ^ 3 = d ^ 2 * d := by ring
      _ ≤ D * √D := mul_le_mul hD r hd.le Dp.le
  rw [e]
  refine add_le_add (div_le_div₀ hP ha (by positivity) (mul_le_mul hs p (by positivity) sp.le))
    (div_le_div₀ hB hb (by positivity) (mul_le_mul (pow_le_pow_left₀ h0.le hs 2) r hd.le (by positivity)))

/-- Own direction of the angle opposite `z`. -/
theorem angle_curved_own {x y z0 z1 d K : ℝ} (hz : z0 < z1) (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) (hd : 0 < d)
    (hK : 0 ≤ K) (hD : ∀ z ∈ Set.Icc z0 z1, d ^ 2 ≤ Δ z x y) (hq : ∀ z ∈ Set.Icc z0 z1, x * y - z ≤ K) :
    Curved (fun z => angle z x y) z0 z1 (K / d ^ 3) := by
  have p : ∀ z ∈ Set.Icc z0 z1, 0 < Δ z x y := fun z h => (pow_pos hd 2).trans_le (hD z h)
  exact curved_of_deriv hz (fun z h => angle_own hx hy (p z h)) (fun z h => second_own (p z h))
    fun z h => own_le hd (hD z h) hK (hq z h)

/-- Direction of an adjacent side. -/
theorem angle_curved_off {x0 x1 y z d P B s : ℝ} (hx : x0 < x1) (hy : y ^ 2 < 1) (hd : 0 < d) (hs : 0 < s)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hD : ∀ x ∈ Set.Icc x0 x1, d ^ 2 ≤ Δ z x y)
    (h1 : ∀ x ∈ Set.Icc x0 x1, s ≤ 1 - x ^ 2)
    (h2 : ∀ x ∈ Set.Icc x0 x1, (x * z - y) * (y * z - x) ≤ P)
    (h3 : ∀ x ∈ Set.Icc x0 x1, -(2 * x * (x * z - y) + z * (1 - x ^ 2)) ≤ B) :
    Curved (fun x => angle z x y) x0 x1 (P / (s * d ^ 3) + B / (s ^ 2 * d)) := by
  have p : ∀ x ∈ Set.Icc x0 x1, 0 < Δ z x y := fun x h => (pow_pos hd 2).trans_le (hD x h)
  have q : ∀ x ∈ Set.Icc x0 x1, x ^ 2 < 1 := fun x h => by linarith [h1 x h]
  exact curved_of_deriv hx (fun x h => angle_off (q x h) hy (p x h)) (fun x h => second_off (q x h) (p x h))
    fun x h => off_le hd (hD x h) hs (h1 x h) hP hB (h2 x h) (h3 x h)

/-- The angle sum, symmetric in the three products. -/
def asum (x y z : ℝ) : ℝ := angle x y z + angle y x z + angle z x y
theorem asum_swap (x y z : ℝ) : asum y x z = asum x y z := by
  unfold asum; rw [angle_swap z x y]; ring
theorem asum_rot (x y z : ℝ) : asum z x y = asum x y z := by
  unfold asum; rw [angle_swap x y z, angle_swap y x z]; ring

/-- Lower bound `ν` for minus the second derivative of the angle sum. -/
theorem asum_curved {x0 x1 y z ν : ℝ} (hx : x0 < x1) (hy : y ^ 2 < 1) (hz : z ^ 2 < 1)
    (hD : ∀ x ∈ Set.Icc x0 x1, 0 < Δ x y z) (h1 : ∀ x ∈ Set.Icc x0 x1, x ^ 2 < 1)
    (hν : ∀ x ∈ Set.Icc x0 x1, ν * (1 + x) ^ 2 ≤
      ((y + z) * Δ x y z + (1 + x - y - z) * (x - y * z) * (1 + x)) / (Δ x y z * √(Δ x y z))) :
    Curved (fun x => asum x y z) x0 x1 (-ν) := by
  have e1 : ∀ x, Δ y x z = Δ x y z := fun x => by unfold Δ; ring
  have e2 : ∀ x, Δ z x y = Δ x y z := fun x => by unfold Δ; ring
  refine curved_of_deriv hx
    (fun x h => ((angle_own hy hz (hD x h)).add (angle_off (h1 x h) hz ((e1 x).symm ▸ hD x h))).add
      (angle_off (h1 x h) hy ((e2 x).symm ▸ hD x h)))
    (fun x h => ((second_own (hD x h)).add (second_off (h1 x h) ((e1 x).symm ▸ hD x h))).add
      (second_off (h1 x h) ((e2 x).symm ▸ hD x h))) fun x h => ?_
  have v := hν x h
  have l := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (h1 x h))
  have p1 : 0 < 1 + x := by linarith [l.1]
  have p2 : 0 < 1 - x := by linarith [l.2]
  have Dp := hD x h
  rw [e1, e2]
  have rp := sqrt_pos.mpr Dp
  have f : (y * z - x) / (Δ x y z * √(Δ x y z)) +
      ((x * y - z) * (z * y - x) * (1 - x ^ 2) - (2 * x * (x * y - z) + y * (1 - x ^ 2)) * Δ x y z) /
        ((1 - x ^ 2) ^ 2 * (Δ x y z * √(Δ x y z))) +
      ((x * z - y) * (y * z - x) * (1 - x ^ 2) - (2 * x * (x * z - y) + z * (1 - x ^ 2)) * Δ x y z) /
        ((1 - x ^ 2) ^ 2 * (Δ x y z * √(Δ x y z))) =
      -(((y + z) * Δ x y z + (1 + x - y - z) * (x - y * z) * (1 + x)) / (Δ x y z * √(Δ x y z)) / (1 + x) ^ 2) := by
    have s : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [s]
    generalize Δ x y z = D at *
    generalize √D = r at *
    field_simp
    ring
  rw [f, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  exact v

/-- Two ways to verify the hypothesis of `asum_curved`. -/
theorem sum_good {a D n m e a0 m0 : ℝ} (h0 : 0 < D) (he : 0 < e) (hD : D ≤ e ^ 2) (ha : 0 ≤ a0) (ha' : a0 ≤ a)
    (hm : 0 ≤ m0) (hm' : m0 ≤ n * m) : (a0 * e ^ 2 + m0) / e ^ 3 ≤ (a * D + n * m) / (D * √D) := by
  have rp := sqrt_pos.mpr h0
  have r : √D ≤ e := (sqrt_le_sqrt hD).trans (sqrt_sq he.le).le
  have q : D * √D ≤ e ^ 3 := by
    calc D * √D ≤ e ^ 2 * e := mul_le_mul hD r rp.le (by positivity)
      _ = e ^ 3 := by ring
  have t : a0 * e ^ 2 / e ^ 3 = a0 / e := by field_simp
  have t' : a * D / (D * √D) = a / √D := by field_simp
  rw [add_div, add_div, t, t']
  exact add_le_add (div_le_div₀ (ha.trans ha') ha' rp r) (div_le_div₀ (hm.trans hm') hm' (by positivity) q)

theorem sum_bad {a D n m e d a0 m0 : ℝ} (hd : 0 < d) (hdD : d ^ 2 ≤ D) (he : 0 < e) (hD : D ≤ e ^ 2)
    (ha : 0 ≤ a0) (ha' : a0 ≤ a) (hm : 0 ≤ m0) (hm' : -m0 ≤ n * m) :
    a0 / e - m0 / d ^ 3 ≤ (a * D + n * m) / (D * √D) := by
  have h0 : 0 < D := (pow_pos hd 2).trans_le hdD
  have rp := sqrt_pos.mpr h0
  have r : √D ≤ e := (sqrt_le_sqrt hD).trans (sqrt_sq he.le).le
  have r' := sqrt_ge hd hdD
  have q : d ^ 3 ≤ D * √D := by
    calc d ^ 3 = d ^ 2 * d := by ring
      _ ≤ D * √D := mul_le_mul hdD r' hd.le h0.le
  have t : a * D / (D * √D) = a / √D := by field_simp
  rw [add_div, t]
  have u : -(m0 / d ^ 3) ≤ n * m / (D * √D) := by
    calc -(m0 / d ^ 3) ≤ -(m0 / (D * √D)) := neg_le_neg (div_le_div_of_nonneg_left hm (pow_pos hd 3) q)
      _ = -m0 / (D * √D) := (neg_div _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right hm' (by positivity)
  have v := div_le_div₀ (ha.trans ha') ha' rp r
  linarith

end T21.Face
#print axioms T21.Face.asum_curved
#print axioms T21.Face.angle_curved_off
#print axioms T21.Face.sum_good
#print axioms T21.Face.sum_bad
