import T21.TwoPairReal
import T21.TwoGram
import T21.TwoCap

/-! A minimizer has no pair of points which a pair certificate excludes. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

def PairRow.a (r : PairRow) : ℕ → ℤ
  | 0 => r.a0
  | 1 => r.a1
  | 2 => r.a2
  | _ => r.a3
def PairRow.b (r : PairRow) : ℕ → ℤ
  | 0 => r.b0
  | 1 => r.b1
  | 2 => r.b2
  | _ => r.b3
def row0 : PairRow := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

section
variable (D : PairData) (t : ℝ)
/-- Distances of `t` from the ends of its interval. -/
def xa : ℝ := D.Dt * t - D.a
def xb : ℝ := D.b - D.Dt * t
def rowAt (l : ℕ) : PairRow := D.rows.getD (l - 1) row0
/-- The shifts, the force coefficient, the minorant and the series of the certificate. -/
def shv (l k : ℕ) : ℝ := ((rowAt D l).a k * xb D t + (rowAt D l).b k * xa D t) / (D.S * (D.b - D.a))
def fcv : ℝ := (D.cA * xb D t + D.cB * xa D t) / (D.S * (D.b - D.a))
def kpv : ℝ := (∑ m ∈ range 5, bw (xa D t) (xb D t) m * D.kap.getD m 0) / (D.S * (D.b - D.a) ^ 4)
def pv : ℕ → ℝ := coefs D.S (D.p0 :: D.rows.map PairRow.p)
def rhv (l : ℕ) : ℝ := ((rowAt D l).rho : ℝ) / D.R
end

theorem getD_map0 {f : PairRow → ℤ} (h : f row0 = 0) (l : List PairRow) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i row0) := by rw [← h, List.getD_map]

theorem al_value {G : Grid} {D : PairData} (h : readsOk G D) (hD : D.rows.length = 15) (k : ℕ) (hk : k < 4) (r : ℝ) :
    al G D k r = 4398046511104 * ∑ l ∈ Icc 1 15, ((rowAt D l).a k : ℝ) * Zonal.D l k (1 - r ^ 2 / 2) := by
  obtain ⟨hX, h⟩ := h
  interval_cases k
  · refine (shift_ev hX PairRow.a0 hD 0 (by norm_num) (h (PairRow.a0, 0) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.a0) rfl]; rfl
  · refine (shift_ev hX PairRow.a1 hD 1 (by norm_num) (h (PairRow.a1, 1) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.a1) rfl]; rfl
  · refine (shift_ev hX PairRow.a2 hD 2 (by norm_num) (h (PairRow.a2, 2) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.a2) rfl]; rfl
  · refine (shift_ev hX PairRow.a3 hD 3 (by norm_num) (h (PairRow.a3, 3) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.a3) rfl]; rfl

theorem bl_value {G : Grid} {D : PairData} (h : readsOk G D) (hD : D.rows.length = 15) (k : ℕ) (hk : k < 4) (r : ℝ) :
    bl G D k r = 4398046511104 * ∑ l ∈ Icc 1 15, ((rowAt D l).b k : ℝ) * Zonal.D l k (1 - r ^ 2 / 2) := by
  obtain ⟨hX, h⟩ := h
  interval_cases k
  · refine (shift_ev hX PairRow.b0 hD 0 (by norm_num) (h (PairRow.b0, 0) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.b0) rfl]; rfl
  · refine (shift_ev hX PairRow.b1 hD 1 (by norm_num) (h (PairRow.b1, 1) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.b1) rfl]; rfl
  · refine (shift_ev hX PairRow.b2 hD 2 (by norm_num) (h (PairRow.b2, 2) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.b2) rfl]; rfl
  · refine (shift_ev hX PairRow.b3 hD 3 (by norm_num) (h (PairRow.b3, 3) (by simp)) r).trans ?_
    simp only [getD_map0 (f := PairRow.b3) rfl]; rfl

/-- One half of the inequality of a free point, times `r^3`. -/
def half (D : PairData) (t r s : ℝ) : ℝ :=
  r ^ 2 + fcv D t * ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) +
    r ^ 3 * (pull 15 (shv D t) t (1 - r ^ 2 / 2) (1 - s ^ 2 / 2) + kpv D t / 2)

theorem layers_half {G : Grid} {D : PairData} (h : readsOk G D) (hD : D.rows.length = 15) (hS : D.S ≠ 0)
    (hL : D.b - D.a ≠ 0) (t r s : ℝ) :
    ∑ m ∈ range 5, bw (xa D t) (xb D t) m * qv (layerR G D m r) s =
      32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * half D t r s := by
  have S0 : (D.S : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hS
  have L0 : (D.b : ℝ) - D.a ≠ 0 := by exact_mod_cast hL
  rw [layers_value G D r s t (xa D t) (xb D t) rfl rfl, Zr_t, Zr_t]
  have K : (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (D.kap.getD m 0 : ℝ)) = kpv D t * (D.S * (D.b - D.a) ^ 4) := by
    rw [kpv, div_mul_cancel₀ _ (by positivity)]
  have C : D.cA * xb D t + D.cB * xa D t = fcv D t * (D.S * (D.b - D.a)) := by
    rw [fcv, div_mul_cancel₀ _ (by positivity)]
  have B : xb D t + xa D t = D.b - D.a := by rw [xa, xb]; ring
  have N : ∀ k < 4, xb D t * al G D k r + xa D t * bl G D k r =
      4398046511104 * (D.S * (D.b - D.a)) * ∑ l ∈ Icc 1 15, shv D t l k * Zonal.D l k (1 - r ^ 2 / 2) := by
    intro k hk
    have T : ∀ l, shv D t l k * (D.S * (D.b - D.a)) = (rowAt D l).a k * xb D t + (rowAt D l).b k * xa D t := by
      intro l; rw [shv, div_mul_cancel₀ _ (by positivity)]
    have T' : ∑ l ∈ Icc 1 15, (D.S * (D.b - D.a) : ℝ) * (shv D t l k * Zonal.D l k (1 - r ^ 2 / 2)) =
        ∑ l ∈ Icc 1 15, (xb D t * ((rowAt D l).a k * Zonal.D l k (1 - r ^ 2 / 2)) +
          xa D t * ((rowAt D l).b k * Zonal.D l k (1 - r ^ 2 / 2))) :=
      sum_congr rfl fun l _ => by linear_combination (Zonal.D l k (1 - r ^ 2 / 2)) * T l
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at T'
    rw [al_value h hD k hk, bl_value h hD k hk]
    linear_combination -4398046511104 * T'
  have n0 := N 0 (by norm_num)
  have n1 := N 1 (by norm_num)
  have n2 := N 2 (by norm_num)
  have n3 := N 3 (by norm_num)
  have Q : pull 15 (shv D t) t (1 - r ^ 2 / 2) (1 - s ^ 2 / 2) = ∑ k ∈ range 4,
      (∑ l ∈ Icc 1 15, shv D t l k * Zonal.D l k (1 - r ^ 2 / 2)) *
        facT k ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) := by
    rw [pull, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun l _ => by ring
  rw [half, Q, K]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  generalize facT 0 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) = f0
  generalize facT 1 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) = f1
  generalize facT 2 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) = f2
  generalize facT 3 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) = f3
  generalize (1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2) = w at *
  linear_combination 32 * (D.b - D.a : ℝ) ^ 3 * (3 * D.Dt ^ 3) *
    (4398046511104 * D.S * r ^ 2 * B + 4398046511104 * w * C + r ^ 3 * (f0 * n0 + f1 * n1 + f2 * n2 + f3 * n3))

/-- The inequality for one free point. -/
theorem free_point {G : Grid} {D : PairData} (h : ∀ m < 5, pairFree G D m = true) (hD : D.rows.length = 15)
    (hS : 0 < D.S) (hT : 0 < D.Dt) (hL : D.a < D.b) {t : ℝ} (ta : 0 ≤ xa D t) (tb : 0 ≤ xb D t) {r s : ℝ}
    (r0 : 0 < r) (s0 : 0 < s) (r1 : (G.a1 : ℝ) ≤ G.d * r) (r2 : G.d * r < G.e) (s1 : (G.a2 : ℝ) ≤ G.d * s)
    (s2 : G.d * s < G.e) :
    0 ≤ freeTerm 15 (shv D t) (fcv D t) t (1 - r ^ 2 / 2) (1 - s ^ 2 / 2) r s + kpv D t := by
  have R := (pairFree_sound (h 0 (by norm_num))).1
  have a := sum_nonneg fun m (hm : m ∈ range 5) =>
    mul_nonneg (bw_nonneg ta tb m) ((pairFree_sound (h m (mem_range.mp hm))).2 r s r1 r2 s1 s2)
  have e : ∑ m ∈ range 5, bw (xa D t) (xb D t) m *
      (s ^ 3 * ((layerR G D m r).a0 + (layerR G D m r).a1 * s ^ 2 + (layerR G D m r).a2 * s ^ 4 + (layerR G D m r).a3 * s ^ 6) +
      r ^ 3 * ((layerR G D m s).a0 + (layerR G D m s).a1 * r ^ 2 + (layerR G D m s).a2 * r ^ 4 + (layerR G D m s).a3 * r ^ 6)) =
      s ^ 3 * ∑ m ∈ range 5, bw (xa D t) (xb D t) m * qv (layerR G D m r) s +
      r ^ 3 * ∑ m ∈ range 5, bw (xa D t) (xb D t) m * qv (layerR G D m s) r := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by simp only [qv]; ring
  rw [e, layers_half R hD hS.ne' (sub_ne_zero.mpr hL.ne'), layers_half R hD hS.ne' (sub_ne_zero.mpr hL.ne')] at a
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have T0 : (0 : ℝ) < D.Dt := Int.cast_pos.mpr hT
  have L0 : (0 : ℝ) < D.b - D.a := by have : (D.a : ℝ) < D.b := Int.cast_lt.mpr hL; linarith
  have f : s ^ 3 * (32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * half D t r s) +
      r ^ 3 * (32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * half D t s r) =
      (32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * (r ^ 3 * s ^ 3)) *
        (freeTerm 15 (shv D t) (fcv D t) t (1 - r ^ 2 / 2) (1 - s ^ 2 / 2) r s + kpv D t) := by
    simp only [half, freeTerm]
    field_simp
    ring
  rw [f] at a
  exact nonneg_of_mul_nonneg_right a (by positivity)

theorem freeTerm_symm (N : ℕ) (h : ℕ → ℕ → ℝ) (c t u v r s : ℝ) :
    freeTerm N h c t u v r s = freeTerm N h c t v u s r := by simp only [freeTerm]; ring

end T21.Two
