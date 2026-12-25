import T21.TwoTri
import T21.TwoCap

/-! Lists of 16 integers as coefficients of series; a lower bound for `r / √(4 - r²)`. -/
noncomputable section
namespace T21.Two
open Finset Zonal

theorem tab_length (n : ℕ) (f : ℕ → ℤ) : (tab n f).length = n := by simp [tab]

theorem tab_getD {n l : ℕ} (hl : l < n) (f : ℕ → ℤ) : (tab n f).getD l 0 = f l := by
  simp [tab, List.getD_eq_getElem?_getD, hl]

theorem serD_tab (f : ℕ → ℤ) (t : ℝ) :
    serD 0 (tab 16 f) t = f 0 + ∑ l ∈ Icc 1 15, (f l : ℝ) * P l t := by
  rw [serD, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num),
    show Zonal.D 0 0 t = 1 from P_zero t, mul_one]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]; rfl

theorem sumI_tab (f : ℕ → ℤ) : (sumI (tab 16 f) : ℝ) = f 0 + ∑ l ∈ Icc 1 15, (f l : ℝ) := by
  rw [sumI_eq, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num)]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]

theorem rad_low {r : ℝ} (r0 : 0 < r) (r2 : r < 2) :
    (1024 * r + 128 * r^3 + 24 * r^5 + 5 * r^7) / 2048 ≤ r / √(4 - r^2) := by
  have p : 0 < 4 - r^2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  have b : (1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2) ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt p.le]
    have e : ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048)^2 * (4 - r^2) =
        1 - (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by ring
    rw [e]
    have : 0 ≤ (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by positivity
    linarith
  calc _ = r * ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2)) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left b r0.le
    _ = r := mul_one r

theorem serD_16 {h : List ℤ} (hh : h.length = 16) (t : ℝ) :
    serD 0 h t = h.getD 0 0 + ∑ l ∈ Icc 1 15, (h.getD l 0 : ℝ) * P l t := by
  rw [serD, hh, sum_range_succ', sum_Icc_shift, add_comm, show Zonal.D 0 0 t = 1 from P_zero t, mul_one]
  exact congrArg _ (sum_congr rfl fun l _ => rfl)

theorem sumI_16 {h : List ℤ} (hh : h.length = 16) : (sumI h : ℝ) = ∑ l ∈ range 16, (h.getD l 0 : ℝ) := by
  rw [sumI_eq, hh]


end T21.Two
