import T21.QuadA
import T21.QuadPoly

/-! # Local variables of a box, Gram determinants of three and four unit vectors -/
noncomputable section
namespace T21.Quad
open Finset K
open scoped RealInnerProductSpace

/-- The box with the list `L` of 210 windows of `10^6 (1 + t)`. -/
def bx (L : List (ℕ × ℕ)) : Box :=
  ⟨fun i j => ((L.getD (pno i j) (0, 0)).1 : ℤ) - 1000000, fun i j => ((L.getD (pno i j) (0, 0)).2 : ℤ) - 1000000⟩
/-- All windows are intervals in `[-1, 1]`. -/
def boxOk (L : List (ℕ × ℕ)) : Bool := Nat.beq L.length 210 && L.all fun p => Nat.blt p.1 p.2 && Nat.ble p.2 2000000

def lb (i : ℕ) : Label := Fin.ofNat 21 i
theorem lb_val {i : ℕ} (h : i < 21) : (lb i).val = i := Nat.mod_eq_of_lt h
theorem lb_ne {i j : ℕ} (hi : i < 21) (hj : j < 21) (h : i ≠ j) : lb i ≠ lb j := fun e => h (by rw [← lb_val hi, ← lb_val hj, e])

theorem pno_lt : ∀ i < 21, ∀ j < 21, i < j → pno i j < 210 := by decide
theorem win_ok {L : List (ℕ × ℕ)} (h : boxOk L = true) {i j : ℕ} (hij : i < j) (hj : j < 21) :
    (L.getD (pno i j) (0, 0)).1 < (L.getD (pno i j) (0, 0)).2 ∧ (L.getD (pno i j) (0, 0)).2 ≤ 2000000 := by
  simp only [boxOk, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  have l : pno i j < L.length := by rw [Nat.eq_of_beq_eq_true h.1]; exact pno_lt i (hij.trans hj) j hj hij
  rw [List.getD_eq_getElem _ _ l]
  exact h.2 _ (List.getElem_mem l)

/-- local variable of the pair of labels `i, j` -/
def xn (L : List (ℕ × ℕ)) (Y : Config) (i j : ℕ) : ℝ := (bx L).x Y (lb i) (lb j)
theorem xn_comm (L : List (ℕ × ℕ)) (Y : Config) (i j : ℕ) : xn L Y i j = xn L Y j i := (bx L).x_comm Y _ _
def tn (Y : Config) (i j : ℕ) : ℝ := ⟪Y (lb i), Y (lb j)⟫

theorem lohi {L : List (ℕ × ℕ)} {i j : ℕ} (hij : i < j) (hj : j < 21) :
    (bx L).lo (lb i) (lb j) = ((L.getD (pno i j) (0, 0)).1 : ℤ) - 1000000 ∧ (bx L).hi (lb i) (lb j) = ((L.getD (pno i j) (0, 0)).2 : ℤ) - 1000000 := by
  simp only [Box.lo, Box.hi, lb_val hj, lb_val (hij.trans hj), min_eq_left hij.le, max_eq_right hij.le]; exact ⟨rfl, rfl⟩

theorem xn_spec {L : List (ℕ × ℕ)} (h : boxOk L = true) {Y : Config} (hY : (bx L).Mem Y) {i j : ℕ} (hij : i < j) (hj : j < 21) :
    |xn L Y i j| ≤ 1 ∧ ((L.getD (pno i j) (0, 0)).1 + (L.getD (pno i j) (0, 0)).2 - 2000000 : ℝ)
      + ((L.getD (pno i j) (0, 0)).2 - (L.getD (pno i j) (0, 0)).1) * xn L Y i j = 2000000 * tn Y i j := by
  have w := win_ok h hij hj
  have e := lohi (L := L) hij hj
  have m := hY.2 (lb i) (lb j) (lb_ne (hij.trans hj) hj hij.ne)
  rw [e.1, e.2] at m
  simp only [xn, Box.x, Box.loc, e.1, e.2, tn]
  generalize (L.getD (pno i j) (0, 0)).1 = p at *
  generalize (L.getD (pno i j) (0, 0)).2 = q at *
  generalize ⟪Y (lb i), Y (lb j)⟫ = t at *
  have hpq : (p : ℝ) < q := by exact_mod_cast w.1
  push_cast at m ⊢
  have d : (0 : ℝ) < (q - 1000000) - (p - 1000000) := by linarith
  constructor
  · rw [abs_le, le_div_iff₀ d, div_le_iff₀ d]; constructor <;> linarith
  · field_simp; ring
theorem xn_abs {L : List (ℕ × ℕ)} (h : boxOk L = true) {Y : Config} (hY : (bx L).Mem Y) {i j : ℕ} (hi : i < 21) (hj : j < 21) (hij : i ≠ j) :
    |xn L Y i j| ≤ 1 := by
  rcases lt_or_gt_of_ne hij with e | e
  · exact (xn_spec h hY e hj).1
  · rw [xn_comm]; exact (xn_spec h hY e hi).1

/-! ### Determinants -/
section
variable {A : Type*} [CommRing A]
def d3 (u v w : A) : A := 8000000000000000000 + 2 * (u * v * w) - 2000000 * (u * u + v * v + w * w)
def d4 (a b c d e f : A) : A :=
  16000000000000000000000000 - 4000000000000 * (a * a + b * b + c * c + d * d + e * e + f * f)
    + 4000000 * (a * b * d + a * c * e + b * c * f + d * e * f)
    + ((a * f) * (a * f) + (b * e) * (b * e) + (c * d) * (c * d) - 2 * ((a * f) * (c * d) + (a * f) * (b * e) + (b * e) * (c * d)))
theorem map_d3 {R : Type*} [CommRing R] (φ : A →+* R) (u v w : A) : φ (d3 u v w) = d3 (φ u) (φ v) (φ w) := by simp [d3, map_ofNat φ]
theorem map_d4 {R : Type*} [CommRing R] (φ : A →+* R) (a b c d e f : A) : φ (d4 a b c d e f) = d4 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by simp [d4, map_ofNat φ]
end
theorem det3Z_eq (u v w : ℤ) : det3Z u v w = d3 u v w := rfl
theorem det4Z_eq (a b c d e f : ℤ) : det4Z a b c d e f = d4 a b c d e f := rfl

theorem d3_nonneg {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ d3 (2000000 * ⟪x, y⟫) (2000000 * ⟪x, z⟫) (2000000 * ⟪y, z⟫) := by
  have h := real_inner_mul_inner_self_le (y - ⟪x, y⟫ • x) (z - ⟪x, z⟫ • x)
  have nx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have ny : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have nz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, nx, ny, nz, real_inner_comm x y, real_inner_comm x z] at h
  rw [d3]
  nlinarith [h]

theorem d4_zero {x : Fin 4 → V} (hx : ∀ i, ‖x i‖ = 1) :
    d4 (2000000 * ⟪x 0, x 1⟫) (2000000 * ⟪x 0, x 2⟫) (2000000 * ⟪x 0, x 3⟫) (2000000 * ⟪x 1, x 2⟫) (2000000 * ⟪x 1, x 3⟫) (2000000 * ⟪x 2, x 3⟫) = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if h : j.val < 3 then x i ⟨j.val, h⟩ else 0
  have h0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 3 fun i => by simp [M]
  have hM : M * M.transpose = Matrix.of fun i j => ⟪x j, x i⟫ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Zonal.point_dot]
    simp [M]; ring
  have h1 : (Matrix.of fun i j => ⟪x j, x i⟫ : Matrix (Fin 4) (Fin 4) ℝ).det = 0 := by rw [← hM, Matrix.det_mul, h0, zero_mul]
  rw [Matrix.det_succ_row_zero] at h1
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove] at h1
  simp [hx, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3), real_inner_comm (x 1) (x 2),
    real_inner_comm (x 1) (x 3), real_inner_comm (x 2) (x 3)] at h1
  rw [d4]
  linear_combination 16000000000000000000000000 * h1
end T21.Quad
