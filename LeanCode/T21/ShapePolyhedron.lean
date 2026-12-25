import T21.ShapeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The polyhedron of the configuration

This file proves that the convex hull of `X(p)` has the 21 points of the configuration as vertices,
the 57 edges of the list `edges` and, as faces, the 38 triangles of the list `triangles`
(`T21.Shape.polyhedron`). The proof uses only that the ten parameters differ by at most `10⁻⁵`
from the decimal numbers `p₁`.

1. The table `Z` contains the coordinates of the 21 points, multiplied by `1000` and rounded. The
   coordinates of `X(p)`, multiplied by `1000`, differ from it by at most `1` (`near`).
2. The orientation of four points `i`, `j`, `k`, `l` is the determinant of the differences
   `j - i`, `k - i`, `l - i`. The integer `lower i j k l` is computed from the table and is a lower
   bound for `10 ^ 9` times this number (`orient_pos`).
3. For each of the 38 triangles all other points lie on one side of its plane, so that it is a face.
   Every edge and every point is the intersection of two of the triangles, and the sum of two
   supporting functions belongs to the intersection of two faces.
4. If `i` and `j` do not form an edge, then `j - i` is a combination with positive coefficients of
   three linearly independent differences `p - i`, `q - i`, `r - i`; the coefficients are quotients
   of orientations. So no face contains `i` and `j`. Three points of which every two form an edge
   form one of the 38 triangles, and there are no four points of which every two form an edge. So
   there are no other faces.

The facts about the table and about the two lists are finite; the kernel evaluates them.
-/

noncomputable section

namespace T21.Shape

namespace Poly

/-! ## The table of the coordinates -/

/-- The coordinates of the 21 points, multiplied by `1000` and rounded. -/
def Z : Fin 21 → Fin 3 → ℤ :=
  ![![0, 0, 1000], ![0, 699, 715], ![0, -699, 715], ![701, 0, 713], ![-701, 0, 713],
    ![661, 664, 349], ![661, -664, 349], ![-661, 664, 349], ![-661, -664, 349], ![997, 0, -73],
    ![-997, 0, -73], ![0, 998, -69], ![0, -998, -69], ![654, 637, -407], ![654, -637, -407],
    ![-654, 637, -407], ![-654, -637, -407], ![0, 568, -823], ![0, -568, -823], ![529, 0, -849],
    ![-529, 0, -849]]

/-- Bounds for `1 / √N`. -/
theorem inv_sqrt_bounds {N lo hi : ℝ} (hN : 0 < N) (hhi : 0 ≤ hi) (h1 : lo ^ 2 * N ≤ 1)
    (h2 : 1 ≤ hi ^ 2 * N) : lo ≤ (√N)⁻¹ ∧ (√N)⁻¹ ≤ hi := by
  rw [← Real.sqrt_inv]
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨hhi, ?_⟩⟩
  · rw [← one_div, le_div_iff₀ hN]
    exact h1
  · rw [← one_div, div_le_iff₀ hN]
    exact h2

/-- Bounds for a product of two numbers in intervals of nonnegative numbers. -/
theorem mul_bounds {r t r₀ r₁ t₀ t₁ : ℝ} (hr : r₀ ≤ r ∧ r ≤ r₁) (ht : t₀ ≤ t ∧ t ≤ t₁)
    (r0 : 0 ≤ r₀) (t0 : 0 ≤ t₀) : r₀ * t₀ ≤ r * t ∧ r * t ≤ r₁ * t₁ :=
  ⟨mul_le_mul hr.1 ht.1 t0 (r0.trans hr.1),
    mul_le_mul hr.2 ht.2 (t0.trans ht.1) (r0.trans (hr.1.trans hr.2))⟩

set_option maxHeartbeats 1000000 in
/-- The coordinates of `X(p)`, multiplied by `1000`, differ from the table by at most `1`. -/
theorem near {p : Fin 10 → ℝ} (hp : ∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 5) (i : Fin 21) (k : Fin 3) :
    |1000 * X p i k - Z i k| ≤ 1 := by
  -- the absolute values of the ten parameters
  have h0 : 0.976548 ≤ p 0 ∧ p 0 ≤ 0.976568 := by
    have h := abs_le.1 (show |p 0 - 0.976558| ≤ 1 / 10 ^ 5 from hp 0)
    constructor <;> linarith [h.1, h.2]
  have h1 : 0.983684 ≤ p 1 ∧ p 1 ≤ 0.983704 := by
    have h := abs_le.1 (show |p 1 - 0.983694| ≤ 1 / 10 ^ 5 from hp 1)
    constructor <;> linarith [h.1, h.2]
  have h2 : 1.004486 ≤ p 2 ∧ p 2 ≤ 1.004506 := by
    have h := abs_le.1 (show |p 2 - 1.004496| ≤ 1 / 10 ^ 5 from hp 2)
    constructor <;> linarith [h.1, h.2]
  have h3 : 0.527665 ≤ p 3 ∧ p 3 ≤ 0.527685 := by
    have h := abs_le.1 (show |p 3 - 0.527675| ≤ 1 / 10 ^ 5 from hp 3)
    constructor <;> linarith [h.1, h.2]
  have h4 : 0.073084 ≤ -p 4 ∧ -p 4 ≤ 0.073104 := by
    have h := abs_le.1 (show |p 4 - (-0.073094)| ≤ 1 / 10 ^ 5 from hp 4)
    constructor <;> linarith [h.1, h.2]
  have h5 : 0.069298 ≤ -p 5 ∧ -p 5 ≤ 0.069318 := by
    have h := abs_le.1 (show |p 5 - (-0.069308)| ≤ 1 / 10 ^ 5 from hp 5)
    constructor <;> linarith [h.1, h.2]
  have h6 : 0.973864 ≤ p 6 ∧ p 6 ≤ 0.973884 := by
    have h := abs_le.1 (show |p 6 - 0.973874| ≤ 1 / 10 ^ 5 from hp 6)
    constructor <;> linarith [h.1, h.2]
  have h7 : 0.621330 ≤ -p 7 ∧ -p 7 ≤ 0.621350 := by
    have h := abs_le.1 (show |p 7 - (-0.621340)| ≤ 1 / 10 ^ 5 from hp 7)
    constructor <;> linarith [h.1, h.2]
  have h8 : 0.690814 ≤ p 8 ∧ p 8 ≤ 0.690834 := by
    have h := abs_le.1 (show |p 8 - 0.690824| ≤ 1 / 10 ^ 5 from hp 8)
    constructor <;> linarith [h.1, h.2]
  have h9 : 0.623160 ≤ p 9 ∧ p 9 ≤ 0.623180 := by
    have h := abs_le.1 (show |p 9 - 0.623170| ≤ 1 / 10 ^ 5 from hp 9)
    constructor <;> linarith [h.1, h.2]
  have s0 := mul_bounds h0 h0 (by norm_num) (by norm_num)
  have s1 := mul_bounds h1 h1 (by norm_num) (by norm_num)
  have s2 := mul_bounds h2 h2 (by norm_num) (by norm_num)
  have s3 := mul_bounds h3 h3 (by norm_num) (by norm_num)
  have s4 := mul_bounds h4 h4 (by norm_num) (by norm_num)
  have s5 := mul_bounds h5 h5 (by norm_num) (by norm_num)
  have s6 := mul_bounds h6 h6 (by norm_num) (by norm_num)
  have s7 := mul_bounds h7 h7 (by norm_num) (by norm_num)
  have s8 := mul_bounds h8 h8 (by norm_num) (by norm_num)
  have s9 := mul_bounds h9 h9 (by norm_num) (by norm_num)
  -- the squares of the eight lengths that depend on the parameters
  obtain ⟨A, hA⟩ : ∃ A, A = p 0 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = p 1 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = p 2 ^ 2 + p 3 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = p 4 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = p 5 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = p 6 ^ 2 + p 7 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = p 8 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = p 9 ^ 2 + 1 := ⟨_, rfl⟩
  have A1 : p 0 ^ 2 + 1 = A := hA.symm
  have B1 : p 1 ^ 2 + 1 = B := hB.symm
  have C1 : 1 + p 2 ^ 2 + p 3 ^ 2 = C := by rw [hC]; ring
  have D1 : 1 + p 4 ^ 2 = D := by rw [hD]; ring
  have F1 : 1 + p 5 ^ 2 = F := by rw [hF]; ring
  have G1 : 1 + p 6 ^ 2 + p 7 ^ 2 = G := by rw [hG]; ring
  have H1 : p 8 ^ 2 + 1 = H := hH.symm
  have K1 : p 9 ^ 2 + 1 = K := hK.symm
  have A2 : 1.9536 ≤ A ∧ A ≤ 1.9537 := by
    rw [hA]; constructor <;> linarith [s0.1, s0.2]
  have B2 : 1.9676 ≤ B ∧ B ≤ 1.9677 := by
    rw [hB]; constructor <;> linarith [s1.1, s1.2]
  have C2 : 2.2874 ≤ C ∧ C ≤ 2.2875 := by
    rw [hC]; constructor <;> linarith [s2.1, s2.2, s3.1, s3.2]
  have D2 : 1.0053 ≤ D ∧ D ≤ 1.0054 := by
    rw [hD]; constructor <;> linarith [s4.1, s4.2]
  have F2 : 1.0048 ≤ F ∧ F ≤ 1.0049 := by
    rw [hF]; constructor <;> linarith [s5.1, s5.2]
  have G2 : 2.3344 ≤ G ∧ G ≤ 2.3346 := by
    rw [hG]; constructor <;> linarith [s6.1, s6.2, s7.1, s7.2]
  have H2 : 1.4772 ≤ H ∧ H ≤ 1.4773 := by
    rw [hH]; constructor <;> linarith [s8.1, s8.2]
  have K2 : 1.3883 ≤ K ∧ K ≤ 1.3884 := by
    rw [hK]; constructor <;> linarith [s9.1, s9.2]
  -- the reciprocal lengths, and the coordinates that depend on the parameters
  have lA := inv_sqrt_bounds (N := A) (lo := 0.7154) (hi := 0.7155) (by linarith [A2.1])
    (by norm_num) (by linarith [A2.2]) (by linarith [A2.1])
  have lB := inv_sqrt_bounds (N := B) (lo := 0.7128) (hi := 0.7130) (by linarith [B2.1])
    (by norm_num) (by linarith [B2.2]) (by linarith [B2.1])
  have lC := inv_sqrt_bounds (N := C) (lo := 0.6611) (hi := 0.6612) (by linarith [C2.1])
    (by norm_num) (by linarith [C2.2]) (by linarith [C2.1])
  have lD := inv_sqrt_bounds (N := D) (lo := 0.9973) (hi := 0.9974) (by linarith [D2.1])
    (by norm_num) (by linarith [D2.2]) (by linarith [D2.1])
  have lF := inv_sqrt_bounds (N := F) (lo := 0.9975) (hi := 0.9977) (by linarith [F2.1])
    (by norm_num) (by linarith [F2.2]) (by linarith [F2.1])
  have lG := inv_sqrt_bounds (N := G) (lo := 0.6544) (hi := 0.6546) (by linarith [G2.1])
    (by norm_num) (by linarith [G2.2]) (by linarith [G2.1])
  have lH := inv_sqrt_bounds (N := H) (lo := 0.8227) (hi := 0.8228) (by linarith [H2.1])
    (by norm_num) (by linarith [H2.2]) (by linarith [H2.1])
  have lK := inv_sqrt_bounds (N := K) (lo := 0.8486) (hi := 0.8488) (by linarith [K2.1])
    (by norm_num) (by linarith [K2.2]) (by linarith [K2.1])
  have c0 := mul_bounds lA h0 (by norm_num) (by norm_num)
  have c1 := mul_bounds lB h1 (by norm_num) (by norm_num)
  have c2 := mul_bounds lC h2 (by norm_num) (by norm_num)
  have c3 := mul_bounds lC h3 (by norm_num) (by norm_num)
  have c4 := mul_bounds lD h4 (by norm_num) (by norm_num)
  have c5 := mul_bounds lF h5 (by norm_num) (by norm_num)
  have c6 := mul_bounds lG h6 (by norm_num) (by norm_num)
  have c7 := mul_bounds lG h7 (by norm_num) (by norm_num)
  have c8 := mul_bounds lH h8 (by norm_num) (by norm_num)
  have c9 := mul_bounds lK h9 (by norm_num) (by norm_num)
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 hA hB hC hD hF hG hH hK A2 B2 C2 D2 F2 G2 H2 K2 h0 h1 h2 h3 h4
    h5 h6 h7 h8 h9 hp
  norm_num at lA lB lC lD lF lG lH lK c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  obtain ⟨lAb, lAb'⟩ := lA
  obtain ⟨lBb, lBb'⟩ := lB
  obtain ⟨lCb, lCb'⟩ := lC
  obtain ⟨lDb, lDb'⟩ := lD
  obtain ⟨lFb, lFb'⟩ := lF
  obtain ⟨lGb, lGb'⟩ := lG
  obtain ⟨lHb, lHb'⟩ := lH
  obtain ⟨lKb, lKb'⟩ := lK
  obtain ⟨c0b, c0b'⟩ := c0
  obtain ⟨c1b, c1b'⟩ := c1
  obtain ⟨c2b, c2b'⟩ := c2
  obtain ⟨c3b, c3b'⟩ := c3
  obtain ⟨c4b, c4b'⟩ := c4
  obtain ⟨c5b, c5b'⟩ := c5
  obtain ⟨c6b, c6b'⟩ := c6
  obtain ⟨c7b, c7b'⟩ := c7
  obtain ⟨c8b, c8b'⟩ := c8
  obtain ⟨c9b, c9b'⟩ := c9
  rw [abs_le]
  fin_cases i <;> fin_cases k <;>
    simp [X, direction, Z, A1, B1, C1, D1, F1, G1, H1, K1] <;>
    clear A1 B1 C1 D1 F1 G1 H1 K1 <;>
    constructor <;> linarith

/-! ## Orientations -/

/-- The determinant of the matrix with the rows `(x₀, x₁, x₂)`, `(y₀, y₁, y₂)`, `(z₀, z₁, z₂)`. -/
def det (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℝ) : ℝ :=
  x₀ * y₁ * z₂ + x₁ * y₂ * z₀ + x₂ * y₀ * z₁ +
    -x₀ * y₂ * z₁ + -x₁ * y₀ * z₂ + -x₂ * y₁ * z₀

/-- The orientation of the points `i`, `j`, `k`, `l` of `P`. -/
def orient (P : Fin 21 → Point) (i j k l : Fin 21) : ℝ :=
  det (P j 0 - P i 0) (P j 1 - P i 1) (P j 2 - P i 2) (P k 0 - P i 0) (P k 1 - P i 1)
    (P k 2 - P i 2) (P l 0 - P i 0) (P l 1 - P i 1) (P l 2 - P i 2)

/-- A lower bound for a product of three real numbers that differ from the integers `x`, `y`, `z` by
at most `2`. -/
def lowerProd (x y z : ℤ) : ℤ :=
  x * y * z - ((x.natAbs + 2) * (y.natAbs + 2) * (z.natAbs + 2) - x.natAbs * y.natAbs * z.natAbs)

/-- A lower bound for the determinant of a real matrix whose entries differ from the given integers
by at most `2`. -/
def lowerDet (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℤ) : ℤ :=
  lowerProd x₀ y₁ z₂ + lowerProd x₁ y₂ z₀ + lowerProd x₂ y₀ z₁ +
    lowerProd (-x₀) y₂ z₁ + lowerProd (-x₁) y₀ z₂ + lowerProd (-x₂) y₁ z₀

/-- The table `Z` as one natural number, whose digits in base `4096` are the numbers
`Z i k + 1000`. -/
def packed : ℕ :=
  (List.finRange 21).foldr (fun i m => (List.finRange 3).foldr
    (fun k m => 4096 * m + (Z i k + 1000).toNat) m) 0

/-- The entry `Z i k` of the table, read from the number `packed`. -/
def coord (i : Fin 21) (k : Fin 3) : ℤ :=
  ((packed / 2 ^ (12 * (3 * i.val + k.val)) % 4096 : ℕ) : ℤ) - 1000

theorem coord_eq : ∀ i k, coord i k = Z i k := by
  decide +kernel

/-- A lower bound for `10 ^ 9` times the orientation of the points `i`, `j`, `k`, `l`, from the
table. -/
def lower (i j k l : Fin 21) : ℤ :=
  lowerDet (coord j 0 - coord i 0) (coord j 1 - coord i 1) (coord j 2 - coord i 2)
    (coord k 0 - coord i 0) (coord k 1 - coord i 1) (coord k 2 - coord i 2)
    (coord l 0 - coord i 0) (coord l 1 - coord i 1) (coord l 2 - coord i 2)

theorem lowerProd_le {u v w : ℝ} {x y z : ℤ} (hu : |u - x| ≤ 2) (hv : |v - y| ≤ 2)
    (hw : |w - z| ≤ 2) : (lowerProd x y z : ℝ) ≤ u * v * w := by
  have v1 : |v| ≤ |(y : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub v y]
  have w1 : |w| ≤ |(z : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub w z]
  have key : |u * v * w - x * y * z| ≤ (|(x : ℝ)| + 2) * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) -
      |(x : ℝ)| * |(y : ℝ)| * |(z : ℝ)| := by
    calc |u * v * w - x * y * z|
        = |(u - x) * v * w + x * (v - y) * w + x * y * (w - z)| := by congr 1; ring
      _ ≤ |(u - x) * v * w| + |x * (v - y) * w| + |x * y * (w - z)| := abs_add_three _ _ _
      _ = |u - x| * |v| * |w| + |(x : ℝ)| * |v - y| * |w| + |(x : ℝ)| * |(y : ℝ)| * |w - z| := by
        simp only [abs_mul]
      _ ≤ 2 * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) + |(x : ℝ)| * 2 * (|(z : ℝ)| + 2) +
          |(x : ℝ)| * |(y : ℝ)| * 2 := by gcongr
      _ = _ := by ring
  have h := (abs_le.1 key).1
  simp only [lowerProd, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Nat.cast_natAbs, Int.cast_abs, Int.cast_id]
  linarith

/-- If the lower bound from the table is positive, then the orientation is positive. -/
theorem orient_pos {P : Fin 21 → Point} (hP : ∀ i k, |1000 * P i k - Z i k| ≤ 1) {i j k l : Fin 21}
    (h : 0 < lower i j k l) : 0 < orient P i j k l := by
  have e : ∀ p m, |(1000 * P p m - 1000 * P i m) - ((Z p m - Z i m : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    have h1 := abs_le.1 (hP p m)
    have h2 := abs_le.1 (hP i m)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith
  have e' : ∀ p m, |-(1000 * P p m - 1000 * P i m) - ((-(Z p m - Z i m) : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    rw [Int.cast_neg, ← neg_sub', abs_neg]
    exact e p m
  have h0 : (0 : ℝ) < lower i j k l := by exact_mod_cast h
  have t1 := lowerProd_le (e j 0) (e k 1) (e l 2)
  have t2 := lowerProd_le (e j 1) (e k 2) (e l 0)
  have t3 := lowerProd_le (e j 2) (e k 0) (e l 1)
  have t4 := lowerProd_le (e' j 0) (e k 2) (e l 1)
  have t5 := lowerProd_le (e' j 1) (e k 0) (e l 2)
  have t6 := lowerProd_le (e' j 2) (e k 1) (e l 0)
  simp only [lower, lowerDet, coord_eq] at h0
  push_cast only [Int.cast_add] at h0
  have h1 : 0 < 1000 ^ 3 * orient P i j k l := by
    refine h0.trans_le ?_
    rw [orient, det]
    linarith
  exact (mul_pos_iff_of_pos_left (by norm_num)).1 h1

/-! ## Faces of a general family of 21 points -/

theorem inner_eq (u p : Point) : inner ℝ u p = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The normal vector `(P k - P i) × (P j - P i)` of the plane of the points `i`, `j`, `k`. -/
def normal (P : Fin 21 → Point) (i j k : Fin 21) : Point :=
  !₂[(P k 1 - P i 1) * (P j 2 - P i 2) - (P k 2 - P i 2) * (P j 1 - P i 1),
    (P k 2 - P i 2) * (P j 0 - P i 0) - (P k 0 - P i 0) * (P j 2 - P i 2),
    (P k 0 - P i 0) * (P j 1 - P i 1) - (P k 1 - P i 1) * (P j 0 - P i 0)]

theorem inner_normal (P : Fin 21 → Point) (i j k l : Fin 21) :
    inner ℝ (normal P i j k) (P l) = inner ℝ (normal P i j k) (P i) - orient P i j k l := by
  rw [inner_eq, inner_eq, orient, det]
  simp only [normal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- If all other points lie on the positive side of the plane of `i`, `j`, `k`, then `i`, `j`, `k`
form a face. -/
theorem isFace_of_orient {P : Fin 21 → Point} {i j k : Fin 21}
    (h : ∀ l, l = i ∨ l = j ∨ l = k ∨ 0 < orient P i j k l) (ho : ∃ l, 0 < orient P i j k l) :
    IsFace P {i, j, k} := by
  have z1 : orient P i j k i = 0 := by rw [orient, det]; ring
  have z2 : orient P i j k j = 0 := by rw [orient, det]; ring
  have z3 : orient P i j k k = 0 := by rw [orient, det]; ring
  refine ⟨⟨i, by simp⟩, normal P i j k, inner ℝ (normal P i j k) (P i), ?_, fun l => ?_⟩
  · intro hu
    obtain ⟨l, hl⟩ := ho
    have e := inner_normal P i j k l
    rw [hu, inner_zero_left, inner_zero_left] at e
    linarith
  · rw [inner_normal P i j k l]
    have hm : l ∈ ({i, j, k} : Set (Fin 21)) ↔ l = i ∨ l = j ∨ l = k := by simp
    rw [hm]
    rcases h l with rfl | rfl | rfl | hl
    · simp [z1]
    · simp [z2]
    · simp [z3]
    · refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
      rintro (rfl | rfl | rfl) <;> linarith

/-- The intersection of two faces, if it is not empty, is a face: the sum of two supporting
functions supports it. -/
theorem isFace_inter {P : Fin 21 → Point} {S T : Set (Fin 21)} (hS : IsFace P S) (hT : IsFace P T)
    (hne : (S ∩ T).Nonempty) (hu : ∃ i, i ∉ S) : IsFace P (S ∩ T) := by
  obtain ⟨-, u, c, -, h⟩ := hS
  obtain ⟨-, v, d, -, h'⟩ := hT
  refine ⟨hne, u + v, c + d, ?_, fun i => ?_⟩
  · intro h0
    obtain ⟨m, hm, hm'⟩ := hne
    obtain ⟨i, hi⟩ := hu
    have e : ∀ l, inner ℝ u (P l) + inner ℝ v (P l) = 0 := fun l => by
      rw [← inner_add_left, h0, inner_zero_left]
    have e1 := e m
    rw [(h m).2.2 hm, (h' m).2.2 hm'] at e1
    exact hi ((h i).2.1 (le_antisymm (h i).1 (by linarith [e i, (h' i).1])))
  · rw [inner_add_left, Set.mem_inter_iff, ← (h i).2, ← (h' i).2]
    have h1 := (h i).1
    have h2 := (h' i).1
    exact ⟨by linarith, fun e => ⟨by linarith, by linarith⟩, fun e => by rw [e.1, e.2]⟩

/-- If `j - i` is a combination with positive coefficients of the three linearly independent
differences `p - i`, `q - i`, `r - i`, then no face contains `i` and `j`. -/
theorem not_mem_of_orient {P : Fin 21 → Point} {i j p q r : Fin 21} (h0 : 0 < orient P i p q r)
    (h1 : 0 < orient P i j q r) (h2 : 0 < orient P i p j r) (h3 : 0 < orient P i p q j)
    {S : Set (Fin 21)} (hS : IsFace P S) (hi : i ∈ S) (hj : j ∈ S) : False := by
  obtain ⟨-, u, c, hu, h⟩ := hS
  have ei := (h i).2.2 hi
  have ej := (h j).2.2 hj
  have up := (h p).1
  have uq := (h q).1
  have ur := (h r).1
  rw [← ei] at ej up uq ur
  rw [inner_eq, inner_eq] at ej up uq ur
  -- Cramer's rule
  have cr : orient P i j q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P p 0 + u 1 * P p 1 + u 2 * P p 2)) +
      orient P i p j r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P q 0 + u 1 * P q 1 + u 2 * P q 2)) +
      orient P i p q j * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P r 0 + u 1 * P r 1 + u 2 * P r 2)) = 0 := by
    have e : orient P i p q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P j 0 + u 1 * P j 1 + u 2 * P j 2)) = 0 := by rw [ej]; ring
    rw [← e]
    simp only [orient, det]
    ring
  have t1 := mul_nonneg h1.le (sub_nonneg.2 up)
  have t2 := mul_nonneg h2.le (sub_nonneg.2 uq)
  have t3 := mul_nonneg h3.le (sub_nonneg.2 ur)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg t1 t2) t3, add_eq_zero_iff_of_nonneg t1 t2] at cr
  have z1 := (mul_eq_zero.1 cr.1.1).resolve_left h1.ne'
  have z2 := (mul_eq_zero.1 cr.1.2).resolve_left h2.ne'
  have z3 := (mul_eq_zero.1 cr.2).resolve_left h3.ne'
  -- the vector `u` is orthogonal to three linearly independent vectors
  refine hu ?_
  have k0 : orient P i p q r * u 0 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 1 - P i 1) * (P r 2 - P i 2) - (P q 2 - P i 2) * (P r 1 - P i 1)) * z1
      - ((P r 1 - P i 1) * (P p 2 - P i 2) - (P r 2 - P i 2) * (P p 1 - P i 1)) * z2
      - ((P p 1 - P i 1) * (P q 2 - P i 2) - (P p 2 - P i 2) * (P q 1 - P i 1)) * z3
  have k1 : orient P i p q r * u 1 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 2 - P i 2) * (P r 0 - P i 0) - (P q 0 - P i 0) * (P r 2 - P i 2)) * z1
      - ((P r 2 - P i 2) * (P p 0 - P i 0) - (P r 0 - P i 0) * (P p 2 - P i 2)) * z2
      - ((P p 2 - P i 2) * (P q 0 - P i 0) - (P p 0 - P i 0) * (P q 2 - P i 2)) * z3
  have k2 : orient P i p q r * u 2 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 0 - P i 0) * (P r 1 - P i 1) - (P q 1 - P i 1) * (P r 0 - P i 0)) * z1
      - ((P r 0 - P i 0) * (P p 1 - P i 1) - (P r 1 - P i 1) * (P p 0 - P i 0)) * z2
      - ((P p 0 - P i 0) * (P q 1 - P i 1) - (P p 1 - P i 1) * (P q 0 - P i 0)) * z3
  ext m
  fin_cases m
  · exact (mul_eq_zero.1 k0).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k1).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k2).resolve_left h0.ne'

/-! ## The finite facts about the table and the lists

The lists `edges` and `triangles` are coded by natural numbers, so that the kernel finds out quickly
whether a pair or a triple belongs to them. -/

/-- The number with the binary digit `1` at the places in the list `w`. -/
def bits (w : List ℕ) : ℕ := w.foldr (fun j m => 2 ^ j ||| m) 0

theorem testBit_bits (w : List ℕ) (j : ℕ) : (bits w).testBit j = true ↔ j ∈ w := by
  induction w with
  | nil => simp [bits]
  | cons i w ih =>
    change (2 ^ i ||| bits w).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons, eq_comm]

/-- The list `edges` as a number: the pair `(i, j)` has the place `21 i + j`. -/
def edgeBits : ℕ := bits (edges.map fun e => 21 * e.1.val + e.2.val)

/-- The list `triangles` as a number: the triple `(i, j, k)` has the place `441 i + 21 j + k`. -/
def triangleBits : ℕ := bits (triangles.map fun t => 441 * t.1.val + 21 * t.2.1.val + t.2.2.val)

/-- The pair `(i, j)` belongs to the list `edges`. -/
def isEdge (i j : Fin 21) : Bool := edgeBits.testBit (21 * i.val + j.val)

/-- The triple `(i, j, k)` belongs to the list `triangles`. -/
def isTriangle (i j k : Fin 21) : Bool :=
  triangleBits.testBit (441 * i.val + 21 * j.val + k.val)

theorem isEdge_iff (i j : Fin 21) : isEdge i j = true ↔ (i, j) ∈ edges := by
  rw [isEdge, edgeBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q⟩, h, e⟩
    have e' : 21 * p.val + q.val = 21 * i.val + j.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem isTriangle_iff (i j k : Fin 21) : isTriangle i j k = true ↔ (i, j, k) ∈ triangles := by
  rw [isTriangle, triangleBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q, r⟩, h, e⟩
    have e' : 441 * p.val + 21 * q.val + r.val = 441 * i.val + 21 * j.val + k.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    obtain rfl : r = k := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- The three corners of the triangle `t` as a number. -/
def corners (t : Fin 21 × Fin 21 × Fin 21) : ℕ := bits [t.1.val, t.2.1.val, t.2.2.val]

theorem mem_corners (t : Fin 21 × Fin 21 × Fin 21) (l : Fin 21) :
    (corners t).testBit l.val = true ↔ l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 := by
  rw [corners, testBit_bits]
  simp [Fin.ext_iff]

/-- The integer `z` is positive. -/
def isPositive : ℤ → Bool
  | .ofNat n => Nat.blt 0 n
  | .negSucc _ => false

theorem isPositive_iff (z : ℤ) : isPositive z = true ↔ 0 < z := by
  cases z with
  | ofNat n => simp [isPositive]
  | negSucc n => simp [isPositive]

/-- The labels `0, …, 20`. -/
def labels : List (Fin 21) := List.finRange 21

/-- For each of the 38 triangles all other points lie on one side of its plane. -/
theorem triangle_side : ∀ t ∈ triangles,
    (∀ l : Fin 21, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.1 t.2.2 l) ∨
      (∀ l : Fin 21, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.2 t.2.1 l) := by
  have h : (triangles.all fun t =>
      (labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.1 t.2.2 l)) ||
        labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.2 t.2.1 l)) =
      true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, isPositive_iff, labels, List.mem_finRange,
    true_imp_iff] using h

/-- Every triangle leaves out one of the points. -/
theorem triangle_other : ∀ t ∈ triangles, ∃ l : Fin 21, (corners t).testBit l = false := by
  have h : (triangles.all fun t => labels.any fun l => !(corners t).testBit l) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true', labels, List.mem_finRange,
    true_and] using h

/-- Every edge is the intersection of two of the triangles. -/
theorem edge_inter : ∀ e ∈ edges, ∃ s ∈ triangles, ∃ t ∈ triangles,
    corners s &&& corners t = bits [e.1.val, e.2.val] := by
  have h : (edges.all fun e => triangles.any fun s =>
      Nat.beq (corners s &&& bits [e.1.val, e.2.val]) (bits [e.1.val, e.2.val]) &&
        triangles.any fun t => Nat.beq (corners s &&& corners t) (bits [e.1.val, e.2.val])) =
      true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  intro e he
  obtain ⟨s, hs, -, t, ht, h1⟩ := h e he
  exact ⟨s, hs, t, ht, h1⟩

/-- Every point is the intersection of two of the triangles. -/
theorem vertex_inter : ∀ i : Fin 21, ∃ s ∈ triangles, ∃ t ∈ triangles,
    corners s &&& corners t = bits [i.val] := by
  have h : (labels.all fun i => triangles.any fun s => triangles.any fun t =>
      Nat.beq (corners s &&& corners t) (bits [i.val])) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Nat.beq_eq, labels, List.mem_finRange,
    true_imp_iff] using h

/-- The points that form an edge with the point `i`, in their cyclic order around `i`. -/
def neighbours : Fin 21 → List (Fin 21) :=
  ![[1, 3, 2, 4], [0, 3, 5, 11, 7, 4], [0, 3, 6, 12, 8, 4], [0, 1, 5, 9, 6, 2], [0, 1, 7, 10, 8, 2],
    [1, 3, 9, 13, 11], [2, 3, 9, 14, 12], [1, 4, 10, 15, 11], [2, 4, 10, 16, 12],
    [3, 5, 13, 19, 14, 6], [4, 7, 15, 20, 16, 8], [1, 5, 13, 17, 15, 7], [2, 6, 14, 18, 16, 8],
    [5, 9, 19, 17, 11], [6, 9, 19, 18, 12], [7, 10, 20, 17, 11], [8, 10, 20, 18, 12],
    [11, 13, 19, 20, 15], [12, 14, 19, 20, 16], [9, 13, 17, 20, 18, 14], [10, 15, 17, 19, 18, 16]]

/-- If `i < j` do not form an edge, then `j - i` is a combination with positive coefficients of the
differences `p - i`, `q - i`, `r - i` for three neighbours `p`, `q`, `r` of `i`. -/
theorem not_edge : ∀ i j : Fin 21, i < j → isEdge i j = true ∨ ∃ p q r, 0 < lower i p q r ∧
    0 < lower i j q r ∧ 0 < lower i p j r ∧ 0 < lower i p q j := by
  have h : (labels.all fun i => labels.all fun j => !Nat.blt i j || (isEdge i j ||
      (neighbours i).any fun p => (neighbours i).any fun q => isPositive (lower i p q j) &&
        (neighbours i).any fun r => isPositive (lower i j q r) && (isPositive (lower i p j r) &&
          isPositive (lower i p q r)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    isPositive_iff, labels, List.mem_finRange, true_imp_iff] at h
  intro i j hij
  rcases h i j with h | h | ⟨p, -, q, -, h3, r, -, h1, h2, h0⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq] at h
    exact absurd hij h
  · exact Or.inl h
  · exact Or.inr ⟨p, q, r, h0, h1, h2, h3⟩

/-- Three points of which every two form an edge form one of the triangles. -/
theorem three_edges : ∀ e ∈ edges, ∀ k, isEdge e.1 k = true → isEdge e.2 k = true →
    isTriangle e.1 e.2 k = true := by
  have h : (edges.all fun e => labels.all fun k =>
      !(isEdge e.1 k && isEdge e.2 k) || isTriangle e.1 e.2 k) = true := by
    decide +kernel
  intro e he k h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h e he) k (List.mem_finRange k)

/-- There are no four points of which every two form an edge. -/
theorem four_edges : ∀ t ∈ triangles, ∀ l, isEdge t.1 l = true → isEdge t.2.1 l = true →
    isEdge t.2.2 l = false := by
  have h : (triangles.all fun t => labels.all fun l =>
      !(isEdge t.1 l && (isEdge t.2.1 l && isEdge t.2.2 l))) = true := by
    decide +kernel
  intro t ht l h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h t ht) l (List.mem_finRange l)

end Poly

open Poly in
/-- **The polyhedron.** The faces of the convex hull of `X(p)` are the 21 points, the 57 edges and
the 38 triangles of the lists, and no other sets. -/
theorem polyhedron {p : Fin 10 → ℝ} (hp : ∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 5) :
    IsPolyhedron (X p) := by
  have hP := near hp
  generalize X p = P at hP
  -- the 38 triangles are faces
  have tri : ∀ t ∈ triangles, IsFace P {t.1, t.2.1, t.2.2} := by
    intro t ht
    obtain ⟨l, hl⟩ := triangle_other t ht
    rcases triangle_side t ht with h | h
    · refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
    · rw [show ({t.1, t.2.1, t.2.2} : Set (Fin 21)) = {t.1, t.2.2, t.2.1} by rw [Set.pair_comm]]
      refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
  -- so are the nonempty intersections of two of them
  have inter : ∀ s ∈ triangles, ∀ t ∈ triangles, ∀ w : List ℕ,
      corners s &&& corners t = bits w → ∀ S : Set (Fin 21), S.Nonempty →
      (∀ l : Fin 21, l ∈ S ↔ l.val ∈ w) → IsFace P S := by
    intro s hs t ht w h S hne hS
    have e : S = {s.1, s.2.1, s.2.2} ∩ {t.1, t.2.1, t.2.2} := by
      ext l
      rw [hS l, ← testBit_bits, ← h, Nat.testBit_and, Bool.and_eq_true, mem_corners, mem_corners]
      simp
    obtain ⟨l, hl⟩ := triangle_other s hs
    rw [e] at hne ⊢
    refine isFace_inter (tri s hs) (tri t ht) hne ⟨l, fun hl' => ?_⟩
    rw [(mem_corners s l).2 (by simpa using hl')] at hl
    exact absurd hl (by simp)
  intro S
  constructor
  · intro hS
    -- two points of a face form an edge
    have adj : ∀ i ∈ S, ∀ j ∈ S, i < j → (i, j) ∈ edges := by
      intro i hi j hj hij
      rcases not_edge i j hij with h | ⟨p, q, r, h0, h1, h2, h3⟩
      · exact (isEdge_iff i j).1 h
      · exact (not_mem_of_orient (orient_pos hP h0) (orient_pos hP h1) (orient_pos hP h2)
          (orient_pos hP h3) hS hi hj).elim
    -- the labels of the face in increasing order
    classical
    obtain ⟨w, hw, hs⟩ : ∃ w : List (Fin 21), w.Pairwise (· < ·) ∧ ∀ l, l ∈ S ↔ l ∈ w :=
      ⟨(List.finRange 21).filter (· ∈ S), (List.pairwise_lt_finRange 21).filter _, by simp⟩
    match w, hw, hs with
    | [], _, hs =>
      obtain ⟨i, hi⟩ := hS.1
      simpa using (hs i).1 hi
    | [i], _, hs => exact Or.inl ⟨i, by ext l; rw [hs]; simp⟩
    | [i, j], hw, hs =>
      have h1 : i < j := by simpa using hw
      exact Or.inr (Or.inl ⟨i, j, adj i ((hs i).2 (by simp)) j ((hs j).2 (by simp)) h1,
        by ext l; rw [hs]; simp⟩)
    | [i, j, k], hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2)) ((isEdge_iff j k).2 (adj j mj k mk hw.2))
      exact Or.inr (Or.inr ⟨i, j, k, (isTriangle_iff i j k).1 ht, by ext l; rw [hs]; simp⟩)
    | i :: j :: k :: m :: w, hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have mm := (hs m).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2.1)) ((isEdge_iff j k).2 (adj j mj k mk hw.2.1.1))
      have hf := four_edges (i, j, k) ((isTriangle_iff i j k).1 ht) m
        ((isEdge_iff i m).2 (adj i mi m mm hw.1.2.2.1))
        ((isEdge_iff j m).2 (adj j mj m mm hw.2.1.2.1))
      exact absurd ((isEdge_iff k m).2 (adj k mk m mm hw.2.2.1.1)) (by simp [hf])
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, k, h, rfl⟩)
    · obtain ⟨s, hs, t, ht, h⟩ := vertex_inter i
      exact inter s hs t ht _ h _ ⟨i, rfl⟩ (by simp [Fin.ext_iff])
    · obtain ⟨s, hs, t, ht, h⟩ := edge_inter (i, j) h
      exact inter s hs t ht _ h _ ⟨i, by simp⟩ (by simp [Fin.ext_iff])
    · exact tri (i, j, k) h

end T21.Shape
