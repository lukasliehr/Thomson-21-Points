import T21.TwoPairRel

/-! The five Bernstein layers of the test add up to the inequality for one free point. -/
noncomputable section
namespace T21.Two
open Finset Zonal

def qv (q : Quad ℝ) (s : ℝ) : ℝ := q.a0 + q.a1 * s ^ 2 + q.a2 * s ^ 4 + q.a3 * s ^ 6

/-- The value of `zO`; `n0, …, n3` are the values of the shift polynomials. -/
def Zr (S c n0 n1 n2 n3 r s C0 E1 E2 E3 : ℝ) : ℝ :=
  8 * 4398046511104 * S * C0 * r ^ 2 + c * 4398046511104 * (8 * C0 - 4 * E1 * (2 - r ^ 2) - 4 * C0 * s ^ 2) +
  r ^ 3 * (8 * C0 * n0 + n1 * (8 * C0 - 4 * E1 * (2 - r ^ 2) - 4 * C0 * s ^ 2) +
    n2 * ((C0 + E2) * (8 + 2 * (2 - r ^ 2) ^ 2) - 16 * E1 * (2 - r ^ 2) + (-16 * C0 + 8 * E1 * (2 - r ^ 2)) * s ^ 2 +
      4 * C0 * s ^ 4) +
    n3 * (32 * C0 - 48 * E1 * (2 - r ^ 2) + 24 * E2 * (2 - r ^ 2) ^ 2 - 4 * E3 * (2 - r ^ 2) ^ 3 -
      3 * (4 - (2 - r ^ 2) ^ 2) * (2 * C0 - 2 * E2 + (E3 - E1) * (2 - r ^ 2)) +
      (-48 * C0 + 48 * E1 * (2 - r ^ 2) - 12 * E2 * (2 - r ^ 2) ^ 2 + 3 * (C0 - E2) * (4 - (2 - r ^ 2) ^ 2)) * s ^ 2 +
      3 * (8 * C0 - 4 * E1 * (2 - r ^ 2)) * s ^ 4 - 4 * C0 * s ^ 6))

theorem zO_value (S : ℤ) (H0 H1 H2 H3 : Poly) (c C0 E1 E2 E3 : ℤ) (r s : ℝ) :
    qv (zO (at' r) S H0 H1 H2 H3 c C0 E1 E2 E3) s =
      Zr S c (ev H0 r) (ev H1 r) (ev H2 r) (ev H3 r) r s C0 E1 E2 E3 := by
  simp only [qv, zO, at', ev_cons, ev_nil, Zr]
  push_cast
  ring

theorem Zr_lin (S c n0 n1 n2 n3 r s C0 E1 E2 E3 : ℝ) : Zr S c n0 n1 n2 n3 r s C0 E1 E2 E3 =
    C0 * Zr S c n0 n1 n2 n3 r s 1 0 0 0 + E1 * Zr S c n0 n1 n2 n3 r s 0 1 0 0 +
    E2 * Zr S c n0 n1 n2 n3 r s 0 0 1 0 + E3 * Zr S c n0 n1 n2 n3 r s 0 0 0 1 := by
  simp only [Zr]; ring

theorem Zr_t (S c n0 n1 n2 n3 r s t : ℝ) : Zr S c n0 n1 n2 n3 r s 1 t (t ^ 2) (t ^ 3) =
    8 * (4398046511104 * S * r ^ 2 + c * 4398046511104 * ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) +
      r ^ 3 * (n0 * facT 0 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) +
        n1 * facT 1 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) +
        n2 * facT 2 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)) +
        n3 * facT 3 ((1 - s ^ 2 / 2) - t * (1 - r ^ 2 / 2)) ((1 - t ^ 2) * (1 - (1 - r ^ 2 / 2) ^ 2)))) := by
  simp only [Zr, facT]; ring

/-- The Bernstein weights of degree four. -/
def bw (x y : ℝ) : ℕ → ℝ
  | 0 => y ^ 4
  | 1 => 4 * x * y ^ 3
  | 2 => 6 * x ^ 2 * y ^ 2
  | 3 => 4 * x ^ 3 * y
  | _ => x ^ 4

theorem bw_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) : 0 ≤ bw x y m := by
  unfold bw; split <;> positivity

/-- Collection of the layers for two vectors `f, g` of values of the linear form. -/
theorem layers_sum (Dt a b t f0 f1 f2 f3 g0 g1 g2 g3 k0 k1 k2 k3 k4 K : ℝ) :
    let x := Dt * t - a
    let y := b - Dt * t
    let C := 3 * Dt ^ 3
    bw x y 0 * (4 * (C * f0 + Dt ^ 2 * (3 * a) * f1 + Dt * (3 * a ^ 2) * f2 + 3 * a ^ 3 * f3) + K * k0) +
    bw x y 1 * (3 * (C * f0 + Dt ^ 2 * (2 * a + b) * f1 + Dt * (a ^ 2 + 2 * a * b) * f2 + 3 * (a ^ 2 * b) * f3) +
      (C * g0 + Dt ^ 2 * (3 * a) * g1 + Dt * (3 * a ^ 2) * g2 + 3 * a ^ 3 * g3) + K * k1) +
    bw x y 2 * (2 * (C * f0 + Dt ^ 2 * (a + 2 * b) * f1 + Dt * (b ^ 2 + 2 * a * b) * f2 + 3 * (a * b ^ 2) * f3) +
      2 * (C * g0 + Dt ^ 2 * (2 * a + b) * g1 + Dt * (a ^ 2 + 2 * a * b) * g2 + 3 * (a ^ 2 * b) * g3) + K * k2) +
    bw x y 3 * ((C * f0 + Dt ^ 2 * (3 * b) * f1 + Dt * (3 * b ^ 2) * f2 + 3 * b ^ 3 * f3) +
      3 * (C * g0 + Dt ^ 2 * (a + 2 * b) * g1 + Dt * (b ^ 2 + 2 * a * b) * g2 + 3 * (a * b ^ 2) * g3) + K * k3) +
    bw x y 4 * (4 * (C * g0 + Dt ^ 2 * (3 * b) * g1 + Dt * (3 * b ^ 2) * g2 + 3 * b ^ 3 * g3) + K * k4) =
    4 * (b - a) ^ 3 * C * (y * (f0 + t * f1 + t ^ 2 * f2 + t ^ 3 * f3) + x * (g0 + t * g1 + t ^ 2 * g2 + t ^ 3 * g3)) +
      K * (bw x y 0 * k0 + bw x y 1 * k1 + bw x y 2 * k2 + bw x y 3 * k3 + bw x y 4 * k4) := by
  intro x y C
  simp only [bw, x, y, C]
  ring

section pair
variable (G : Grid) (D : PairData)

/-- Values of the shift polynomials. -/
def al (k : ℕ) (r : ℝ) : ℝ := ev (shiftPoly G (match k with | 0 => PairRow.a0 | 1 => PairRow.a1 | 2 => PairRow.a2 | _ => PairRow.a3) (rads k) D) r
def bl (k : ℕ) (r : ℝ) : ℝ := ev (shiftPoly G (match k with | 0 => PairRow.b0 | 1 => PairRow.b1 | 2 => PairRow.b2 | _ => PairRow.b3) (rads k) D) r

theorem layerR_value (m : ℕ) (r s : ℝ) : qv (layerR G D m r) s =
    (4 - m) * Zr D.S D.cA (al G D 0 r) (al G D 1 r) (al G D 2 r) (al G D 3 r) r s (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m) +
    m * Zr D.S D.cB (bl G D 0 r) (bl G D 1 r) (bl G D 2 r) (bl G D 3 r) r s (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)) +
    16 * 4398046511104 * (3 * D.Dt ^ 3) * r ^ 3 * D.kap.getD m 0 := by
  have a := zO_value D.S (shiftPoly G PairRow.a0 rad0 D) (shiftPoly G PairRow.a1 rad1 D)
      (shiftPoly G PairRow.a2 rad2 D) (shiftPoly G PairRow.a3 rad3 D) D.cA (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m) r s
  have b := zO_value D.S (shiftPoly G PairRow.b0 rad0 D) (shiftPoly G PairRow.b1 rad1 D)
      (shiftPoly G PairRow.b2 rad2 D) (shiftPoly G PairRow.b3 rad3 D) D.cB (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)) r s
  simp only [layerR]
  generalize zO (at' r) D.S (shiftPoly G PairRow.a0 rad0 D) (shiftPoly G PairRow.a1 rad1 D)
      (shiftPoly G PairRow.a2 rad2 D) (shiftPoly G PairRow.a3 rad3 D) D.cA (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m) = p at a ⊢
  generalize zO (at' r) D.S (shiftPoly G PairRow.b0 rad0 D) (shiftPoly G PairRow.b1 rad1 D)
      (shiftPoly G PairRow.b2 rad2 D) (shiftPoly G PairRow.b3 rad3 D) D.cB (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)) = q at b ⊢
  have a' : Zr D.S D.cA (al G D 0 r) (al G D 1 r) (al G D 2 r) (al G D 3 r) r s (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m) = qv p s := by
    rw [a]; push_cast; rfl
  have b' : Zr D.S D.cB (bl G D 0 r) (bl G D 1 r) (bl G D 2 r) (bl G D 3 r) r s (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)) = qv q s := by
    rw [b]; push_cast; rfl
  rw [a', b']
  simp only [qv, qadd, at', ev_cons, ev_nil]
  push_cast
  ring

/-- The sum of the layers with their weights. -/
theorem layers_value (r s t x y : ℝ) (hx : x = D.Dt * t - D.a) (hy : y = D.b - D.Dt * t) :
    ∑ m ∈ range 5, bw x y m * qv (layerR G D m r) s =
    4 * (D.b - D.a) ^ 3 * (3 * D.Dt ^ 3) *
      (y * Zr D.S D.cA (al G D 0 r) (al G D 1 r) (al G D 2 r) (al G D 3 r) r s 1 t (t ^ 2) (t ^ 3) +
        x * Zr D.S D.cB (bl G D 0 r) (bl G D 1 r) (bl G D 2 r) (bl G D 3 r) r s 1 t (t ^ 2) (t ^ 3)) +
      16 * 4398046511104 * (3 * D.Dt ^ 3) * r ^ 3 * ∑ m ∈ range 5, bw x y m * D.kap.getD m 0 := by
  simp only [layerR_value]
  have LA := Zr_lin D.S D.cA (al G D 0 r) (al G D 1 r) (al G D 2 r) (al G D 3 r) r s
  have LB := Zr_lin D.S D.cB (bl G D 0 r) (bl G D 1 r) (bl G D 2 r) (bl G D 3 r) r s
  generalize Zr D.S D.cA (al G D 0 r) (al G D 1 r) (al G D 2 r) (al G D 3 r) r s = f at LA ⊢
  generalize Zr D.S D.cB (bl G D 0 r) (bl G D 1 r) (bl G D 2 r) (bl G D 3 r) r s = g at LB ⊢
  generalize f 1 0 0 0 = f0, f 0 1 0 0 = f1, f 0 0 1 0 = f2, f 0 0 0 1 = f3 at LA
  generalize g 1 0 0 0 = g0, g 0 1 0 0 = g1, g 0 0 1 0 = g2, g 0 0 0 1 = g3 at LB
  have T := layers_sum D.Dt D.a D.b t f0 f1 f2 f3 g0 g1 g2 g3
    (D.kap.getD 0 0) (D.kap.getD 1 0) (D.kap.getD 2 0) (D.kap.getD 3 0) (D.kap.getD 4 0) (16 * 4398046511104 * (3 * D.Dt ^ 3) * r ^ 3)
  simp only [← hx, ← hy] at T
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  simp only [LA, LB, one_mul]
  refine Eq.trans ?_ T
  simp only [e1, e2, e3]
  push_cast
  ring

end pair
end T21.Two
