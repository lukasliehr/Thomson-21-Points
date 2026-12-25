import T21.FaceSum
import T21.FaceQuot
import T21.FaceKernel5

/-! # The products of functions of different sides, from the tests of the tables -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

/-! ### Interpolation without error -/
theorem Tri.mono {L1 L2 L3 : List Nd} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ} (hi : i + 1 < L1.length)
    (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {f : ℝ → ℝ → ℝ → ℝ} {V W : ℕ → ℕ → ℕ → ℝ} {A B C : ℝ}
    (h : Tri L1 L2 L3 i j k f V A B C) (hW : Corners i j k fun a b c => W a b c ≤ V a b c) : Tri L1 L2 L3 i j k f W A B C :=
  fun x hx y hy z hz => by
    have h1 := h x hx y hy z hz
    have h2 := lerp3_mono (pos_mem (pt_lt A1 hi) hx) (pos_mem (pt_lt A2 hj) hy) (pos_mem (pt_lt A3 hk) hz) hW
    linarith
/-- `u` is linear between the nodes `i` and `i + 1`. -/
def Lin (L : List Nd) (i : ℕ) (u : ℝ → ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (pt L i) (pt L (i+1)), u t = lerp (pos (pt L i) (pt L (i+1)) t) (v i) (v (i+1))
theorem Lin.pl {L : List Nd} (A : Axis L) (v : ℕ → ℝ) {i : ℕ} (hi : i + 1 < L.length) : Lin L i (plf L v) v := fun t ht => plf_eq A v hi ht
/-- `R' = 9760/8192 - R`, `R` the square of the chord -/
def rho (t : ℝ) : ℝ := 2 * t - 3552 / 8192
theorem Lin.rho {L : List Nd} (A : Axis L) {i : ℕ} (hi : i + 1 < L.length) : Lin L i rho fun a => rho (pt L a) := fun t _ => by
  have := lerp_lin (pt_lt A hi) (-(3552 / 8192)) 2 t
  unfold Face.rho
  simp only [lerp] at *; linarith

/-! ### The parts of the face functions -/
variable (k : ℝ) (g K m : ℝ → ℝ)
def PS (x y z : ℝ) : ℝ := 2 * k * (g x * (rho y + rho z) + rho x * (g y + g z) + (g y * rho z + rho y * g z))
def PM (x y z : ℝ) : ℝ := 2 * k * (rho x * (g y + g z) + (g y * rho z + rho y * g z)) + 2 * K x * (rho y + rho z) + (4 * m x + -(m x * quo x y z))
def PD (x y z : ℝ) : ℝ := 2 * k * (g z * (rho x + rho y)) + 2 * K x * (rho y + rho z) + 2 * K y * (rho x + rho z)
  + ((4 * m x + -(m x * quo x y z)) + (4 * m y + -(m y * quo y x z)))
variable {k g K m}

theorem PS_tri {L1 L2 L3 : List Nd} {i j n : ℕ} {g1 g2 g3 r1 r2 r3 : ℕ → ℝ} (h1 : Lin L1 i g g1) (h2 : Lin L2 j g g2) (h3 : Lin L3 n g g3)
    (e1 : Lin L1 i rho r1) (e2 : Lin L2 j rho r2) (e3 : Lin L3 n rho r3) :
    Tri L1 L2 L3 i j n (PS k g) (fun a b c => 2 * k * (g1 a * (r2 b + r3 c) + r1 a * (g2 b + g3 c) + (g2 b * r3 c + r2 b * g3 c))) 0 0 0 :=
  fun x hx y hy z hz => by
    unfold PS
    rw [h1 x hx, h2 y hy, h3 z hz, e1 x hx, e2 y hy, e3 z hz]
    refine le_of_eq ?_
    simp only [lerp3, lerp]; ring

theorem PM_tri {L1 L2 L3 : List Nd} {i j n : ℕ} {g2 g3 r1 r2 r3 K1 m1 : ℕ → ℝ} (h2 : Lin L2 j g g2) (h3 : Lin L3 n g g3)
    (e1 : Lin L1 i rho r1) (e2 : Lin L2 j rho r2) (e3 : Lin L3 n rho r3) (k1 : Lin L1 i K K1) (l1 : Lin L1 i m m1)
    {v : ℕ → ℕ → ℕ → ℝ} {A : ℝ} (q : Tri L1 L2 L3 i j n (fun x y z => -(m x * quo x y z)) (fun a b c => m1 a * v a b c) A 0 0) :
    Tri L1 L2 L3 i j n (PM k g K m) (fun a b c => 2 * k * (r1 a * (g2 b + g3 c) + (g2 b * r3 c + r2 b * g3 c)) + 2 * K1 a * (r2 b + r3 c)
      + m1 a * (4 + v a b c)) A 0 0 := fun x hx y hy z hz => by
  have := q x hx y hy z hz
  simp only at this
  unfold PM
  rw [h2 y hy, h3 z hz, e1 x hx, e2 y hy, e3 z hz, k1 x hx]
  have l := l1 x hx
  generalize -(m x * quo x y z) = Q at *
  rw [l]
  simp only [lerp3, lerp] at *
  linarith

theorem PD_tri {L1 L2 L3 : List Nd} {i j n : ℕ} {g3 r1 r2 r3 K1 K2 m1 m2 : ℕ → ℝ} (h3 : Lin L3 n g g3)
    (e1 : Lin L1 i rho r1) (e2 : Lin L2 j rho r2) (e3 : Lin L3 n rho r3) (k1 : Lin L1 i K K1) (k2 : Lin L2 j K K2) (l1 : Lin L1 i m m1) (l2 : Lin L2 j m m2)
    {v w : ℕ → ℕ → ℕ → ℝ} {A B : ℝ} (q : Tri L1 L2 L3 i j n (fun x y z => -(m x * quo x y z)) (fun a b c => m1 a * v a b c) A 0 0)
    (q' : Tri L1 L2 L3 i j n (fun x y z => -(m y * quo y x z)) (fun a b c => m2 b * w a b c) 0 B 0) :
    Tri L1 L2 L3 i j n (PD k g K m) (fun a b c => 2 * k * (g3 c * (r1 a + r2 b)) + 2 * K1 a * (r2 b + r3 c) + 2 * K2 b * (r1 a + r3 c)
      + (m1 a * (4 + v a b c) + m2 b * (4 + w a b c))) A B 0 := fun x hx y hy z hz => by
  have t1 := q x hx y hy z hz
  have t2 := q' x hx y hy z hz
  simp only at t1 t2
  unfold PD
  rw [h3 z hz, e1 x hx, e2 y hy, e3 z hz, k1 x hx, k2 y hy]
  have l := l1 x hx
  have l' := l2 y hy
  generalize -(m x * quo x y z) = Q at *
  generalize -(m y * quo y x z) = Q' at *
  rw [l, l']
  simp only [lerp3, lerp] at *
  linarith

/-! ### The quotient at the nodes -/
theorem quo_low {n x : ℕ} {L2 L3 : List Nd} {T R : ℕ} (hx : x < 16384) (A2 : Axis L2) (A3 : Axis L3) (h : quoSlab n x L2 L3 T R = true)
    {j k : ℕ} (hj : j < L2.length) (hk : k < L3.length) :
    ∀ a, Low (fun _ y z => -quo (x / 16384) y z) a (nd L2 j) (nd L3 k) (((lane T (n * j + k) : ℕ) - 4194304 : ℝ) / 2 ^ 20) := by
  have h1 := allL_get h hj ⟨0, 0, 0, 0, 0⟩
  have h2 := allL_get h1 hk ⟨0, 0, 0, 0, 0⟩
  simp only [zero_add] at h2
  exact fun a => quo_sound (a := a) hx (A2.nice j hj) (A3.nice k hk) h2
end T21.Face
#print axioms T21.Face.PS_tri
#print axioms T21.Face.PM_tri
#print axioms T21.Face.PD_tri
#print axioms T21.Face.quo_low
