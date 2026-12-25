import T21.TwoIn
import T21.TwoS11
import T21.TwoInGeo

/-! The real functions of the certificate `TwoIn.lean`, and the inequalities that it proves. The inner point `Y l` has the series
`el`, a corner the shift `mQ E.D Y (Y l) (fun _ => E.D.ph)` with the velocity `V (Y l - t Y a)`, a plane of the height `s` the series `u n s`. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

namespace Inn
variable (E : Inn)

def el (n : ℕ) : ℝ := (E.l0.getD n 0 : ℝ) / E.D.S
def u (n : ℕ) (s : ℝ) : ℝ := (s * (E.f.getD n 0 : ℝ) - (E.g.getD n 0 : ℝ)) / E.T
def V : ℝ := 20000 * (E.D.ph : ℝ)
/-- The shift of a corner `X`, `t = ⟪Y l, X⟫`, at a unit vector `y` with `h = ⟪X, y⟫`, `m = ⟪Y l, y⟫`. -/
def cp (n : ℕ) (t h m : ℝ) : ℝ := mF (bR E.D n) n (E.V^2 * (1 - t^2)) h (E.V * (m - t * h))
/-- The square of the norm of the shift of a corner. -/
def cost (n : ℕ) (t : ℝ) : ℝ :=
  mK (bR E.D n) n (E.V^2 * (1 - t^2)) (E.V^2 * (1 - t^2)) 1 0 0 (E.V^2 * (1 - t^2))
def zLr : ℝ := (E.zL : ℝ) / E.D.S
def zCr : ℝ := (E.D.mu : ℝ) / E.D.D₀
def κ : ℝ := (E.D.c : ℝ) / E.D.D₀

def psiR (s : ℝ) : ℝ := ev E.psi (1000 * s) / E.K
def oppR (t : ℝ) : ℝ := ev E.psi' (1000 * t) / E.K
def chiR (s t : ℝ) : ℝ := (ev E.chi0 (1000 * s) + (1000 + 1000 * t) * ev E.chi1 (1000 * s)) / E.K
def tauR (t : ℝ) : ℝ := ev E.tau (1000 * t) / E.K
def phiR : ℝ := (E.phi : ℝ) / E.K
def cR : ℝ := (E.c : ℝ) / E.K

/-- The constant part of the bound for the energy, minus `U`. -/
def baseR : ℝ :=
  289 / 2 * coefs E.D.P E.D.m 0 - 17 / 2 * ∑ n ∈ range (15+1), coefs E.D.P E.D.m n + 17 * E.zLr + 51 * E.zCr -
    (∑ n ∈ Icc 1 15, rhoR E.D n * E.el n^2) / 2 - U

/-- What the certificate proves. -/
structure Sound : Prop where
  good : E.D.Good
  free : freeOk E.D = true
  pay : ∀ n ∈ Icc 1 15, 0 ≤ coefs E.D.P E.D.m n ∧ 1 ≤ coefs E.D.P E.D.m n * rhoR E.D n
  vel : ∀ t : ℝ, 0.5 ≤ t → t < 1 → 0 ≤ E.V^2 * (1 - t^2) ∧ E.V^2 * (1 - t^2) ≤ 40000000000000000
  c0 : 0 ≤ E.cR
  freeL : ∀ r t : ℝ, 0.6 ≤ r → r ≤ 2 → t = 1 - r^2/2 → E.zLr ≤ r⁻¹ + ∑ n ∈ Icc 1 15, E.el n * P n t
  plane : ∀ s y : ℝ, -1 ≤ y → y ≤ s → s ≤ 0.916 → -E.u 0 s ≤ ∑ n ∈ Icc 1 15, E.u n s * P n y
  /-- Half of the pair of the inner point and a corner, with half of the cost of the corner. -/
  inner : ∀ r t : ℝ, 0 < r → t = 1 - r^2/2 → 0.5 ≤ t → t < 0.82 →
    E.tauR t ≤ (r⁻¹ + E.κ * (E.V * (1 - t^2) * r⁻¹^3) - ∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.cp n t t 1)) / 2 -
      (∑ n ∈ Icc 1 15, rhoR E.D n * E.cost n t) / 4
  /-- Two corners. -/
  corners : ∀ {Y : Config}, admissible Y → ∀ {l a b : Label}, a ≠ b → 0.5 ≤ ⟪Y l, Y a⟫ → ⟪Y l, Y a⟫ < 0.82 → 0.5 ≤ ⟪Y l, Y b⟫ →
    ⟪Y l, Y b⟫ < 0.82 → 0.6 ≤ ‖Y a - Y b‖ → ‖Y a - Y b‖ ≤ 1.252 → 2 * E.phiR ≤ mW E.D Y (Y l) (fun _ => E.D.ph) a b
  /-- A plane and the opposite corner. -/
  opp : ∀ s t h : ℝ, 0.78 ≤ s → s < 0.916 → 0.5 ≤ t → t < 0.82 → (s * t - h)^2 ≤ (1 - s^2) * (1 - t^2) → 0 ≤ s * t - h →
    0.8649 * ((1 - s^2) * (1 - t^2)) ≤ (s * t - h)^2 → E.psiR s + E.oppR t ≤ -∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t h s)
  /-- Two planes at a common corner. -/
  two : ∀ s s' t k : ℝ, 0.78 ≤ s → s < 0.916 → 0.78 ≤ s' → s' < 0.916 → 0.5 ≤ t → t < 0.82 → 2 * s^2 ≤ 1 + t → 2 * s'^2 ≤ 1 + t →
    k ≤ 0.92 → 0 ≤ s * s' - (1 + t) / 2 * k → (s * s' - (1 + t) / 2 * k)^2 = ((1 + t) / 2 - s^2) * ((1 + t) / 2 - s'^2) →
    E.chiR s t + E.chiR s' t ≤ -∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.u n s' * P n k)
  /-- An incidence of a plane and a corner. -/
  one : ∀ s t : ℝ, 0.78 ≤ s → s < 0.916 → 0.5 ≤ t → t < 0.82 → 2 * s^2 ≤ 1 + t →
    0 ≤ E.baseR / 6 + E.phiR + E.chiR s t + E.psiR s / 2 + E.oppR t / 2 + E.tauR t + E.cR * (2 * xinc s t - 1) -
      ∑ n ∈ Icc 1 15, rhoR E.D n * (E.u n s * E.cp n t s s) - 17 / 2 * E.u 0 s - (∑ n ∈ Icc 1 15, rhoR E.D n * E.u n s^2) / 4 -
      (∑ n ∈ Icc 1 15, rhoR E.D n * (E.el n * E.u n s * P n s)) / 2
end Inn

end T21.Two
