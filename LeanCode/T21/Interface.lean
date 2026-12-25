import T21.Harmonic
import T21.HullEulerPhysical
import T21.HullPhysicalAngles
import T21.HullLowerDegree

/-! # Statements that connect the parts of the proof

Every `Sxx` is the Lean form of the analytic lemma `Axx` of the blueprint, as a proposition about
minimizers. A part of the proof may assume earlier statements as hypotheses and must prove its own;
`T21/Main.lean` combines them. Certificate lemmas do not appear here. The statement about the reference configuration, `S06`, is in
`T21/RefStatement.lean`.

The numbers that depend on the certificates are the terms `con%`, `sep%`, ... below (search for CONST). They stand for real literals, so
`norm_num` and `linarith` see the number; a proof that uses `con%` instead of the digits need not be changed when the number changes. -/

namespace T21
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

-- CONST, fixed on 25 Dec 07:16; the same numbers are in `work/const.json`
/-- the contact threshold `c0`; the inner product `1 - c0 ^ 2 / 2` of a pair at this distance is `conp%` -/
macro "con%" : term => `((1.02 : ℝ))
macro "conp%" : term => `((2399 / 5000 : ℝ))
/-- the separation, S07 -/
macro "sep%" : term => `((0.63 : ℝ))
/-- the support height of every configuration of energy at most `U`, S10, and that of a minimizer, S19 -/
macro "capo%" : term => `((0.77 : ℝ))
macro "cap%" : term => `((0.78 : ℝ))
/-- every hull edge of a minimizer is shorter: `edge% ^ 2 > 4 * (1 - cap% ^ 2)` -/
macro "edge%" : term => `((1.25156 : ℝ))
/-- the range of S09: two points at such a distance have a common contact; `gaplo% ≤ con%`, (only up to the bound that the comparison needs) -/
macro "gaplo%" : term => `((1.02 : ℝ))
macro "gaphi%" : term => `((1.22 : ℝ))
/-- the constant of `Charged` -/
macro "charge%" : term => `((1.44 : ℝ))

/-- The energy threshold of the proof. -/
def U : ℝ := 167.6416224
def chord (Y : Config) (i j : Label) : ℝ := ‖Y i - Y j‖
/-- Contacts, D04. -/
def Contact (Y : Config) (i j : Label) : Prop := i ≠ j ∧ chord Y i j ≤ con%
/-- Every closed cap of height `h` contains a point: the hull contains the ball of radius `h`. -/
def Cap (Y : Config) (h : ℝ) : Prop := ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫

open Classical in
def contacts (Y : Config) : Finset (Label × Label) := univ.filter fun p => p.1 < p.2 ∧ Contact Y p.1 p.2
open Classical in
def contactDeg (Y : Config) (i : Label) : ℕ := (univ.filter fun j => Contact Y i j).card
open Classical in
def common (Y : Config) (i j : Label) : Finset Label := univ.filter fun k => Contact Y i k ∧ Contact Y j k

namespace CaseGeometry.Faceted
variable {Y : Config} (A : Faceted Y)
/-- Edges, long edges and degrees of the hull triangulation. -/
def Edge (i j : Label) : Prop := adjacent A.mask i j = true
def Long (i j : Label) : Prop := A.Edge i j ∧ con% < chord Y i j
def deg (i : Label) : ℕ := (A.neighbors i).card
open Classical in
def longSet : Finset (Label × Label) := univ.filter fun p => p.1 < p.2 ∧ A.Long p.1 p.2
/-- The number `q` of long edges. -/
def q : ℕ := A.longSet.card
/-- The number `n_d` of vertices of degree `d`. -/
def num (d : ℕ) : ℕ := (univ.filter fun i => A.deg i = d).card
open Classical in
/-- `y` of D06: the long edges at `i`. -/
def spokes (i : Label) : ℕ := (univ.filter fun j => A.Long i j).card
end CaseGeometry.Faceted

/-- A07. -/
def S07 : Prop := ∀ Y, minimizes Y → energy Y < U ∧ ∀ i j, i ≠ j → sep% < chord Y i j
/-- A09. -/
def S09 : Prop := ∀ Y, minimizes Y → ∀ i j, gaplo% ≤ chord Y i j → chord Y i j ≤ gaphi% → (common Y i j).Nonempty
/-- A10. The bound for the edges follows with `edge_product_of_support`. -/
def S10 : Prop := ∀ Y, admissible Y → energy Y ≤ U → Cap Y capo%
/-- A11. -/
def S11 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j, Contact Y i j → A.Edge i j
/-- A12. -/
def S12 : Prop := ∀ Y, minimizes Y → ∀ (i : Label) (e : V), ⟪e, Y i⟫ = 0 → e ≠ 0 → ∃ j, Contact Y i j ∧ 0 < ⟪e, Y j⟫
/-- A14. It follows from A15 with `lower_degree`. -/
def S14 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i, 4 ≤ A.deg i
/-- A15. -/
def S15 : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, faces A.mask ⊆ A.tiles
/-- A16. -/
def S16 : Prop := ∀ Y, minimizes Y → ∀ (n : V) (d : ℝ), ‖n‖ = 1 → (∀ l, ⟪n, Y l⟫ ≤ d) → ∀ i j k,
  i ≠ j → j ≠ k → k ≠ i → ⟪n, Y i⟫ = d → ⟪n, Y j⟫ = d → ⟪n, Y k⟫ = d →
  chord Y i j < con% ∨ chord Y j k < con% ∨ chord Y k i < con%
/-- A17: the common contact of a long edge is the apex of one of its two faces. -/
def S17 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j, A.Long i j →
  ∃ k, {i, j, k} ∈ A.tiles ∧ Contact Y i k ∧ Contact Y j k
/-- The determinant of three points. -/
def side (Y : Config) (i j k : Label) : ℝ := Matrix.det !![Y i 0, Y i 1, Y i 2; Y j 0, Y j 1, Y j 2; Y k 0, Y k 1, Y k 2]
/-- A19, reduced: every hull edge has chord below `edge%`. -/
def S19 : Prop := ∀ Y, minimizes Y → Cap Y cap%
/-- A23, first form, in the notation of a pair of faces. -/
def corner (Y : Config) (i j k : Label) : ℝ :=
  (chord Y i k ^ 2 + chord Y j k ^ 2 - chord Y i j ^ 2) / (chord Y i k * chord Y j k)
def S23 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  0 ≤ corner Y i j k + corner Y i j l ∧
  (chord Y i j ^ 2 - chord Y i k ^ 2 - chord Y j k ^ 2) / |side Y i j k| +
    (chord Y i j ^ 2 - chord Y i l ^ 2 - chord Y j l ^ 2) / |side Y i j l| ≤ 0
/-- A24(a). -/
def S24a : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  ¬ A.Edge k l ∧ chord Y i j ^ 2 + chord Y k l ^ 2 ≤
    chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2
/-- An edge whose charge can be positive: a long edge, or one with a short quadrilateral. -/
def Charged (Y : Config) (i j k l : Label) : Prop :=
  con% < chord Y i j ∨ chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2 < charge% + chord Y i j ^ 2
/-- Two charged edges with the same opposite pair agree. It replaces the count of common contacts. -/
def S24c : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j i' j' k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  {i', j', k} ∈ A.tiles → {i', j', l} ∈ A.tiles → Charged Y i j k l → Charged Y i' j' k l →
  ({i, j} : Finset Label) = {i', j'}

end
end T21
