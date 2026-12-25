import T21.OnePieceB
import T21.OneE0
import T21.GenBase

/-! # Statement of the soundness theorem of a piece

`R` is the data of a hull (`R81`, `R82`, `R161`, `R209` in `T21/OneRow*.lean`, with `rowK R = true`), `t` the rounded products of the reference
configuration (`t161`; zeros for the other rows), `P` a certificate with `pieceB R t P = true`. `σ` maps the labels of the row to the labels of `Y`.
Edge number `k` of the row is `(R.es.getD k e00).y < (R.es.getD k e00).z`; its state is the number `sta P.st k = lo + 64 hi`, an
interval of the nodes: lanes 0 to 20 are nodes for chords above `con%`, lanes 21 to 60 for chords up to `con%`, both with increasing inner product. -/
noncomputable section
namespace T21.One
open T21.Face T21.One.K CaseGeometry

/-- A label from a number below 21. -/
def lb27 (n : ℕ) : Label := Fin.ofNat 21 n
/-- the number of the node in lane `i`, and its inner product -/
def nx (i : ℕ) : ℕ := if i < 21 then (nd T21.Face.K.axL i).x else (nd T21.Face.K.axS (i - 21)).x
def nod (i : ℕ) : ℝ := (nx i : ℝ) / 16384
/-- The inner product of `y z` is in the interval of the state `s`. The long chords belong to the lanes 0 to 20, the others to 21 to 60. -/
def Cell (s : ℕ) (Y : Config) (y z : Label) : Prop :=
  (chord Y y z ≤ con% ∧ 21 < hiS s ∧ (21 < loS s → nod (loS s) ≤ product Y y z) ∧ (hiS s < 60 → product Y y z ≤ nod (hiS s))) ∨
  (con% < chord Y y z ∧ loS s < 20 ∧ (0 < loS s → nod (loS s) ≤ product Y y z) ∧ (hiS s < 20 → product Y y z ≤ nod (hiS s)))
/-- All 57 edges are in the cells of their states. -/
def Cells (R : RW) (st : ℕ) (Y : Config) (σ : Equiv.Perm Label) : Prop :=
  ∀ k < 57, Cell (sta st k) Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z))
/-- The hull of `Y` is the hull `R`, with the labelling `σ`. -/
def Fits (R : RW) {Y : Config} (A : Faceted Y) (σ : Equiv.Perm Label) : Prop := ∀ i j : Label, adjacent A.mask (σ i) (σ j) = ad R i j

/-- **Soundness of a piece**, for one hull and one certificate: with `n = 0` this is a contradiction, with `n > 0` a bound of the Gram distance to the
rounded reference configuration, summed over `i < j`. -/
def PieceSound (R : RW) (t : List ℕ) (P : PC) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Cells R P.st Y σ →
    3 * (P.n : ℝ) * (T21.pairs (fun i j => (product Y (σ i) (σ j) - tau t i j) ^ 2) - (gR P.st : ℝ) / 100) < 0
/-- What `T21/OnePiece.lean` proves (`piece_sound`). -/
def PieceTheorem : Prop := Known →
  ∀ (R : RW) (t : List ℕ) (P : PC), rowK R = true → pieceB R t P = true → PieceSound R t P

theorem PieceSound.absurd {R : RW} {t : List ℕ} {P : PC} (h : PieceSound R t P) (n : P.n = 0) {Y : Config} (hY : minimizes Y) (A : Faceted Y)
    {σ : Equiv.Perm Label} (f : Fits R A σ) (c : Cells R P.st Y σ) : False := by
  have := h Y hY A σ f c
  rw [n] at this; simp at this
theorem PieceSound.near {R : RW} {t : List ℕ} {P : PC} (h : PieceSound R t P) {Y : Config} (hY : minimizes Y) (A : Faceted Y)
    {σ : Equiv.Perm Label} (f : Fits R A σ) (c : Cells R P.st Y σ) :
    T21.pairs (fun i j => (product Y (σ i) (σ j) - tau t i j) ^ 2) < (gR P.st : ℝ) / 100 := by
  have := h Y hY A σ f c
  have n : (0 : ℝ) ≤ 3 * P.n := by positivity
  by_contra! g
  have := mul_nonneg n (sub_nonneg.mpr g)
  linarith

/-- A piece with the larger bound: all edges are short. -/
theorem gR_cases (st : ℕ) : gR st = 239 ∧ (∀ k < 57, 20 ≤ loS (sta st k)) ∨ gR st = 149 := by
  unfold gR
  cases h : shortK st
  · exact .inr rfl
  · refine .inl ⟨rfl, fun k hk => Nat.le_of_ble_eq_true (allN_sound h k hk)⟩
theorem Cells.short {R : RW} {st : ℕ} {Y : Config} {σ : Equiv.Perm Label} (c : Cells R st Y σ) (h : ∀ k < 57, 20 ≤ loS (sta st k)) :
    ∀ k < 57, chord Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z)) ≤ con% := fun k hk => by
  rcases c k hk with ⟨a, -⟩ | ⟨-, b, -⟩
  · exact a
  · exact absurd (h k hk) (by omega)

/-! ### Rules for the cells -/
/-- the state of the interval from lane `lo` to lane `hi` -/
def iv (lo hi : ℕ) : ℕ := lo + 64 * hi
theorem lo_iv {lo hi : ℕ} (h : lo < 64) : loS (iv lo hi) = lo := by show (lo + 64 * hi) % 64 = lo; omega
theorem hi_iv {lo hi : ℕ} (h : lo < 64) : hiS (iv lo hi) = hi := by show (lo + 64 * hi) / 64 = hi; omega
theorem loS_lt (s : ℕ) : loS s < 64 := Nat.mod_lt _ (by norm_num)
theorem cell_short {Y : Config} {y z : Label} (h : chord Y y z ≤ con%) : Cell (iv 21 60) Y y z := by
  unfold Cell; rw [lo_iv (by norm_num), hi_iv (by norm_num)]
  exact .inl ⟨h, by norm_num, fun g => absurd g (by norm_num), fun g => absurd g (by norm_num)⟩
theorem cell_long {Y : Config} {y z : Label} (h : con% < chord Y y z) : Cell (iv 0 20) Y y z := by
  unfold Cell; rw [lo_iv (by norm_num), hi_iv (by norm_num)]
  exact .inr ⟨h, by norm_num, fun g => absurd g (by norm_num), fun g => absurd g (by norm_num)⟩
theorem nx_mono : ∀ j < 61, ∀ i < j + 1, (21 ≤ i ∨ j ≤ 20) → nx i ≤ nx j := by decide +kernel
theorem nod_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 60) (g : 21 ≤ i ∨ j ≤ 20) : nod i ≤ nod j := by
  have : (nx i : ℝ) ≤ nx j := by exact_mod_cast nx_mono j (by omega) i (by omega) g
  unfold nod; linarith
/-- A larger interval is a weaker condition. -/
theorem Cell.mono {s s' : ℕ} (h0 : loS s < hiS s) (h1 : loS s' ≤ loS s) (h2 : hiS s ≤ hiS s') (h3 : hiS s' ≤ 60) {Y : Config} {y z : Label}
    (c : Cell s Y y z) : Cell s' Y y z := by
  rcases c with ⟨a, b, l, h⟩ | ⟨a, b, l, h⟩
  · exact .inl ⟨a, by omega, fun g => (nod_mono h1 (by omega) (by omega)).trans (l (by omega)), fun g => (h (by omega)).trans (nod_mono h2 h3 (by omega))⟩
  · exact .inr ⟨a, by omega, fun g => (nod_mono h1 (by omega) (by omega)).trans (l (by omega)), fun g => (h (by omega)).trans (nod_mono h2 h3 (by omega))⟩
/-- An interval is divided at any of its inner nodes (at 20 or 21: long and other chords). -/
theorem Cell.split {s : ℕ} (m : ℕ) {Y : Config} {y z : Label} (c : Cell s Y y z) (_h1 : loS s < m) (h2 : m < hiS s) (h3 : hiS s ≤ 60) :
    Cell (iv (loS s) m) Y y z ∨ Cell (iv m (hiS s)) Y y z := by
  have e1 := loS_lt s
  unfold Cell at c ⊢
  rw [lo_iv e1, hi_iv e1, lo_iv (show m < 64 by omega), hi_iv (show m < 64 by omega)]
  rcases c with ⟨a, b, l, h⟩ | ⟨a, b, l, h⟩
  · by_cases g : 21 < m
    · rcases le_total (nod m) (product Y y z) with q | q
      · exact .inr (.inl ⟨a, b, fun _ => q, h⟩)
      · exact .inl (.inl ⟨a, g, l, fun _ => q⟩)
    · exact .inr (.inl ⟨a, b, fun g' => absurd g' g, h⟩)
  · by_cases g : m < 20
    · rcases le_total (nod m) (product Y y z) with q | q
      · exact .inr (.inr ⟨a, g, fun _ => q, h⟩)
      · exact .inl (.inr ⟨a, b, l, fun _ => q⟩)
    · exact .inl (.inr ⟨a, b, l, fun g' => absurd g' g⟩)
theorem Cell.symm {s : ℕ} {Y : Config} {y z : Label} (c : Cell s Y y z) : Cell s Y z y := by
  have e : chord Y z y = chord Y y z := norm_sub_rev ..
  have e' : product Y z y = product Y y z := real_inner_comm ..
  unfold Cell at c ⊢
  rwa [e, e']
end T21.One
#print axioms T21.One.PieceSound.near
#print axioms T21.One.Cell.mono
#print axioms T21.One.Cell.split
