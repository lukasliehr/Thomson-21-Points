import T21.OneState

/-! # Pieces and covers of a hull: statements

A piece is a hull `R` with a number `st` that holds the allowed cells of its 57 edges (twelve bits for an edge). `Excl` and `Bound` are what the
certificates prove for a piece; `Starts` is what the search for long edges proves for a hull. The cover (`T21/CovSound.lean`) puts them together. -/
noncomputable section
namespace T21.Cov
open T21.One T21.One.K CaseGeometry

/-- No minimizer with the hull `R` has its edges in the cells of `st`. -/
def Excl (R : RW) (st : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Cells R st Y σ → False
/-- A minimizer with its edges in the cells of `st` is close to the products `t`: the Gram distance is below `gR st / 100`,
which is `2.39` if no edge of the box can be long, and `1.49` otherwise. -/
def Bound (R : RW) (t : List ℕ) (st : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Cells R st Y σ →
    T21.pairs (fun i j => (product Y (σ i) (σ j) - tau t i j) ^ 2) < (gR st : ℝ) / 100
/-- A minimizer with the hull `r` has, after a relabelling, its edges in the cells of one of the start boxes of the list. -/
def Starts (r : ℕ) (R : RW) (L : List ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, (∃ σ : Equiv.Perm Label, ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) →
    ∃ c ∈ L, ∃ σ : Equiv.Perm Label, Fits R A σ ∧ Cells R c Y σ

/-- A certificate without the term of the Gram distance. -/
theorem Excl.of_piece {R : RW} {t : List ℕ} {P : PC} (h : PieceSound R t P) (n : P.n = 0) : Excl R P.st :=
  fun _ hY A _ f c => h.absurd n hY A f c
theorem Bound.of_piece {R : RW} {t : List ℕ} {P : PC} (h : PieceSound R t P) : Bound R t P.st :=
  fun _ hY A _ f c => h.near hY A f c
theorem Excl.bound {R : RW} {t : List ℕ} {st : ℕ} (h : Excl R st) : Bound R t st :=
  fun Y hY A σ f c => (h Y hY A σ f c).elim

/-- Two rows with the same hull and the same list of edges, but with another order of the sides of the faces (the first side of a face is the one that
may be long), have the same pieces. -/
theorem Excl.row {R R' : RW} {st : ℕ} (h : Excl R' st) (a : R'.adj = R.adj) (e : R'.es = R.es) : Excl R st :=
  fun Y hY A σ f c => h Y hY A σ (fun i j => (f i j).trans (by unfold ad; rw [a])) (by unfold Cells at c ⊢; rwa [e])
theorem Bound.row {R R' : RW} {t : List ℕ} {st : ℕ} (h : Bound R' t st) (a : R'.adj = R.adj) (e : R'.es = R.es) : Bound R t st :=
  fun Y hY A σ f c => h Y hY A σ (fun i j => (f i j).trans (by unfold ad; rw [a])) (by unfold Cells at c ⊢; rwa [e])

/-- The soundness of the kernel check of a piece, without its geometric hypotheses. -/
def PieceAll : Prop := ∀ R t P, rowK R = true → pieceB R t P = true → PieceSound R t P
theorem PieceAll.excl (h : PieceAll) {R : RW} {t : List ℕ} {P : PC} (r : rowK R = true) (c : pieceB R t P = true) (n : P.n = 0) : Excl R P.st :=
  Excl.of_piece (h R t P r c) n
theorem PieceAll.bound (h : PieceAll) {R : RW} {t : List ℕ} {P : PC} (r : rowK R = true) (c : pieceB R t P = true) : Bound R t P.st :=
  Bound.of_piece (h R t P r c)
theorem pieceAll (T : PieceTheorem) (h07 : Known) : PieceAll := T h07
end T21.Cov
