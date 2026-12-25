import T21.Rows
import T21.RefMain

/-! # The main theorem from the open statements

`Open Dom FL` collects what the parts have to prove; `thomson21_of` is the main theorem from it. The reference configuration (`S06_proof`) and the
existence of a minimizer are proved and do not occur in `Open`. -/

namespace T21
open Finset CaseGeometry

/-- The open statements. `FL` is the list of the hulls that are left, `Dom` the domain of the ball part. -/
structure Open (Dom : Config → Prop) (FL : List ℕ) : Prop where
  /-- helper B: separation, support height, contacts, 3-cycles, charged edges -/
  known : Known
  /-- helpers C, X: the hull of every minimizer is in the list -/
  hulls : Known → SHull FL
  /-- helpers C, Y: a minimizer with one of these hulls lies in the domain, after a relabelling (`Out.near` for an impossible hull) -/
  near : Known → ∀ r ∈ FL, SNear Dom r
  /-- helpers A, Z: a minimizer in the domain is a copy of the reference -/
  ends : SEnd Dom

/-- A minimizer is congruent to the reference configuration. -/
theorem Open.congruent {Dom : Config → Prop} {FL : List ℕ} (H : Open Dom FL) {Y : Config} (hy : minimizes Y) {p : Fin 10 → ℝ}
    (cr : Critical p) : Congruent Y (conf p) := by
  let A := chooseFacets hy.1 (by norm_num : (0 : ℝ) ≤ cap%) (H.known.s19 Y hy)
  obtain ⟨r, hr, row⟩ := H.hulls H.known Y hy A
  obtain ⟨σ, d⟩ := H.near H.known r hr Y hy A row
  exact congruent_perm σ (H.ends p cr (Y ∘ σ) (minimizes_perm hy σ) d)

/-- **The main theorem from the open statements.** -/
theorem thomson21_of {Dom : Config → Prop} {FL : List ℕ} (H : Open Dom FL) : Thm21 := by
  obtain ⟨p, cr, un, dg, e1, e2, ad, sy⟩ := S06_proof
  refine ⟨p, cr, un, dg, e1, e2, ad, fun Y hy => ?_, sy⟩
  obtain ⟨Z, hz⟩ := exists_minimizer Y hy
  have e : energy Z = F p := energy_congruent (H.congruent hz cr)
  refine ⟨e ▸ hz.2 Y hy, fun h => ?_, fun h => energy_congruent h⟩
  exact H.congruent ⟨hy, fun W hw => h ▸ e ▸ hz.2 W hw⟩ cr

end T21
