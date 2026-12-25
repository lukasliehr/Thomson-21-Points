import T21.FanPlane
import T21.HullCliqueTile

/-! A 3-cycle of the hull that is not a face contains exactly one point: the third vertices of the inner faces at its three
edges are the same point. -/

namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem apex_pos {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < inner ℝ n (Y i)) {i j k x : Label} (tile : {i, j, x} ∈ A.tiles) (ij : i ≠ j) (ix : i ≠ x)
    (jx : j ≠ x) (jk : j ≠ k) (xk : x ≠ k) (ek : adjacent A.mask i k = true) (ex : adjacent A.mask i x = true) {u v w : ℝ}
    (wp : 0 < w) (model : Y x = u • Y i + v • Y j + w • Y k) : 0 < v := by
  rcases lt_trichotomy v 0 with neg | zero | pp
  · have solved : Y k = (-u/w) • Y i + (-v/w) • Y j + (1/w) • Y x := by
      rw [model, smul_add, smul_add, smul_smul, smul_smul, smul_smul, one_div, inv_mul_cancel₀ wp.ne', one_smul,
        show -u/w = -(w⁻¹*u) by ring, show -v/w = -(w⁻¹*v) by ring, neg_smul, neg_smul]
      abel
    exact absurd solved (A.no_inner_ray hy hh cap tile ij ix jx jk xk ek (div_pos (neg_pos.mpr neg) wp) (one_div_pos.mpr wp))
  · exfalso
    obtain ⟨F⟩ := tangent_frame (Y i) (hy.2 i)
    rw [zero, zero_smul, add_zero] at model
    have proj := congrArg F.project model
    simp only [map_add, map_smul, F.root (hy.2 i), smul_zero, zero_add] at proj
    have arg : (F.project (Y x)).arg = (F.project (Y k)).arg := by
      rw [proj, Complex.real_smul, Complex.arg_real_mul _ wp]
    exact xk (A.azimuth_injective hy hh cap F ex ek arg)
  · exact pp

/-- The inner face at the edge `ij` of a 3-cycle that is not a face. -/
theorem Faceted.inner_apex {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < inner ℝ n (Y i))
    {i j k : Label} (cy : triangle A.mask i j k) (hh : 0 ≤ h) (h2 : 1 ≤ 2*h^2) (no : {i, j, k} ∉ A.tiles) :
    ∃ x : Label, {i, j, x} ∈ A.tiles ∧ i ≠ x ∧ j ≠ x ∧ k ≠ x ∧
      ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ Y x = u • Y i + v • Y j + w • Y k := by
  have ej := cy.2.2.2.1
  have ek : adjacent A.mask i k = true := (A.mask_sym ..).trans cy.2.2.2.2.2
  let det (p : Label) := sideMap (Y i) (Y j) (Y p)
  have ck : det k ≠ 0 := A.clique_side_nonzero hy cap cy hh h2
  obtain ⟨ij, s, hs, si, sj⟩ := (A.edge ..).mp ej
  obtain ⟨z, iz, jz, rfl⟩ := third_of_tile (A.tile_card hs) ij si sj
  have nz : det z ≠ 0 := A.side_nonzero hy hh cap hs ij iz jz
  have choose : ∃ x : Label, i ≠ x ∧ j ≠ x ∧ {i, j, x} ∈ A.tiles ∧ 0 < det x * det k := by
    rcases lt_or_gt_of_ne (mul_ne_zero nz ck) with neg | pos
    · obtain ⟨y, iy, jy, _, face, opp⟩ := A.other_side hy hh cap hs ij iz jz
      refine ⟨y, iy, jy, face, ?_⟩
      change det z * det y < 0 at opp
      rcases mul_neg_iff.mp opp with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases mul_neg_iff.mp neg with ⟨c, d⟩ | ⟨c, d⟩ <;>
        first | exact mul_pos b d | exact mul_pos_of_neg_of_neg b d | linarith only [a, c]
    · exact ⟨z, iz, jz, hs, pos⟩
  obtain ⟨x, ix, jx, tile, pos⟩ := choose
  have same : x ≠ k := fun e => no (e ▸ tile)
  let u := sideMap (Y x) (Y j) (Y k) / det k
  let v := sideMap (Y i) (Y x) (Y k) / det k
  let w := det x / det k
  have wp : 0 < w := by rcases mul_pos_iff.mp pos with ⟨a, b⟩ | ⟨a, b⟩; exact div_pos a b; exact div_pos_of_neg_of_neg a b
  have model : Y x = u • Y i + v • Y j + w • Y k := basis_expand _ _ _ _ ck
  have ex : adjacent A.mask i x = true := (A.edge ..).mpr ⟨ix, _, tile, by simp, by simp⟩
  have ex' : adjacent A.mask j x = true := (A.edge ..).mpr ⟨jx, _, tile, by simp, by simp⟩
  have tile' : {j, i, x} ∈ A.tiles := by rw [Finset.insert_comm]; exact tile
  have model' : Y x = v • Y j + u • Y i + w • Y k := by rw [model]; abel
  exact ⟨x, tile, ix, jx, same.symm, u, v, w, apex_pos A hy hh cap tile' ij.symm jx ix cy.2.2.1.symm same cy.2.2.2.2.1 ex' wp model',
    apex_pos A hy hh cap tile ij ix jx cy.2.1 same ek ex wp model, wp, model⟩

end
end T21.CaseGeometry
