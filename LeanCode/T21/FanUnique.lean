import T21.FanEdge

/-! The pair opposite to an edge of the hull determines the edge, whenever the two faces at the edge form a
strictly convex quadrilateral: the arc between the two opposite points starts inside the face at the edge.
This replaces the count of common contacts (A18) in the charging argument. -/

namespace T21
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

namespace Unique
/-- The cosine of the angle at `a` between `b` and `p`, times the two sines. -/
def ang (a b p : V) : ℝ := ⟪b, p⟫ - ⟪a, b⟫ * ⟪a, p⟫

theorem coefficient {a b z : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ab : 0 < 1 - ⟪a, b⟫ ^ 2) {x y : ℝ}
    (e : z = x • a + y • b) (h : 0 < ⟪b, z⟫ - ⟪a, b⟫ * ⟪a, z⟫) : 0 < y := by
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have : ⟪b, z⟫ - ⟪a, b⟫ * ⟪a, z⟫ = y * (1 - ⟪a, b⟫ ^ 2) := by
    rw [e]; simp only [inner_add_right, real_inner_smul_right, aa, bb, real_inner_comm a b]; ring
  rw [this] at h
  exact pos_of_mul_pos_left h ab.le

/-- The arc from `p` to `q` meets the inside of the edge `ab`. -/
theorem crosses {a b p q : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ab : 0 < 1 - ⟪a, b⟫ ^ 2)
    (opp : sideMap a b p * sideMap a b q < 0)
    (h1 : 0 < |sideMap a b q| * ang a b p + |sideMap a b p| * ang a b q)
    (h2 : 0 < |sideMap a b q| * ang b a p + |sideMap a b p| * ang b a q) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ |sideMap a b q| • p + |sideMap a b p| • q = x • a + y • b := by
  set s := sideMap a b p with hs
  set t := sideMap a b q with ht
  set z := |t| • p + |s| • q with hz
  have s0 : s ≠ 0 := by rintro e; rw [e] at opp; simp at opp
  have flat : sideMap a b z = 0 := by
    rw [hz, map_add, map_smul, map_smul, ← hs, ← ht, smul_eq_mul, smul_eq_mul]
    rcases mul_neg_iff.mp opp with ⟨u, v⟩ | ⟨u, v⟩
    · rw [abs_of_pos u, abs_of_neg v]; ring
    · rw [abs_of_neg u, abs_of_pos v]; ring
  have ex := basis_expand a b p z s0
  rw [flat, zero_div, zero_smul, add_zero] at ex
  refine ⟨_, _, ?_, ?_, ex⟩
  · refine coefficient hb ha (by rwa [real_inner_comm]) (ex.trans (add_comm _ _)) ?_
    rw [hz]; simp only [inner_add_right, real_inner_smul_right]
    unfold ang at h2; linarith
  · refine coefficient ha hb ab ex ?_
    rw [hz]; simp only [inner_add_right, real_inner_smul_right]
    unfold ang at h1; linarith
end Unique

theorem perm1 (i j p : Label) : ({i, p, j} : Finset Label) = {i, j, p} := by ext; simp; tauto
theorem perm2 (i j p : Label) : ({j, p, i} : Finset Label) = {i, j, p} := by ext; simp; tauto

theorem CaseGeometry.Faceted.same_edge {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫) {i j i' j' p : Label} {q : V}
    (t1 : {i, j, p} ∈ A.tiles) (t2 : {i', j', p} ∈ A.tiles)
    (ij : i ≠ j) (ip : i ≠ p) (jp : j ≠ p) (ip' : i' ≠ p) (jp' : j' ≠ p)
    {u v x y u' v' x' y' : ℝ} (u0 : 0 ≤ u) (v0 : 0 < v) (x0 : 0 < x) (y0 : 0 < y)
    (u0' : 0 ≤ u') (v0' : 0 < v') (x0' : 0 < x') (y0' : 0 < y')
    (e : u • Y p + v • q = x • Y i + y • Y j) (e' : u' • Y p + v' • q = x' • Y i' + y' • Y j') :
    ({i, j} : Finset Label) = {i', j'} := by
  obtain ⟨w, w1, w2⟩ : ∃ w : V, w = (v' * x) • Y i + (v' * y) • Y j + (v * u' + 1) • Y p ∧
      w = (v * x') • Y i' + (v * y') • Y j' + (v' * u + 1) • Y p := by
    refine ⟨_, rfl, ?_⟩
    have h1 : (v' * x) • Y i + (v' * y) • Y j = v' • (u • Y p + v • q) := by rw [e]; simp only [smul_add, smul_smul]
    have h2 : (v * x') • Y i' + (v * y') • Y j' = v • (u' • Y p + v' • q) := by rw [e']; simp only [smul_add, smul_smul]
    rw [h1, h2]; simp only [smul_add, smul_smul, add_smul]; rw [mul_comm v v']; abel
  have a1 := mul_pos v0' x0; have a2 := mul_pos v0' y0; have a3 : 0 < v * u' + 1 := by positivity
  have b1 := mul_pos v0 x0'; have b2 := mul_pos v0 y0'; have b3 : 0 < v' * u + 1 := by positivity
  have p1 : (v' * x + v' * y + (v * u' + 1))⁻¹ • w ∈ geomCell Y {i, j, p} :=
    by
    rw [w1]; exact normalized_triple Y i j p a1.le a2.le a3.le (by linarith only [a1, a2, a3])
  have p2 : (v * x' + v * y' + (v' * u + 1))⁻¹ • w ∈ geomCell Y {i', j', p} :=
    by
    rw [w2]; exact normalized_triple Y i' j' p b1.le b2.le b3.le (by linarith only [b1, b2, b3])
  have eq := boundary_same_ray hy hh cap (inv_pos.mpr (by linarith only [a1, a2, a3] : 0 < v' * x + v' * y + (v * u' + 1)))
    (inv_pos.mpr (by linarith only [b1, b2, b3] : 0 < v * x' + v * y' + (v' * u + 1))) w (A.tile_boundary hy hh cap t1 p1) (A.tile_boundary hy hh cap t2 p2)
  have both : (v' * x + v' * y + (v * u' + 1))⁻¹ • w ∈ geomCell Y {i, j, p} ∩ geomCell Y {i', j', p} := ⟨p1, by rw [eq]; exact p2⟩
  rw [A.tile_intersection hy hh cap t1 t2] at both
  have c0 : (v' * x + v' * y + (v * u' + 1))⁻¹ ≠ 0 := inv_ne_zero (by linarith only [a1, a2, a3])
  have n1 : sideMap (Y i) (Y p) (Y j) ≠ 0 :=
    A.side_nonzero hy hh cap (by rw [perm1]; exact t1) ip ij jp.symm
  have n2 : sideMap (Y j) (Y p) (Y i) ≠ 0 :=
    A.side_nonzero hy hh cap (by rw [perm2]; exact t1) jp ij.symm ip.symm
  have mi : i ∈ ({i', j', p} : Finset Label) := by
    by_contra bad
    have sub : ({i, j, p} : Finset Label) ∩ {i', j', p} ⊆ {j, p} := by intro z hz; simp at hz bad ⊢; grind
    have zero := span_pair_side Y j p (cell_mono Y sub both)
    change sideMap (Y j) (Y p) _ = 0 at zero
    rw [w1] at zero
    simp only [map_smul, map_add, side_first, side_second, smul_eq_mul, mul_zero, add_zero] at zero
    exact mul_ne_zero c0 (mul_ne_zero a1.ne' n2) zero
  have mj : j ∈ ({i', j', p} : Finset Label) := by
    by_contra bad
    have sub : ({i, j, p} : Finset Label) ∩ {i', j', p} ⊆ {i, p} := by intro z hz; simp at hz bad ⊢; grind
    have zero := span_pair_side Y i p (cell_mono Y sub both)
    change sideMap (Y i) (Y p) _ = 0 at zero
    rw [w1] at zero
    simp only [map_smul, map_add, side_first, side_second, smul_eq_mul, mul_zero, add_zero, zero_add] at zero
    exact mul_ne_zero c0 (mul_ne_zero a2.ne' n1) zero
  simp only [mem_insert, mem_singleton] at mi mj
  have mi := mi.imp id (fun h => h.resolve_right ip)
  have mj := mj.imp id (fun h => h.resolve_right jp)
  ext z; simp only [mem_insert, mem_singleton]
  grind

/-- If the quadrilaterals around two edges are convex and have the same second diagonal, the edges agree. -/
theorem opposite_unique {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y cap%) {i j i' j' p q : Label} (pq : p ≠ q)
    (t1 : {i, j, p} ∈ A.tiles) (t2 : {i, j, q} ∈ A.tiles) (t3 : {i', j', p} ∈ A.tiles) (t4 : {i', j', q} ∈ A.tiles)
    (h1 : 0 < |sideMap (Y i) (Y j) (Y q)| * Unique.ang (Y i) (Y j) (Y p) + |sideMap (Y i) (Y j) (Y p)| * Unique.ang (Y i) (Y j) (Y q))
    (h2 : 0 < |sideMap (Y i) (Y j) (Y q)| * Unique.ang (Y j) (Y i) (Y p) + |sideMap (Y i) (Y j) (Y p)| * Unique.ang (Y j) (Y i) (Y q))
    (h3 : 0 < |sideMap (Y i') (Y j') (Y q)| * Unique.ang (Y i') (Y j') (Y p) + |sideMap (Y i') (Y j') (Y p)| * Unique.ang (Y i') (Y j') (Y q))
    (h4 : 0 < |sideMap (Y i') (Y j') (Y q)| * Unique.ang (Y j') (Y i') (Y p) + |sideMap (Y i') (Y j') (Y p)| * Unique.ang (Y j') (Y i') (Y q)) :
    ({i, j} : Finset Label) = {i', j'} := by
  have sq {a b c : Label} (t : {a, b, c} ∈ A.tiles) : 0 < 1 - ⟪Y a, Y b⟫ ^ 2 := by
    obtain ⟨ab, ac, bc⟩ := tile_ne A t
    have n := A.side_nonzero hy (by norm_num) cap t ab ac bc
    by_contra! bad
    have le := abs_real_inner_le_norm (Y a) (Y b); rw [hy.2, hy.2, mul_one] at le
    have one : ⟪Y a, Y b⟫ ^ 2 = 1 := le_antisymm (by rw [← sq_abs]; nlinarith only [abs_nonneg ⟪Y a, Y b⟫, le]) (by linarith only [bad])
    have s := PhysicalFace.oriented_sq _ _ _ (hy.2 a) (hy.2 b) (hy.2 c)
    apply n
    have e : sideMap (Y a) (Y b) (Y c) = PhysicalFace.oriented (Y a) (Y b) (Y c) := rfl
    rw [e]
    have nn := sq_nonneg (PhysicalFace.oriented (Y a) (Y b) (Y c))
    have : PhysicalFace.oriented (Y a) (Y b) (Y c) ^ 2 ≤ 0 := by
      rw [s]
      rcases mul_self_eq_one_iff.mp ((sq _).symm.trans one) with r | r <;> rw [r] <;> nlinarith [sq_nonneg (⟪Y a, Y c⟫ - ⟪Y b, Y c⟫), sq_nonneg (⟪Y a, Y c⟫ + ⟪Y b, Y c⟫)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this nn)
  obtain ⟨ij, ip, jp⟩ := tile_ne A t1
  obtain ⟨-, iq, jq⟩ := tile_ne A t2
  obtain ⟨ij', ip', jp'⟩ := tile_ne A t3
  obtain ⟨-, iq', jq'⟩ := tile_ne A t4
  have n0 : (0 : ℝ) ≤ cap% := by norm_num
  have o1 := A.opposite_sides hy n0 cap t1 t2 ij ip jp iq jq pq
  have o2 := A.opposite_sides hy n0 cap t3 t4 ij' ip' jp' iq' jq' pq
  obtain ⟨x, y, x0, y0, e⟩ := Unique.crosses (hy.2 i) (hy.2 j) (sq t1) o1 h1 h2
  obtain ⟨x', y', x0', y0', e'⟩ := Unique.crosses (hy.2 i') (hy.2 j') (sq t3) o2 h3 h4
  exact A.same_edge hy n0 cap t1 t3 ij ip jp ip' jp' (abs_nonneg _) (abs_pos.mpr (left_ne_zero_of_mul o1.ne)) x0 y0
    (abs_nonneg _) (abs_pos.mpr (left_ne_zero_of_mul o2.ne)) x0' y0' e e'

end
end T21
