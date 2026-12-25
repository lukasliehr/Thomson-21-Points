import T21.HullBoundaryTiles
import T21.PhysicalOrientation
namespace T21.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

def sideMap (a b : V) : V →ₗ[ℝ] ℝ where
  toFun := PhysicalFace.oriented a b
  map_add' v w := by simp [PhysicalFace.oriented]; ring
  map_smul' c v := by simp [PhysicalFace.oriented]; ring
theorem side_first (a b : V) : sideMap a b a=0 := by change PhysicalFace.oriented a b a=0; unfold PhysicalFace.oriented; ring
theorem side_second (a b : V) : sideMap a b b=0 := by change PhysicalFace.oriented a b b=0; unfold PhysicalFace.oriented; ring
theorem side_cyclic (a b c : V) : sideMap b c a = sideMap a b c := by change PhysicalFace.oriented _ _ _ = PhysicalFace.oriented _ _ _; unfold PhysicalFace.oriented; ring
theorem span_pair_side (Y : Config) (i j : Label) :
    geomCell Y {i,j} ⊆ {x | sideMap (Y i) (Y j) x=0} := by
  apply convexHull_min _ (convex_hyperplane ((sideMap _ _).isLinear) 0)
  rintro _ ⟨l,hl,rfl⟩
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact side_first _ _
  · exact side_second _ _

theorem basis_expand (a b c d : V) (nz : sideMap a b c ≠ 0) :
    d=(sideMap d b c/sideMap a b c) • a+(sideMap a d c/sideMap a b c) • b+(sideMap a b d/sideMap a b c) • c := by
  apply ext_inner_left ℝ
  intro n
  simp only [inner_add_right,real_inner_smul_right]
  have e := PhysicalFace.four_vectors n a b c d
  change ⟪n,d⟫*sideMap a b c=⟪n,a⟫*sideMap d b c+⟪n,b⟫*sideMap a d c+⟪n,c⟫*sideMap a b d at e
  field_simp [nz]
  linarith only [e]

theorem normalize_scale (x : V) {t : ℝ} (ht : 0<t) :
    ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

theorem boundary_same_ray {Y : Config} (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (v : V)
    (sa : a • v∈frontier (convexHull ℝ (Set.range Y))) (sb : b • v∈frontier (convexHull ℝ (Set.range Y))) :
    a • v=b • v := by
  obtain ⟨F,_,rule⟩ := radial_boundary hy hh cap
  apply F.injective
  rw [rule _ sa,rule _ sb,normalize_scale _ ha,normalize_scale _ hb]

theorem Faceted.tile_boundary {Y} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {s} (hs : s∈A.tiles) :
    geomCell Y s ⊆ frontier (convexHull ℝ (Set.range Y)) := by
  rw [A.boundary_tiles hy hh cap]
  exact Set.subset_iUnion_of_subset s (Set.subset_iUnion_of_subset hs (Set.Subset.rfl))

theorem normalized_triple (Y : Config) (i j k : Label) {a b c : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (ht : 0<a+b+c) :
    (a+b+c)⁻¹ • (a • Y i+b • Y j+c • Y k) ∈ geomCell Y {i,j,k} := by
  let t := a+b+c
  let w : Fin 3 → ℝ := ![t⁻¹*a,t⁻¹*b,t⁻¹*c]
  let pt : Fin 3 → V := ![Y i,Y j,Y k]
  have mem (l : Label) (hl : l∈({i,j,k}:Finset Label)) : Y l∈geomCell Y {i,j,k} :=
    subset_convexHull ℝ _ ⟨l,hl,rfl⟩
  have z := (convex_convexHull ℝ (Y '' (({i,j,k}:Finset Label):Set Label))).sum_mem
    (w:=w) (z:=pt) (t:=univ)
    (fun l _ => by fin_cases l <;> first | exact mul_nonneg (inv_nonneg.mpr ht.le) ha |
        exact mul_nonneg (inv_nonneg.mpr ht.le) hb | exact mul_nonneg (inv_nonneg.mpr ht.le) hc)
    (by rw [Fin.sum_univ_three]; change t⁻¹*a+t⁻¹*b+t⁻¹*c=1; rw [←mul_add,←mul_add,inv_mul_cancel₀ ht.ne'])
    (fun l _ => by fin_cases l <;> apply mem <;> simp)
  rw [Fin.sum_univ_three] at z
  change (t⁻¹*a) • Y i+(t⁻¹*b) • Y j+(t⁻¹*c) • Y k ∈ _ at z
  change t⁻¹ • (a • Y i+b • Y j+c • Y k) ∈ convexHull ℝ (Y '' (({i,j,k}:Finset Label):Set Label))
  simp only [smul_add,smul_smul]
  exact z

end
end T21.CaseGeometry
