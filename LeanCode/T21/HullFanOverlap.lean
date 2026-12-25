import T21.HullFanCover
namespace T21.PlanarFan
open Finset Set
noncomputable section

theorem cell_as_hull (a b c l r : ℝ) : cell a b c l r=fanHull a b c {l,r} := by simp only [cell,fanHull,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
theorem cell_bounds {a b c l r : ℝ} (lr : l<r)
    (hl : 0<quad a b c l) (hr : 0<quad a b c r) {p} (hp : p∈cell a b c l r) :
    0≤p.1 ∧ l*p.1≤p.2 ∧ p.2≤r*p.1 ∧ chord a b c l r p≤1 := by
  rw [cell_as_hull] at hp
  have h (x) (hx : x∈({l,r}:Finset ℝ)) : l≤x ∧ x≤r ∧ 0<quad a b c x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨le_rfl,lr.le,hl⟩
    · exact ⟨lr.le,le_rfl,hr⟩
  have lo := half_mem (A:=l) (B:=-1) (D:=0) (by norm_num) (fun x hx => by
    change l*(quad a b c x)⁻¹ + -1*(x*(quad a b c x)⁻¹) ≤ 0
    linarith only [mul_le_mul_of_nonneg_right (h x hx).1 (inv_nonneg.mpr (h x hx).2.2.le)]) hp
  have hi := half_mem (A:=-r) (B:=1) (D:=0) (by norm_num) (fun x hx => by
    change -r*(quad a b c x)⁻¹ + 1*(x*(quad a b c x)⁻¹) ≤ 0
    linarith only [mul_le_mul_of_nonneg_right (h x hx).2.1 (inv_nonneg.mpr (h x hx).2.2.le)]) hp
  have px : 0≤p.1 := by
    apply nonneg_of_mul_nonneg_right (a:=r-l) _ (sub_pos.mpr lr)
    linarith only [lo,hi]
  refine ⟨px,by linarith only [lo],by linarith only [hi],?_⟩
  apply half_mem (A:=a-c*l*r) (B:=b+c*(l+r)) (by norm_num) _ hp
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · change (a-c*x*r)*(quad a b c x)⁻¹+(b+c*(x+r))*(x*(quad a b c x)⁻¹) ≤ 1
    rw [←mul_inv_cancel₀ hl.ne']; apply le_of_eq; unfold quad; ring
  · change (a-c*l*x)*(quad a b c x)⁻¹+(b+c*(l+x))*(x*(quad a b c x)⁻¹) ≤ 1
    rw [←mul_inv_cancel₀ hr.ne']; apply le_of_eq; unfold quad; ring

theorem endpoint_segment {a b c l r t : ℝ} (lr : l<r) (hl : 0<quad a b c l) (hr : 0<quad a b c r)
    (endpt : t=l ∨ t=r) {p : Plane} (hp : p∈cell a b c l r) (on : p.2=t*p.1) :
    p ∈ convexHull ℝ ({0,rim a b c t}:Set Plane) := by
  let w := quad a b c t*p.1
  have h := cell_bounds lr hl hr hp
  have qt : 0<quad a b c t := endpt.elim (fun e => e ▸ hl) (fun e => e ▸ hr)
  have w0 : 0≤w := mul_nonneg qt.le h.1
  have w1 : w≤1 := by
    have e : chord a b c l r p=w := by
      unfold chord w quad
      rw [on]
      rcases endpt with rfl|rfl <;> ring
    exact e ▸ h.2.2.2
  have h0 : (0:Plane)∈convexHull ℝ ({0,rim a b c t}:Set Plane) := subset_convexHull ℝ _ (by simp)
  have h1 : rim a b c t ∈ convexHull ℝ ({0,rim a b c t}:Set Plane) := subset_convexHull ℝ _ (by simp)
  have blend := (convex_convexHull ℝ ({0,rim a b c t}:Set Plane)) h0 h1 (sub_nonneg.mpr w1) w0 (sub_add_cancel 1 w)
  simp only [smul_zero,zero_add] at blend
  have e : w • rim a b c t=p := by
    apply Prod.ext
    · change (quad a b c t*p.1)*(quad a b c t)⁻¹=p.1
      field_simp
    · change (quad a b c t*p.1)*(t*(quad a b c t)⁻¹)=p.2
      rw [on]; field_simp
      <;> ring
  exact e ▸ blend

theorem ordered_intervals {S : Finset ℝ} {l r u v : ℝ} (h : Consecutive S l r) (g : Consecutive S u v) :
    (l=u ∧ r=v) ∨ r≤u ∨ v≤l := by
  rcases lt_trichotomy l u with lt|eq|gt
  · exact Or.inr (Or.inl ((h.2.2.2 u g.1).resolve_left lt.not_ge))
  · subst u
    left; refine ⟨rfl,le_antisymm ?_ ?_⟩
    · exact (h.2.2.2 v g.2.1).resolve_left g.2.2.1.not_ge
    · exact (g.2.2.2 r h.2.1).resolve_left h.2.2.1.not_ge
  · exact Or.inr (Or.inr ((g.2.2.2 l h.1).resolve_left gt.not_ge))

end
end T21.PlanarFan
