import T21.HullPlanarFan
namespace T21.PlanarFan
open Finset Set
noncomputable section

def Consecutive (S : Finset ℝ) (l r : ℝ) := l∈S ∧ r∈S ∧ l<r ∧ ∀ t∈S,t≤l ∨ r≤t

theorem bracket {S : Finset ℝ} (many : 1<S.card) {t : ℝ}
    (down : ∃ a∈S,a≤t) (up : ∃ a∈S,t≤a) :
    ∃ l r, Consecutive S l r ∧ l≤t ∧ t≤r := by
  classical
  let L := S.filter (·≤t)
  obtain ⟨a,ha,at'⟩ := down
  obtain ⟨l,hl,greatest⟩ := exists_max_image L id ⟨a,mem_filter.mpr ⟨ha,at'⟩⟩
  obtain ⟨ls,lt'⟩ := mem_filter.mp hl
  by_cases higher : ∃ r∈S,l<r
  · obtain ⟨z,hz,lz⟩ := higher
    let R := S.filter (l<·)
    obtain ⟨r,hr,least⟩ := exists_min_image R id ⟨z,mem_filter.mpr ⟨hz,lz⟩⟩
    obtain ⟨rs,lr⟩ := mem_filter.mp hr
    have blank (u : ℝ) (us : u∈S) : u≤l ∨ r≤u := by
      rcases le_or_gt u l with le|gt
      · exact Or.inl le
      · exact Or.inr (least u (mem_filter.mpr ⟨us,gt⟩))
    refine ⟨l,r,⟨ls,rs,lr,blank⟩,lt',?_⟩
    by_contra! rt
    exact lr.not_ge (greatest r (mem_filter.mpr ⟨rs,rt.le⟩))
  · have all (u : ℝ) (us : u∈S) : u≤l := le_of_not_gt (fun h => higher ⟨u,us,h⟩)
    obtain ⟨b,hb,tb⟩ := up
    have tl := tb.trans (all b hb)
    have ne : (S.erase l).Nonempty := by
      apply card_pos.mp; rw [card_erase_of_mem ls]; omega
    obtain ⟨v,hv,most⟩ := exists_max_image (S.erase l) id ne
    obtain ⟨vl,vs⟩ := mem_erase.mp hv
    refine ⟨v,l,⟨vs,ls,lt_of_le_of_ne (all _ vs) vl,?_⟩,(all _ vs).trans lt',tl⟩
    intro u us
    by_cases eq : u=l
    · exact Or.inr eq.ge
    · exact Or.inl (most u (mem_erase.mpr ⟨eq,us⟩))

def fanHull (a b c : ℝ) (S : Finset ℝ) := convexHull ℝ (insert (0:Plane) (rim a b c '' (S:Set ℝ)))

theorem half_mem {a b c A B D : ℝ} {S : Finset ℝ} (zero : 0≤D)
    (edge : ∀ t∈S, A*(rim a b c t).1+B*(rim a b c t).2 ≤ D)
    {p : Plane} (hp : p∈fanHull a b c S) : A*p.1+B*p.2 ≤D := by
  apply (convexHull_min _ (convex_linear A B D)) hp
  rintro v (rfl|⟨t,ht,rfl⟩)
  · change A*0+B*0 ≤D; simpa using zero
  · exact edge t ht

theorem fan_cover {a b c : ℝ} {S : Finset ℝ} (many : 1<S.card)
    (pos : ∀ t∈S,0<quad a b c t) (conv : 0≤c) {p : Plane} (hp : p∈fanHull a b c S) :
    ∃ l r, Consecutive S l r ∧ p∈cell a b c l r := by
  classical
  have sn : S.Nonempty := card_pos.mp (by omega)
  let u := S.min' sn; let v := S.max' sn
  have all (t : ℝ) (ht : t∈S) : u≤t ∧ t≤v := ⟨S.min'_le _ ht,S.le_max' _ ht⟩
  have px : 0≤p.1 := by
    have k := half_mem (A:=-1) (B:=0) (D:=0) (by norm_num) (fun t ht => by
      simpa [rim] using (inv_nonneg.mpr (pos t ht).le)) hp
    linarith only [k]
  have lo : u*p.1 ≤ p.2 := by
    have k := half_mem (A:=u) (B:=-1) (D:=0) (by norm_num) (fun t ht => by
      have e := mul_le_mul_of_nonneg_right (all t ht).1 (inv_nonneg.mpr (pos t ht).le)
      change u*(quad a b c t)⁻¹ + -1*(t*(quad a b c t)⁻¹) ≤ 0
      linarith only [e]) hp
    linarith only [k]
  have hi : p.2 ≤ v*p.1 := by
    have k := half_mem (A:=-v) (B:=1) (D:=0) (by norm_num) (fun t ht => by
      have e := mul_le_mul_of_nonneg_right (all t ht).2 (inv_nonneg.mpr (pos t ht).le)
      change -v*(quad a b c t)⁻¹ + 1*(t*(quad a b c t)⁻¹) ≤ 0
      linarith only [e]) hp
    linarith only [k]
  by_cases p0 : p.1=0
  · obtain ⟨l,r,side,_,_⟩ := bracket many ⟨u,S.min'_mem sn,le_rfl⟩ ⟨v,S.max'_mem sn,(all _ (S.min'_mem sn)).2⟩
    have y0 : p.2=0 := by rw [p0] at lo hi; linarith only [lo,hi]
    have eq : p=0 := Prod.ext p0 y0
    refine ⟨l,r,side,?_⟩
    rw [eq]
    apply subset_convexHull ℝ _; simp
  · have xp : 0<p.1 := lt_of_le_of_ne px (Ne.symm p0)
    obtain ⟨l,r,side,lt',tr⟩ := bracket many ⟨u,S.min'_mem sn,(le_div_iff₀ xp).mpr lo⟩
      ⟨v,S.max'_mem sn,(div_le_iff₀ xp).mpr hi⟩
    refine ⟨l,r,side,cell_mem side.2.2.1 (pos _ side.1) (pos _ side.2.1) p ((le_div_iff₀ xp).mp lt') ((div_le_iff₀ xp).mp tr) ?_⟩
    exact half_mem (A:=a-c*l*r) (B:=b+c*(l+r)) (by norm_num) (fun t ht =>
      chord_at a b c l r t (pos t ht) conv (side.2.2.2 t ht) side.2.2.1.le) hp

end
end T21.PlanarFan
