import T21.HullDartMap
namespace T21.Hull27.Atlas.Regular
open T21.Hull27.Darts Finset Module Matrix
open scoped Classical
noncomputable section
variable {A : Atlas} (r : A.Regular) (hp : A.Pure)

include r in
theorem edge_count : Fintype.card (Ends A)=2*Fintype.card (Seg A) := by
  rw [←Fintype.card_congr r.bij]
  simp [Dart]

theorem total_nbr (A : Atlas) : (∑ i,(A.nbr i).card)=Fintype.card (Ends A) := by
  let equiv : (Σ i,↥(A.nbr i)) ≃ Ends A :=
    ⟨fun x => ⟨(x.1,x.2.val),mem_nbr.mp x.2.property⟩,
      fun e => ⟨e.val.1,⟨e.val.2,mem_nbr.mpr e.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
  rw [←Fintype.card_congr equiv,Fintype.card_sigma]
  simp only [Fintype.card_coe]

include r hp in
theorem face_count : Fintype.card (Ends A)=3*Fintype.card ↥A.surface := by
  have single (f : A.surface) : (univ.filter (fun e => A.leftFace e = f)).card=3 := by
    obtain ⟨e,_,he⟩ := mem_image.mp f.2
    have eq : A.leftFace e=f := Subtype.ext he
    have fiber : univ.filter (fun d => A.leftFace d = f) = {e,r.advance e,r.advance (r.advance e)} := by
      ext d
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro h
        exact r.tile_fiber hp e d (congrArg Subtype.val (eq.trans h.symm))
      · rintro (rfl|rfl|rfl)
        · exact eq
        · exact (show A.leftFace (r.advance e)=A.leftFace e from Subtype.ext (r.advances_face hp e)).trans eq
        · apply Subtype.ext;change A.tile _=_
          rw [r.advances_face hp,r.advances_face hp];exact he
    have ⟨x,y,z⟩ := r.triangle_vertices hp e
    have ne1 : e≠r.advance e := fun h => x (congrArg (fun d : Ends A => d.val.1) h)
    have ne2 : e≠r.advance (r.advance e) := by
      intro h
      have t := congrArg (fun d : Ends A => d.val.1) h
      change e.val.1=(r.advance (r.advance e)).val.1 at t
      rw [r.advance_twice hp] at t
      exact z t.symm
    have ne3 : r.advance e≠r.advance (r.advance e) := fun h => y (congrArg (fun d : Ends A => d.val.1) h)
    rw [fiber]
    simp [ne1,ne2,ne3]
  have total := Finset.sum_card_fiberwise_eq_card_filter (s:=univ) (t:=univ) (g:=A.leftFace)
  simpa [single,mul_comm] using total.symm

include r hp in
theorem connected_component (link : Linked (relation A) (support (relation A))) :
    components (r.surfaceMap hp)=1 := by
  let M := r.surfaceMap hp
  let K := LinearMap.ker (grad M.src).mulVecLin
  let probe : K →ₗ[ℝ] ℝ := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Label => ℝ) 0).comp K.subtype
  have point (i : Label) : i∈support (relation A) := by rw [relation_support r];simp
  have inj : Function.Injective probe := by
    refine (injective_iff_map_eq_zero probe).mpr ?_
    intro x hx
    have val := (grad_ker _ _).mp x.property
    have cl : ClosedOn (relation A) (support (relation A)) (fun i => x.val i=0) := by
      intro i j _ _ e hi
      obtain ⟨d,s,t⟩ := (r.identifies i j).mp (relation_edge.mp e)
      rw [←t]
      rw [←s] at hi
      exact (val d).symm.trans hi
    apply Subtype.ext
    funext i
    exact link _ cl 0 (point 0) hx i (point i)
  have hi : finrank ℝ K ≤ 1 := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  exact le_antisymm hi (components_pos _)

include r hp in
theorem euler_ineq (link : Linked (relation A) (support (relation A))) :
    21+Fintype.card ↥A.surface ≤ Fintype.card (Seg A)+2 := by
  let M := r.surfaceMap hp
  have one : components M=1 := r.connected_component hp link
  have v : (grad M.src).rank+components M=21 := by
    simpa [Matrix.rank,components,finrank_pi,Label,Vertex] using (grad M.src).mulVecLin.finrank_range_add_finrank_ker
  have f : (grad M.face).rank+components M=Fintype.card ↥A.surface := by
    rw [components_dual M]
    simpa [Matrix.rank,finrank_pi] using (grad M.face).mulVecLin.finrank_range_add_finrank_ker
  have e : (grad M.src).rank+finrank ℝ (LinearMap.ker (grad M.src)ᵀ.mulVecLin)=Fintype.card (Seg A) := by
    rw [← Matrix.rank_transpose (grad M.src)]
    simpa [Matrix.rank,finrank_pi] using (grad M.src)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have le : (grad M.face).rank ≤ finrank ℝ (LinearMap.ker (grad M.src)ᵀ.mulVecLin) :=
    Submodule.finrank_mono (boundary_zero M)
  omega
end
end T21.Hull27.Atlas.Regular
