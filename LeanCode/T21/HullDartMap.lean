import T21.HullDartEncoding
namespace T21.Hull27.Atlas.Regular
open T21.Hull27.Darts Finset
open scoped Classical
noncomputable section
variable {A : Atlas} (r : A.Regular) (hp : A.Pure)

def ringStep (r : A.Regular) (hp : A.Pure) : Equiv.Perm (Dart (Seg A)) :=
  r.bij.trans ((r.step hp).trans r.bij.symm)
theorem step_eq (d : Dart (Seg A)) :
    r.orient (r.ringStep hp d) = r.advance (r.orient d) := r.bij.apply_symm_apply _
def start (r : A.Regular) (d : Dart (Seg A)) := (r.orient d).val.1
def tileOf (r : A.Regular) (d : Dart (Seg A)) := A.leftFace (r.orient d)
theorem next_at (d : Dart (Seg A)) :
    r.start (r.ringStep hp d) = r.start (Darts.rev d) := by
  unfold start
  rw [r.step_eq hp,r.orient_reverse];rfl
theorem end_at (d : Dart (Seg A)) :
    r.start (Darts.rev (r.ringStep hp d)) = A.turn (r.start d) (r.start (Darts.rev d)) := by
  unfold start
  rw [r.orient_reverse,r.step_eq hp,r.orient_reverse];rfl

theorem simple (d e : Dart (Seg A)) (s : r.start d=r.start e) (t : r.start (Darts.rev d)=r.start (Darts.rev e)) : d=e := by
  apply r.orient_bijective.1
  apply Subtype.ext
  unfold start at t
  rw [r.orient_reverse,r.orient_reverse] at t
  exact Prod.ext s t
include r in
theorem identifies (i j : Label) :
    A.edge i j ↔ ∃ d : Dart (Seg A),r.start d=i ∧ r.start (Darts.rev d)=j := by
  constructor
  · intro e
    obtain ⟨d,hd⟩ := r.orient_bijective.2 ⟨(i,j),e⟩
    exact ⟨d,by unfold start;rw [hd],by unfold start;rw [r.orient_reverse,hd];rfl⟩
  · rintro ⟨d,rfl,rfl⟩
    unfold start
    rw [r.orient_reverse]
    exact (r.orient d).property

theorem around_vertex (d e : Dart (Seg A)) (src : r.start d=r.start e) :
    ∃ n : ℕ, (r.ringStep hp ∘ Darts.rev)^[n] d=e := by
  let g := r.ringStep hp ∘ Darts.rev
  let u := r.start d
  let P (x : Label) := ∃ n : ℕ, r.start (g^[n] d)=u ∧ r.start (Darts.rev (g^[n] d))=x
  have go (x) (_ : A.edge x u) (h : P x) : P (A.turn x u) := by
    obtain ⟨n,s,t⟩ := h
    refine ⟨n+1,?_,?_⟩ <;> rw [Function.iterate_succ_apply',show g = r.ringStep hp ∘ Darts.rev from rfl,Function.comp_apply]
    · rw [r.next_at hp,rev_rev]; exact s
    · rw [r.end_at hp,rev_rev];exact congrArg₂ A.turn t s
  have edge (b : Dart (Seg A)) := (r.identifies _ _).mpr ⟨b,rfl,rfl⟩
  have he : A.edge (r.start (Darts.rev e)) u := by rw [show u = r.start e from src];exact r.rev (edge e)
  obtain ⟨n,s,t⟩ := r.cycle u P go _ (r.rev (edge d)) ⟨0,rfl,rfl⟩ _ he
  exact ⟨n,r.simple _ _ (s.trans src) t⟩

theorem around_face (d e : Dart (Seg A)) (same : r.tileOf d=r.tileOf e) :
    ∃ n : ℕ,(⇑(r.ringStep hp))^[n] d=e := by
  rcases r.tile_fiber hp (r.orient d) (r.orient e) (congrArg Subtype.val same) with f|f|f
  · exact ⟨0,r.orient_bijective.1 f.symm⟩
  · exact ⟨1,r.orient_bijective.1 ((r.step_eq hp d).trans f.symm)⟩
  · refine ⟨2,r.orient_bijective.1 ?_⟩
    change r.orient (r.ringStep hp (r.ringStep hp d))=_
    rw [r.step_eq hp,r.step_eq hp,f]

def surfaceMap (r : A.Regular) (hp : A.Pure) : Map (Seg A) ↥A.surface where
  src := r.start
  face := r.tileOf
  step := r.ringStep hp
  src_onto i := by
    obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<4) (r.degree i))
    obtain ⟨d,hd,_⟩ := (r.identifies i j).mp (mem_nbr.mp hj)
    exact ⟨d,hd⟩
  face_onto f := by
    obtain ⟨e,_,ef⟩ := mem_image.mp f.2
    obtain ⟨d,rfl⟩ := r.orient_bijective.2 e
    exact ⟨d,Subtype.ext ef⟩
  step_src := r.next_at hp
  step_face d := by
    apply Subtype.ext
    change A.tile (r.orient (r.ringStep hp d))=A.tile (r.orient d)
    rw [r.step_eq hp,r.advances_face hp]
  src_cycle := r.around_vertex hp
  face_cycle := r.around_face hp

theorem embedded : Embeds A.edge (r.surfaceMap hp) :=
  ⟨r.simple,r.identifies⟩

theorem fills (eu : 21+Fintype.card ↥A.surface = Fintype.card (Seg A)+2*components (r.surfaceMap hp)) :
    A.Fills := by
  intro L fit zero
  have emb := r.embedded hp
  obtain ⟨p,body⟩ := emb.fill eu L fit zero
  refine ⟨p,fun x y xy => ?_⟩
  obtain ⟨d,hd,hy⟩ := (r.identifies x y).mp xy
  have eq := emb.recover d
  change emb.atlas.turn (r.start d) (r.start (Darts.rev d)) = r.start (Darts.rev (r.ringStep hp d)) at eq
  rw [r.end_at hp,hd,hy] at eq
  rw [←eq]
  exact body x y xy

end
end T21.Hull27.Atlas.Regular
