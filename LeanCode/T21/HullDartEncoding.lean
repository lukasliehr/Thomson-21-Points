import T21.HullLinkCycle
import T21.GlobalDarts

namespace T21.Hull27
open Finset
open scoped Classical
noncomputable section

/-- Oriented edges and their canonical order representatives. -/
abbrev Ends (A : Atlas) := {p : Label × Label // A.edge p.1 p.2}
abbrev Seg (A : Atlas) := {p : Label × Label // A.edge p.1 p.2 ∧ p.1<p.2}

namespace Atlas
variable {A : Atlas}
def tile (A : Atlas) (e : Ends A) : Finset Label := {e.val.1,e.val.2,A.turn e.val.1 e.val.2}
def surface (A : Atlas) := univ.image A.tile
def leftFace (A : Atlas) (e : Ends A) : A.surface := ⟨A.tile e,mem_image_of_mem _ (mem_univ _)⟩

theorem Regular.corner (r : A.Regular) (pure : A.Pure) (e : Ends A) :
    A.Tri e.val.1 e.val.2 (A.turn e.val.1 e.val.2) := by
  obtain ⟨k,f⟩ := pure _ _ e.property
  rw [f.a.next]; exact f

namespace Regular
variable (r : A.Regular) (pure : A.Pure)
include r in
theorem relation_iff (a b : Label) : relation A a b=true ↔ A.edge a b := by simp [relation]

def reverse (r : A.Regular) (e : Ends A) : Ends A := ⟨(e.val.2,e.val.1),r.rev e.property⟩
def advance (r : A.Regular) (e : Ends A) : Ends A :=
  ⟨(e.val.2,A.turn e.val.1 e.val.2),r.post e.property⟩
def orient (r : A.Regular) (e : Darts.Dart (Seg A)) : Ends A :=
  let a : Ends A := ⟨e.2.val,e.2.property.1⟩
  if e.1 then r.reverse a else a

theorem orient_reverse (d : Darts.Dart (Seg A)) : r.orient (Darts.rev d)=r.reverse (r.orient d) := by
  obtain ⟨b,e⟩ := d
  cases b <;> rfl

theorem orient_bijective : Function.Bijective r.orient := by
  constructor
  · rintro ⟨b,⟨⟨i,j⟩,e,ij⟩⟩ ⟨c,⟨⟨k,l⟩,f,kl⟩⟩ same
    change i<j at ij
    change k<l at kl
    have p := congrArg (fun e : Ends A => e.val) same
    cases b <;> cases c <;> simp [orient,reverse] at p <;> obtain ⟨rfl,rfl⟩ := p <;>
      first | rfl | exact (lt_asymm ij kl).elim
  · rintro ⟨⟨i,j⟩,a⟩
    change A.edge i j at a
    rcases lt_or_gt_of_ne (r.ne a) with h|h
    · exact ⟨⟨false,⟨(i,j),a,h⟩⟩,rfl⟩
    · exact ⟨⟨true,⟨(j,i),r.rev a,h⟩⟩,rfl⟩

def bij (r : A.Regular) : Darts.Dart (Seg A) ≃ Ends A := Equiv.ofBijective r.orient r.orient_bijective

include r pure in
theorem advance_twice (e : Ends A) :
    (r.advance (r.advance e)).val=(A.turn e.val.1 e.val.2,e.val.1) := by
  exact Prod.ext rfl (r.corner pure e).b.next

include r pure in
theorem advance_three (e : Ends A) : r.advance (r.advance (r.advance e)) = e := by
  apply Subtype.ext
  change ((r.advance (r.advance e)).val.2,A.turn (r.advance (r.advance e)).val.1 (r.advance (r.advance e)).val.2)=_
  rw [r.advance_twice pure]
  exact Prod.ext rfl (r.corner pure e).c.next

def step (r : A.Regular) (p : A.Pure) : Equiv.Perm (Ends A) :=
  ⟨r.advance,fun e => r.advance (r.advance e),r.advance_three p,r.advance_three p⟩

include r pure in
theorem advances_face (e : Ends A) : A.tile (r.advance e) = A.tile e := by
  have f := r.corner pure e
  change ({e.val.2,A.turn e.val.1 e.val.2,A.turn e.val.2 (A.turn e.val.1 e.val.2)} : Finset Label) = _
  rw [f.b.next]
  ext i; simp [tile]; tauto

include r pure in
theorem triangle_vertices (e : Ends A) :
    e.val.1≠e.val.2 ∧ e.val.2≠A.turn e.val.1 e.val.2 ∧ A.turn e.val.1 e.val.2≠e.val.1 :=
  ⟨r.ne e.property,r.ne (r.corner pure e).b.edge,r.ne (r.corner pure e).c.edge⟩

include r pure in
theorem tile_source_unique (e f : Ends A) (same : A.tile e=A.tile f) (src : e.val.1=f.val.1) : e=f := by
  obtain ⟨⟨a,b⟩,ab⟩ := e
  obtain ⟨⟨c,d⟩,cd⟩ := f
  change a=c at src
  subst c
  have g := r.corner pure ⟨(a,b),ab⟩
  have h := r.corner pure ⟨(a,d),cd⟩
  change A.Tri a b (A.turn a b) at g
  change A.Tri a d (A.turn a d) at h
  by_cases bd : b=d
  · subst d; rfl
  change ({a,b,A.turn a b}:Finset Label)={a,d,A.turn a d} at same
  have u : b∈({a,d,A.turn a d}:Finset Label) := by rw [←same];simp
  have v : d∈({a,b,A.turn a b}:Finset Label) := by rw [same];simp
  have ba := (r.ne g.a.edge).symm
  have da := (r.ne h.a.edge).symm
  simp only [mem_insert,mem_singleton] at u v
  have eqb := (u.resolve_left ba).resolve_left bd
  have eqd := (v.resolve_left da).resolve_left (Ne.symm bd)
  have cyc1 : A.Arc b a d := by rw [eqb]; exact h.c
  have cyc2 : A.Arc d a b := by rw [eqd]; exact g.c
  exact (cyc1.not_rev r cyc2).elim

include r pure in
theorem tile_fiber (e f : Ends A) (same : A.tile e=A.tile f) :
    f=e ∨ f=r.advance e ∨ f=r.advance (r.advance e) := by
  have h : f.val.1∈A.tile e := same.symm ▸ (show f.val.1∈A.tile f by simp [tile])
  simp only [tile,mem_insert,mem_singleton] at h
  rcases h with a|b|c
  · exact Or.inl (r.tile_source_unique pure f e same.symm a)
  · exact Or.inr (Or.inl (r.tile_source_unique pure f _ (same.symm.trans (r.advances_face pure e).symm) b))
  · refine Or.inr (Or.inr (r.tile_source_unique pure f _ ?_ ?_))
    · rw [r.advances_face pure,r.advances_face pure,same]
    · rw [r.advance_twice pure]; exact c


end Regular
end Atlas
end
end T21.Hull27
