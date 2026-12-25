import T21.GlobalContract
noncomputable section
open Finset
open scoped Classical
namespace T21.Hull27
abbrev Label := Vertex
structure Atlas where
  edge : Label → Label → Prop
  turn : Label → Label → Label

namespace Atlas
variable {A : Atlas} {x u y v z a b : Label}

def nbr (A : Atlas) (x : Label) := univ.filter (A.edge x)

@[simp] theorem mem_nbr : u ∈ A.nbr x ↔ A.edge x u := by simp [nbr]

structure Arc (A : Atlas) (x u y : Label) : Prop where
  edge : A.edge x u
  next : A.turn x u = y

structure Tri (A : Atlas) (x u y : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y x
  c : A.Arc y x u

structure Box (A : Atlas) (x u y v : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y v
  c : A.Arc y v x
  d : A.Arc v x u

theorem Tri.rot (t : A.Tri x u y) : A.Tri u y x := ⟨t.b,t.c,t.a⟩
theorem Box.rot (q : A.Box x u y v) : A.Box u y v x := ⟨q.b,q.c,q.d,q.a⟩

def LocalCycle (A : Atlas) : Prop :=
  ∀ u (P : Label → Prop), (∀ x, A.edge x u → P x → P (A.turn x u)) →
    ∀ x, A.edge x u → P x → ∀ y, A.edge y u → P y

def Short (A : Atlas) : Prop :=
  ∀ x u, A.edge x u → (∃ y, A.Tri x u y) ∨ (∃ y v, A.Box x u y v)

def Full (A : Atlas) : Prop :=
  ∀ x u y, A.edge x u → A.edge u y → A.edge y x → A.Tri x u y ∨ A.Tri y u x

structure Regular (A : Atlas) : Prop where
  rev : ∀ {i j}, A.edge i j → A.edge j i
  ne : ∀ {i j}, A.edge i j → i ≠ j
  degree : ∀ i, 4 ≤ (A.nbr i).card
  cycle : A.LocalCycle
  short : A.Short
  clique : A.Full

abbrev Route := List (Label × Label)

def hit (x u : Label) : ℝ := if x = u then 1 else 0

def flux (L : Route) (i : Label) :=
  (L.map fun e => hit e.1 i - hit e.2 i).sum

def mark (x u a b : Label) : ℝ :=
  hit x a * hit u b - hit x b * hit u a

def wind (L : Route) (a b : Label) :=
  (L.map fun e => mark e.1 e.2 a b).sum

def Fits (A : Atlas) (L : Route) : Prop := ∀ e ∈ L, A.edge e.1 e.2

def Fills (A : Atlas) : Prop :=
  ∀ L : Route, A.Fits L → (∀ i, flux L i = 0) →
    ∃ p : Label → Label → ℝ, ∀ a b, A.edge a b →
      p a b = p b (A.turn a b) ∧ p a b - p b a = wind L a b

structure Sphere (A : Atlas) : Prop extends A.Regular where
  fill : A.Fills

theorem Regular.pre (h : A.Regular) (e : A.edge u y) : ∃ x, A.Arc x u y := by
  rcases h.short _ _ e with ⟨x,t⟩|⟨v,x,q⟩
  · exact ⟨_,t.c⟩
  · exact ⟨_,q.d⟩

theorem Regular.post (h : A.Regular) (e : A.edge x u) : A.edge u (A.turn x u) := by
  rcases h.short _ _ e with ⟨y,t⟩ | ⟨y,v,q⟩
  · rw [t.a.next]; exact t.b.edge
  · rw [q.a.next]; exact q.b.edge

theorem Regular.inj (h : A.Regular) (e : A.edge x u) (f : A.edge y u)
    (he : A.turn x u = A.turn y u) : x = y := by
  let g : {i // A.edge i u} → {i // A.edge i u} := fun i => ⟨A.turn i u,h.rev (h.post i.2)⟩
  have surj : Function.Surjective g := by
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := h.pre (h.rev hj)
    exact ⟨⟨i,hi.edge⟩,Subtype.ext hi.next⟩
  have hin := (Finite.injective_iff_surjective (f:=g)).mpr surj
  exact congrArg Subtype.val (hin (a₁ := ⟨x,e⟩) (a₂ := ⟨y,f⟩) (Subtype.ext he))

theorem Regular.no_small (h : A.Regular) (u : Label) (s : Finset Label)
    (hs : s.card ≤ 3) (hx : x ∈ s) (he : A.edge x u)
    (closed : ∀ i ∈ s, A.turn i u ∈ s) : False :=
  have sub : A.nbr u ⊆ s := fun j hj => h.cycle u (· ∈ s)
    (fun _ _ hi => closed _ hi) x he hx j (h.rev (mem_nbr.mp hj))
  have hle := (h.degree u).trans ((card_le_card sub).trans hs)
  by omega

theorem Regular.back (h : A.Regular) (e : A.edge x u) : A.turn x u ≠ x :=
  fun he => h.no_small u {x} (by simp) (by simp) e
    (fun i hi => by simp only [mem_singleton] at hi ⊢; rw [hi,he])

theorem Arc.not_rev (e : A.Arc x u y) (h : A.Regular) (r : A.Arc y u x) : False :=
  h.no_small u {x,y} ((card_insert_le _ _).trans (by simp)) (by simp) e.edge (by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [e.next,r.next])

def Pure (A : Atlas) : Prop := ∀ x u, A.edge x u → ∃ y, A.Tri x u y
theorem trace_at (h : A.Regular) (p : Label → Label → ℝ)
    (turn : ∀ i j, A.edge i j → p i j = p j (A.turn i j))
    (w : Label) (s : Label → ℝ)
    (jump : ∀ i, A.edge i w → p w i - p i w = s i - s (A.turn i w))
    (hwx : A.edge w x) (hwy : A.edge w y) : p w x - s x = p w y - s y := by
  refine h.cycle w (fun i => p w x - s x = p w i - s i) ?_ x (h.rev hwx) rfl y (h.rev hwy)
  intro i hi e
  linarith [jump i hi, turn i w hi]

end Atlas
def relation (T : Atlas) : AdjTable := fun i j => decide (T.edge i j)
@[simp] theorem relation_hood (T : Atlas) (i) : hood (relation T) i = T.nbr i := by
  ext j; simp [relation]

@[simp] theorem relation_edge {T : Atlas} {i j} : relation T i j = true ↔ T.edge i j :=
  decide_eq_true_iff

theorem relation_support {T : Atlas} (h : T.Regular) : support (relation T) = univ := by
  refine eq_univ_of_forall (fun i => mem_support.mpr ?_)
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (h.degree i))
  exact ⟨j,relation_edge.mpr (Atlas.mem_nbr.mp hj)⟩

theorem full_common {T : Atlas} (h : T.Regular) (hp : T.Pure) {i j}
    (e : T.edge i j) : (T.nbr i ∩ T.nbr j).card = 2 := by
  obtain ⟨a,ta⟩ := hp _ _ e
  obtain ⟨b,tb⟩ := hp _ _ (h.rev e)
  have ne : a ≠ b := by
    intro f
    subst b
    exact ta.a.not_rev h tb.c
  have eq : T.nbr i ∩ T.nbr j = {a,b} := by
    ext k
    rw [mem_inter,Atlas.mem_nbr,Atlas.mem_nbr,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hk,hl⟩
      rcases h.clique i j k e hl (h.rev hk) with t|t
      · exact Or.inl (t.a.next.symm.trans ta.a.next)
      · exact Or.inr (t.b.next.symm.trans tb.a.next)
    · rintro (rfl|rfl)
      · exact ⟨h.rev ta.c.edge,ta.b.edge⟩
      · exact ⟨tb.b.edge,h.rev tb.c.edge⟩
  simp [eq,ne]

theorem relation_mesh {T : Atlas} (h : T.Regular) (hp : T.Pure) : Mesh (relation T) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i _ => ?_,fun i j e => ?_,fun i => ?_⟩
  · exact Bool.eq_iff_iff.mpr (by simp only [relation_edge]; exact ⟨h.rev,h.rev⟩)
  · exact Bool.eq_false_iff.mpr fun e => h.ne (relation_edge.mp e) rfl
  · rw [relation_hood];exact h.degree i
  · rw [relation_hood,relation_hood];exact full_common h hp (relation_edge.mp e)
  · rw [relation_hood]
    intro P f x hx px y hy
    refine h.cycle i P ?_ x (h.rev (Atlas.mem_nbr.mp hx)) px y (h.rev (Atlas.mem_nbr.mp hy))
    intro a e pa
    obtain ⟨b,t⟩ := hp _ _ e
    rw [t.a.next]
    exact f a b (Atlas.mem_nbr.mpr (h.rev e)) (Atlas.mem_nbr.mpr t.b.edge)
      (relation_edge.mpr (h.rev t.c.edge)) pa
variable {G : AdjTable} {s : Finset Vertex}

abbrev Dir (G : AdjTable) (s : Finset Vertex) :=
  {d : Vertex × Vertex // d.1 ∈ s ∧ d.2 ∈ s ∧ G d.1 d.2 = true}

namespace Mesh
variable (m : Mesh G)
include m

def reverse (d : Dir G s) : Dir G s :=
  ⟨(d.val.2,d.val.1),d.2.2.1,d.2.1,(m.sym _ _).trans d.2.2.2⟩

theorem advance_exists (hs : RingSet G s) (d : Dir G s) :
    ∃ e : Dir G s, e.val.1 = d.val.2 ∧ e.val.2 ≠ d.val.1 := by
  have n : ∃ z ∈ hood G d.val.2 ∩ s, z ≠ d.val.1 := by
    by_contra hn
    have sub : hood G d.val.2 ∩ s ⊆ {d.val.1} :=
      fun i hi => mem_singleton.mpr (Classical.byContradiction (fun ne => hn ⟨i,hi,ne⟩))
    have := card_le_card sub
    rw [hs.2.1 _ d.2.2.1,card_singleton] at this
    omega
  obtain ⟨z,hz,ne⟩ := n
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  exact ⟨⟨(d.val.2,z),d.2.2.1,h₂,hood_mem.mp h₁⟩,rfl,ne⟩

def advance (hs : RingSet G s) (d : Dir G s) : Dir G s := Classical.choose (m.advance_exists hs d)

theorem adv (hs : RingSet G s) (d : Dir G s) :
    (m.advance hs d).val.1 = d.val.2 ∧ (m.advance hs d).val.2 ≠ d.val.1 :=
  Classical.choose_spec (m.advance_exists hs d)

theorem inverse (hs : RingSet G s) (d e : Dir G s)
    (h : m.advance hs e = m.reverse d) : e = m.reverse (m.advance hs d) := by
  have h₁ := m.adv hs e
  rw [h] at h₁
  change d.val.2 = e.val.2 ∧ d.val.1 ≠ e.val.1 at h₁
  have h₂ := m.adv hs d
  let z := (m.advance hs d).val.2
  have he : ({d.val.1,z} : Finset Vertex) = hood G d.val.2 ∩ s := by
    apply eq_of_subset_of_card_le
    · intro j hj
      rcases mem_insert.mp hj with hj|hj
      · rw [hj];exact mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans d.2.2.2),d.2.1⟩
      · rw [mem_singleton.mp hj,← h₂.1]
        exact mem_inter.mpr ⟨hood_mem.mpr (m.advance hs d).2.2.2,(m.advance hs d).2.2.1⟩
    · rw [hs.2.1 _ d.2.2.1]
      have ne : d.val.1 ≠ z := Ne.symm h₂.2
      simp [ne]
  have hm : e.val.1 ∈ hood G d.val.2 ∩ s := by
    rw [h₁.1]
    exact mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans e.2.2.2),e.2.1⟩
  rw [← he,mem_insert,mem_singleton] at hm
  exact Subtype.ext (Prod.ext (hm.resolve_left h₁.2.symm) (h₁.1.symm.trans h₂.1.symm))

theorem no_reverse (hs : RingSet G s) (d : Dir G s) (n : ℕ) :
    (m.advance hs)^[n] d ≠ m.reverse d := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rintro e
    cases n with
    | zero =>
      exact m.distinct d.2.2.2 (congrArg (fun z : Dir G s => z.val.1) e)
    | succ n =>
      cases n with
      | zero =>
        exact (m.adv hs d).2 (congrArg (fun z : Dir G s => z.val.2) e)
      | succ n =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply] at e
        exact ih n (by omega) (m.advance hs d) (m.inverse hs _ _ e)

theorem periodic (hs : RingSet G s) :
    ∃ d : Dir G s, ∃ n : ℕ, 0 < n ∧ (m.advance hs)^[n] d = d := by
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hood G x ∩ s).card by rw [hs.2.1 _ hx];decide)
  let d : Dir G s := ⟨(x,y),hx,(mem_inter.mp hy).2,hood_mem.mp (mem_inter.mp hy).1⟩
  let f (n : ℕ) := (m.advance hs)^[n] d
  obtain ⟨i,j,hij,ne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra h
    exact not_injective_infinite_finite f (fun i j e => Classical.byContradiction (fun ne => h ⟨i,j,e,ne⟩))
  have loop {a b : ℕ} (lt : a < b) (e : f b = f a) : (m.advance hs)^[b-a] (f a) = f a := by
    unfold f
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact e
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨_,_,Nat.sub_pos_of_lt h,loop h hij.symm⟩
  · exact ⟨_,_,Nat.sub_pos_of_lt h,loop h hij⟩

end Mesh

open Atlas
variable {G : AdjTable} {s : Finset Vertex} {T : Atlas}

namespace Mesh
variable (m : Mesh G) (hs : RingSet G s)
include m hs

def walk : ℕ → Dir G s → Route
  | 0,_ => []
  | n+1,d => d.val :: walk n (m.advance hs d)

theorem walk_flux (n : ℕ) (d : Dir G s) (i : Vertex) :
    flux (m.walk hs n d) i = Atlas.hit d.val.1 i - Atlas.hit ((m.advance hs)^[n] d).val.1 i := by
  induction n generalizing d with
  | zero => simp [flux,walk]
  | succ n ih =>
    rw [walk,Function.iterate_succ_apply]
    change (Atlas.hit d.val.1 i - Atlas.hit d.val.2 i) + flux (m.walk hs n (m.advance hs d)) i = _
    rw [ih,(m.adv hs d).1];ring

theorem walk_edge (n : ℕ) (d : Dir G s) (e : Vertex × Vertex) (h : e ∈ m.walk hs n d) :
    e.1 ∈ s ∧ e.2 ∈ s ∧ G e.1 e.2 = true := by
  induction n generalizing d with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk,List.mem_cons] at h
    exact h.elim (fun t => t.symm ▸ d.2) (ih _)

theorem walk_zero (n : ℕ) (d : Dir G s) (x y : Vertex) (hx : x ∉ s) :
    wind (m.walk hs n d) x y = 0 := by
  induction n generalizing d with
  | zero => simp [wind,walk]
  | succ n ih =>
    have f : d.val.1 ≠ x := fun e => hx (e ▸ d.2.1)
    have g : d.val.2 ≠ x := fun e => hx (e ▸ d.2.2.1)
    rw [walk]
    change mark d.val.1 d.val.2 x y + wind (m.walk hs n (m.advance hs d)) x y = 0
    rw [ih]; simp [mark,Atlas.hit,f,g]

theorem walk_pos (d : Dir G s) (n : ℕ) (hn : 0 < n) :
    0 < wind (m.walk hs n d) d.val.1 d.val.2 := by
  have ne := m.distinct d.2.2.2
  have nn (k l : ℕ) : 0 ≤ wind (m.walk hs k ((m.advance hs)^[l] d)) d.val.1 d.val.2 := by
    induction k generalizing l with
    | zero => simp [wind,walk]
    | succ k ih =>
      let e := (m.advance hs)^[l] d
      have odd : ¬(e.val.1 = d.val.2 ∧ e.val.2 = d.val.1) :=
        fun h => m.no_reverse hs d l (Subtype.ext (Prod.ext h.1 h.2))
      have hmark : 0 ≤ mark e.val.1 e.val.2 d.val.1 d.val.2 := by
        unfold mark Atlas.hit
        split_ifs <;> norm_num <;> tauto
      rw [walk]
      change 0 ≤ mark e.val.1 e.val.2 d.val.1 d.val.2 +
        wind (m.walk hs k (m.advance hs e)) d.val.1 d.val.2
      exact add_nonneg hmark (by simpa only [Function.iterate_succ_apply'] using ih (l+1))
  cases n with
  | zero => omega
  | succ k =>
    rw [walk]
    change 0 < mark d.val.1 d.val.2 d.val.1 d.val.2 +
      wind (m.walk hs k (m.advance hs d)) d.val.1 d.val.2
    exact add_pos_of_pos_of_nonneg (by simp [mark,Atlas.hit,ne,ne.symm]) (nn k 1)

end Mesh

theorem wind_separates (ht : T.Sphere) (pure : T.Pure)
    (hs : RingSet (relation T) s) : ¬Linked (relation T) (support (relation T) \ s) := by
  let m := relation_mesh ht.toRegular pure
  obtain ⟨d,n,hn,e⟩ := m.periodic hs
  let L := m.walk hs n d
  have fit : T.Fits L := fun t he => relation_edge.mp (m.walk_edge hs n d t he).2.2
  obtain ⟨p,hp⟩ := ht.fill L fit (fun i => by unfold L; rw [m.walk_flux,e,sub_self])
  have turn (i j) (ij : T.edge i j) := (hp i j ij).1
  have zero {x y} (hx : x ∉ s) (xy : T.edge x y) : p x y = p y x :=
    sub_eq_zero.mp ((hp _ _ xy).2.trans (m.walk_zero hs n d _ _ hx))
  have same {x i j} (hx : x ∉ s) (xi : T.edge x i) (xj : T.edge x j) :
      p x i = p x j := by
    simpa using trace_at ht.toRegular p turn x (fun _ => 0)
      (fun _ e => by rw [zero hx (ht.rev e), sub_self, sub_self]) xi xj
  rw [relation_support ht.toRegular]
  intro conn
  have rep (x y) (xy : T.edge x y) :
      ∃ i ∈ (univ \ s : Finset Vertex), ∃ j, T.edge i j ∧ p i j = p x y := by
    obtain ⟨z,q⟩ := pure _ _ xy
    by_cases a : x ∈ s
    · have b : p x y = p y z := (turn x y xy).trans (by rw [q.a.next])
      by_cases c : y ∈ s
      · have hz : z ∉ s := fun f => Bool.false_ne_true
          ((hs.2.2 x a y c z f (relation_edge.mpr xy) (relation_edge.mpr q.b.edge)).symm.trans
            (relation_edge.mpr q.c.edge))
        exact ⟨z,by simp [hz],x,q.c.edge,(b.trans ((turn _ _ q.b.edge).trans (by rw [q.b.next]))).symm⟩
      · exact ⟨y,by simp [c],z,q.b.edge,b.symm⟩
    · exact ⟨x,by simp [a],y,xy,rfl⟩
  let x := d.val.1
  let y := d.val.2
  have xy : T.edge x y := relation_edge.mp d.2.2.2
  obtain ⟨a,ha,b,ab,pab⟩ := rep x y xy
  obtain ⟨c,hc,f,cf,pcf⟩ := rep y x (ht.rev xy)
  let P := fun i => ∀ j, T.edge i j → p i j = p x y
  have step : ClosedOn (relation T) (univ \ s) P := by
    intro i j hi hj he hpi k jk
    have ij := relation_edge.mp he
    exact (same (mem_sdiff.mp hj).2 jk (ht.rev ij)).trans
      ((zero (mem_sdiff.mp hi).2 ij).symm.trans (hpi j ij))
  have pa : P a := fun _ ax => (same (mem_sdiff.mp ha).2 ax ab).trans pab
  have heq : p y x = p x y := pcf.symm.trans (conn P step a ha pa c hc f cf)
  have z : 0 < p x y - p y x := (m.walk_pos hs d n hn).trans_eq (hp x y xy).2.symm
  rw [heq,sub_self] at z
  exact (lt_irrefl _) z

theorem sphere_separation (ht : T.Sphere) (pure : T.Pure) : Separates (relation T) :=
  fun _ hs => wind_separates ht pure hs

theorem atlas_contractions (T : Atlas) (sphere : T.Sphere) (pure : T.Pure)
    (connected : Linked (relation T) (support (relation T)))
    (degrees : (∑ i, (T.nbr i).card) = 114) : Stack 21 (relation T) := by
  apply reduce_mesh 15 _ (relation_mesh sphere.toRegular pure) connected (sphere_separation sphere pure)
  · rw [relation_support sphere.toRegular,card_univ]; decide
  · rw [relation_support sphere.toRegular]
    simp only [relation_hood, degrees,card_univ,Fintype.card_fin] <;> decide

end T21.Hull27
