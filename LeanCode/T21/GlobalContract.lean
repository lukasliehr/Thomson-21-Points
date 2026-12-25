import T21.Lib
noncomputable section
open Finset
open scoped Classical
namespace T21.Hull27
abbrev Vertex := Fin 21
abbrev AdjTable := Vertex → Vertex → Bool
def Same (G H : AdjTable) := ∃ σ : Equiv.Perm Vertex, ∀ i j, G i j = H (σ i) (σ j)
def octahedral (i j : Vertex) : Bool := Nat.blt i.val 6 && Nat.blt j.val 6 && !(Nat.beq (i.val / 2) (j.val / 2))
variable {G H : AdjTable} {u v a b : Vertex}
def support (G : AdjTable) : Finset Vertex := univ.filter fun i => ∃ j, G i j = true

@[simp] theorem mem_support {i} : i ∈ support G ↔ ∃ j, G i j = true := by simp [support]

def merge (H : AdjTable) (u v i j : Vertex) : Bool :=
  if i = v ∨ j = v ∨ i = j then false
  else if i = u then H u j || H v j
  else if j = u then H i u || H i v
  else H i j

structure Contractible (H : AdjTable) (u v a b : Vertex) : Prop where
  sym : ∀ i j, H i j = H j i
  loop : ∀ i, H i i = false
  edge : H u v = true
  ab : a ≠ b
  common : ∀ i, H u i = true ∧ H v i = true ↔ i = a ∨ i = b
  nonedge : H a b = false
  left : ∃ i, i ≠ v ∧ H u i = true ∧ H v i = false
  right : ∃ j, j ≠ u ∧ H u j = false ∧ H v j = true
  square : ∀ i j, i ≠ v → j ≠ u →
    H u i = true → H v i = false → H u j = false → H v j = true → H i j = false

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem distinct : u ≠ v := fun e => by
  have ht := h.edge
  rw [e,h.loop] at ht
  contradiction

theorem merged_sym (i j) : merge H u v i j = merge H u v j i := by
  unfold merge
  by_cases e : i = v ∨ j = v ∨ i = j
  · rw [if_pos e,if_pos (by grind)]
  rw [if_neg e,if_neg (show ¬ (j = v ∨ i = v ∨ j = i) by grind)]
  split_ifs <;> first | rfl | grind [h.sym]

omit h in
theorem merged_deleted : v ∉ support (merge H u v) := by simp [merge]

theorem merged_neighbor {x} : merge H u v u x = true ↔
    x ≠ u ∧ x ≠ v ∧ (H u x = true ∨ H v x = true) := by
  by_cases xu : x = u
  · simp [merge,xu]
  by_cases xv : x = v
  · simp [merge,xv]
  simp [merge,h.distinct,xu,Ne.symm xu,xv]

theorem marker {x} (hx : x = a ∨ x = b) :
    x ≠ u ∧ x ≠ v ∧ H u x = true ∧ H v x = true :=
  have z := (h.common x).mpr hx
  ⟨fun e => by have := z.1; rw [e,h.loop] at this; contradiction,
    fun e => by have := z.2; rw [e,h.loop] at this; contradiction,z⟩

theorem mark_a : merge H u v u a = true :=
  let ⟨ha,hv,e,_⟩ := h.marker (Or.inl rfl : a=a ∨ a=b)
  h.merged_neighbor.mpr ⟨ha,hv,Or.inl e⟩

theorem mark_b : merge H u v u b = true :=
  let ⟨ha,hv,e,_⟩ := h.marker (Or.inr rfl : b=a ∨ b=b)
  h.merged_neighbor.mpr ⟨ha,hv,Or.inl e⟩

theorem marked_nonedge : merge H u v a b = false :=
  let ⟨au,av,_⟩ := h.marker (Or.inl rfl : a=a ∨ a=b)
  let ⟨bu,bv,_⟩ := h.marker (Or.inr rfl : b=a ∨ b=b)
  by simp [merge,au,av,bu,bv,h.ab,h.nonedge]

end Contractible
def hood (G : AdjTable) (i : Vertex) : Finset Vertex := univ.filter fun j => G i j = true
@[simp] theorem hood_mem {G : AdjTable} {i j} : j ∈ hood G i ↔ G i j = true := by simp [hood]

def ClosedOn (G : AdjTable) (s : Finset Vertex) (P : Vertex → Prop) : Prop :=
  ∀ x y, x ∈ s → y ∈ s → G x y = true → P x → P y

def Linked (G : AdjTable) (s : Finset Vertex) : Prop :=
  ∀ P, ClosedOn G s P → ∀ x ∈ s, P x → ∀ y ∈ s, P y

def RingSet (G : AdjTable) (s : Finset Vertex) : Prop :=
  s.Nonempty ∧ (∀ i ∈ s, (hood G i ∩ s).card = 2) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G i j = true → G j k = true → G k i = false

def Separates (G : AdjTable) : Prop :=
  ∀ s, RingSet G s → ¬Linked G (support G \ s)

structure Mesh (G : AdjTable) : Prop where
  sym : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = false
  min : ∀ i ∈ support G, 4 ≤ (hood G i).card
  adj : ∀ i j, G i j = true → (hood G i ∩ hood G j).card = 2
  link : ∀ i, Linked G (hood G i)
theorem Mesh.distinct {G : AdjTable} (m : Mesh G) {x y : Vertex} (xy : G x y = true) : x ≠ y := by
  intro e
  rw [e,m.loop] at xy;contradiction
end T21.Hull27

namespace T21.Hull27
variable {G : AdjTable} {S K : Finset Vertex} {u v : Vertex}

theorem Linked.cross (hc : Linked G S) (sub : K ⊆ S) (h : K.Nonempty)
    (out : (S \ K).Nonempty) : ∃ i ∈ K, ∃ j ∈ S \ K, G i j = true := by
  by_contra hn
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := out
  have t : ClosedOn G S (· ∈ K) := by
    intro i j _ hy hxy hi
    exact Classical.byContradiction fun hj => hn ⟨i,hi,j,mem_sdiff.mpr ⟨hy,hj⟩,hxy⟩
  exact (mem_sdiff.mp hy).2 (hc _ t _ (sub hx) hx _ (mem_sdiff.mp hy).1)

theorem hood_card (G : AdjTable) (x : Vertex) (S : Finset Vertex) :
    (hood G x ∩ S).card = ∑ i ∈ S, (G x i).toNat := by
  have eq (i) : (G x i).toNat = if G x i = true then 1 else 0 := by cases G x i <;> rfl
  simp_rw [eq]
  rw [sum_boole,Nat.cast_id]
  exact congrArg card (by ext j; simp [and_comm])

namespace Mesh
variable (m : Mesh G)
include m

theorem degree_even (S : Finset Vertex) : ∃ k, ∑ i ∈ S, (hood G i ∩ S).card = k + k := by
  let w := fun i j => if i < j then (G i j).toNat else 0
  have e (i j) : (G i j).toNat = w i j + w j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · simp [h,w,m.loop]
    · simp [w,h,not_lt.mpr h.le,m.sym i j]
  refine ⟨∑ i ∈ S,∑ j ∈ S,w i j,?_⟩
  simp_rw [hood_card,e,sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem link_reg {i} (hi : i ∈ hood G u) :
    (hood G i ∩ hood G u).card = 2 :=
  m.adj _ _ ((m.sym _ _).trans (hood_mem.mp hi))

theorem touch (hc : Linked G S) (hv : v ∈ S) (sub : K ⊆ S.erase v)
    (hne : K.Nonempty) (closed : ClosedOn G (S.erase v) (· ∈ K)) :
    ∃ x ∈ K, G v x = true := by
  have ne : v ∉ K := fun z => notMem_erase _ _ (sub z)
  obtain ⟨i,hi,j,hj,e⟩ := hc.cross (sub.trans (erase_subset _ _)) hne
    ⟨v,mem_sdiff.mpr ⟨hv,ne⟩⟩
  have eq : j = v := Classical.byContradiction fun h => (mem_sdiff.mp hj).2
    (closed _ _ (sub hi) (mem_erase.mpr ⟨h,(mem_sdiff.mp hj).1⟩) e hi)
  exact ⟨i,hi,(m.sym v i).trans (eq ▸ e)⟩

theorem erase_linked (hc : Linked G S)
    (hd : ∀ i ∈ S, (hood G i ∩ S).card = 2) (hv : v ∈ S) :
    Linked G (S.erase v) := by
  intro P hp i hi pi j hj
  by_contra pj
  let X := (S.erase v).filter P
  let Y := (S.erase v).filter fun z => ¬P z
  have Xs : X ⊆ S.erase v := filter_subset _ _
  have Ys : Y ⊆ S.erase v := filter_subset _ _
  have cx : ClosedOn G (S.erase v) (· ∈ X) :=
    fun a b ha hb ab hx => mem_filter.mpr ⟨hb,hp _ _ ha hb ab (mem_filter.mp hx).2⟩
  have cy : ClosedOn G (S.erase v) (· ∈ Y) :=
    fun a b ha hb ab hy => mem_filter.mpr ⟨hb,fun h => (mem_filter.mp hy).2
      (hp _ _ hb ha ((m.sym _ _).trans ab) h)⟩
  obtain ⟨x,hx,ex⟩ := m.touch hc hv Xs ⟨i,mem_filter.mpr ⟨hi,pi⟩⟩ cx
  obtain ⟨y,hy,ey⟩ := m.touch hc hv Ys ⟨j,mem_filter.mpr ⟨hj,pj⟩⟩ cy
  have xy : x ≠ y := fun e => (mem_filter.mp hy).2 (e ▸ (mem_filter.mp hx).2)
  have eq : ({x,y} : Finset Vertex) = hood G v ∩ S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp hz with e|e
      · rw [e];exact mem_inter.mpr ⟨hood_mem.mpr ex,(mem_erase.mp (Xs hx)).2⟩
      · rw [mem_singleton.mp e];exact mem_inter.mpr ⟨hood_mem.mpr ey,(mem_erase.mp (Ys hy)).2⟩
    · simp [hd v hv,xy]
  have xv : v ∉ X := fun t => notMem_erase _ _ (Xs t)
  have cnt (z) (hz : z ∈ X) : (hood G z ∩ X).card + (if z = x then 1 else 0) = 2 := by
    have zz := (mem_erase.mp (Xs hz)).2
    have sub : hood G z ∩ X ⊆ hood G z ∩ S :=
      inter_subset_inter (Subset.refl _) (Xs.trans (erase_subset _ _))
    have out {k} (hk : k ∈ hood G z ∩ S) (kn : k ≠ v) : k ∈ hood G z ∩ X :=
      let ⟨kz,ks⟩ := mem_inter.mp hk
      mem_inter.mpr ⟨kz,cx z k (Xs hz) (mem_erase.mpr ⟨kn,ks⟩) (hood_mem.mp kz) hz⟩
    split_ifs with e
    · have vz : v ∈ hood G z := hood_mem.mpr ((m.sym _ _).trans (e.symm ▸ ex))
      have he : insert v (hood G z ∩ X) = hood G z ∩ S := Subset.antisymm
        (insert_subset (mem_inter.mpr ⟨vz,hv⟩) sub)
        (fun k hk => mem_insert.mpr (or_iff_not_imp_left.mpr (out hk)))
      rw [← card_insert_of_notMem (show v ∉ hood G z ∩ X from fun t => xv (mem_inter.mp t).2),
          he,hd _ zz]
    · have vz : v ∉ hood G z := by
        intro vz
        have hz' : z ∈ ({x,y} : Finset Vertex) := eq.symm ▸ mem_inter.mpr
          ⟨hood_mem.mpr ((m.sym _ _).trans (hood_mem.mp vz)),zz⟩
        have zy := mem_singleton.mp ((mem_insert.mp hz').resolve_left e)
        exact (mem_filter.mp hy).2 (zy ▸ (mem_filter.mp hz).2)
      have he : hood G z ∩ X = hood G z ∩ S := Subset.antisymm sub
        (fun k hk => out hk (fun e => vz (e ▸ (mem_inter.mp hk).1)))
      rw [he,hd _ zz,add_zero]
  obtain ⟨k,hk⟩ := m.degree_even X
  have hsum := sum_congr (s₁ := X) rfl cnt
  rw [sum_add_distrib,hk,sum_ite_eq',if_pos hx,sum_const,nsmul_eq_mul] at hsum
  omega

end Mesh
end T21.Hull27


namespace T21.Hull27
variable {G : AdjTable} {i j k u v a b : Vertex}

abbrev TriFree (G : AdjTable) (S : Finset Vertex) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, G i j = true → G j k = true → G k i = false

theorem pair_of_card {s : Finset Vertex} (h : s.card = 2) (ha : a ∈ s) (hb : b ∈ s)
    (ne : a ≠ b) : s = {a,b} :=
  (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [h,ne])).symm

namespace Mesh
variable (m : Mesh G)
include m

theorem rev {i j} (e : G i j = true) : G j i = true := (m.sym _ _).trans e

theorem vertex (e : G i j = true) : i ∈ support G := mem_support.mpr ⟨j,e⟩

theorem extension (ij : G i j = true)
    (ik : G i k = true) (jk : G j k = true) (it : G i u = true)
    (jt : G j u = true) (kt : k ≠ u) :
    hood G i ∩ hood G j = {k,u} :=
  pair_of_card (m.adj i j ij) (mem_inter.mpr ⟨hood_mem.mpr ik,hood_mem.mpr jk⟩)
    (mem_inter.mpr ⟨hood_mem.mpr it,hood_mem.mpr jt⟩) kt

theorem hood_free (x) : TriFree G (hood G x) := by
  intro i xi j xj k xk ij jk
  apply Bool.eq_false_iff.mpr
  intro ki
  have ij' := m.distinct ij
  have jk' := m.distinct jk
  have ki' := m.distinct ki
  have ex := m.extension (hood_mem.mp xi) (hood_mem.mp xj) ij
      (hood_mem.mp xk) (m.rev ki) jk'
  have ey := m.extension (hood_mem.mp xj) (hood_mem.mp xk) jk
      (hood_mem.mp xi) (m.rev ij) ki'
  have ez := m.extension (hood_mem.mp xk) (hood_mem.mp xi) ki
      (hood_mem.mp xj) (m.rev jk) ij'
  have cl : ClosedOn G (hood G x) (· ∈ ({i,j,k} : Finset Vertex)) := by
    intro a b _ xb ab ha
    have h : b ∈ hood G x ∩ hood G a := mem_inter.mpr ⟨xb,hood_mem.mpr ab⟩
    simp only [mem_insert,mem_singleton] at ha ⊢
    rcases ha with rfl|rfl|rfl
    · rw [ex,mem_insert,mem_singleton] at h;exact Or.inr h
    · rw [ey,mem_insert,mem_singleton] at h;exact h.elim (fun e => Or.inr (Or.inr e)) Or.inl
    · rw [ez,mem_insert,mem_singleton] at h;exact h.imp_right Or.inl
  have sub : hood G x ⊆ {i,j,k} := fun b hb => m.link x _ cl i xi (by simp) b hb
  have eq : ({i,j,k} : Finset Vertex).card = 3 := by simp [ij',jk',ki'.symm]
  have := (m.min _ (m.vertex (hood_mem.mp xi))).trans (card_le_card sub)
  omega

theorem exclusive_exists (uv : G u v = true) :
    ∃ i, i ≠ v ∧ G u i = true ∧ G v i = false := by
  by_contra hn
  have sub : hood G u ⊆ insert v (hood G u ∩ hood G v) := by
    intro i hi
    apply mem_insert.mpr
    by_cases h : i = v
    · exact Or.inl h
    exact Or.inr (mem_inter.mpr ⟨hi,hood_mem.mpr (Bool.eq_true_of_not_eq_false
      (fun e => hn ⟨i,h,hood_mem.mp hi,e⟩))⟩)
  have t := (m.min _ (m.vertex uv)).trans ((card_le_card sub).trans (card_insert_le _ _))
  rw [m.adj _ _ uv] at t
  omega

def Good (G : AdjTable) (u v : Vertex) : Prop := G u v = true ∧
  ∀ i j, i ≠ v → j ≠ u →
    G u i = true → G v i = false → G u j = false → G v j = true → G i j = false

theorem contract_of_good (e : Good G u v) : ∃ a b, Contractible G u v a b := by
  obtain ⟨a,b,ne,he⟩ := card_eq_two.mp (m.adj _ _ e.1)
  have eq (i) : G u i = true ∧ G v i = true ↔ i = a ∨ i = b := by
    have ht : i ∈ hood G u ∩ hood G v ↔ i = a ∨ i = b := by rw [he,mem_insert,mem_singleton]
    simpa only [mem_inter,hood_mem] using ht
  obtain ⟨x,xu,vx,ux⟩ := m.exclusive_exists (m.rev e.1)
  have t := (eq b).mpr (Or.inr rfl)
  have k := (eq a).mpr (Or.inl rfl)
  exact ⟨a,b,m.sym,m.loop,e.1,ne,eq,
    m.hood_free u b (hood_mem.mpr t.1) v (hood_mem.mpr e.1)
      a (hood_mem.mpr k.1) (m.rev t.2) k.2,
    m.exclusive_exists e.1,⟨x,xu,ux,vx⟩,e.2⟩

end Mesh
end T21.Hull27


namespace T21.Hull27

variable {G : AdjTable} {S : Finset Vertex}
variable {i j k x y a b : Vertex}

namespace Mesh

def OutsideOn (G : AdjTable) (S : Finset Vertex) (P : Vertex → Prop) (i : Vertex) :=
  ∀ k, G i k = true → k ∉ S → P k

variable (m : Mesh G)
include m

theorem on_cycle (r : RingSet G S) {P : Vertex → Prop}
    (cl : ClosedOn G (support G \ S) P) (hi : i ∈ S) (hj : j ∈ S)
    (ij : G i j = true) (out : OutsideOn G S P i) : OutsideOn G S P j := by
  have t := r.2.1 j hj
  obtain ⟨k,ik,eq⟩ : ∃ k, i ≠ k ∧ hood G j ∩ S = {i,k} := by
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp t
    have h : i ∈ hood G j ∩ S := mem_inter.mpr ⟨hood_mem.mpr (m.rev ij),hi⟩
    rw [eq,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,ab,eq⟩
    · exact ⟨_,ab.symm,eq.trans (pair_comm _ _)⟩
  have jk : k ∈ hood G j := (mem_inter.mp (show k ∈ hood G j ∩ S by simp [eq])).1
  have conn := m.erase_linked (m.link j) (fun _ e => m.link_reg e) jk
  have inv (z) (hz : z ∈ (hood G j).erase k) (ne : z ≠ i) : z ∈ support G \ S :=
    mem_sdiff.mpr ⟨m.vertex (m.rev (hood_mem.mp (mem_erase.mp hz).2)),fun e => by
      have t := mem_inter.mpr ⟨(mem_erase.mp hz).2,e⟩
      rw [eq,mem_insert,mem_singleton] at t
      exact (mem_erase.mp hz).1 (t.resolve_left ne)⟩
  let Q (z : Vertex) := z = i ∨ P z
  have stable : ClosedOn G ((hood G j).erase k) Q := by
    intro z w hz hw zw q
    by_cases wi : w = i
    · exact Or.inl wi
    have a := inv _ hw wi
    refine Or.inr ?_
    by_cases zi : z = i
    · exact out w (zi ▸ zw) (mem_sdiff.mp a).2
    exact cl z w (inv _ hz zi) a zw (q.resolve_left zi)
  intro z jz hz
  have ki : k ∈ S := (mem_inter.mp (show k ∈ hood G j ∩ S by simp [eq])).2
  have zk : z ≠ k := fun z' => hz (z'.symm ▸ ki)
  exact (conn Q stable i (mem_erase.mpr ⟨ik,hood_mem.mpr (m.rev ij)⟩) (Or.inl rfl)
    z (mem_erase.mpr ⟨zk,hood_mem.mpr jz⟩)).resolve_left (fun e => hz (e.symm ▸ hi))

theorem reach_out (reg : RingSet G S) (ring : Linked G S) (conn : Linked G (support G))
    (hi : i ∈ S) {P : Vertex → Prop} (cl : ClosedOn G (support G \ S) P)
    (out : OutsideOn G S P i) : ∀ y ∈ support G \ S, P y := by
  have all (j) (hj : j ∈ S) : OutsideOn G S P j :=
    ring _ (fun _ _ a b e t => m.on_cycle reg cl a b e t) i hi out j hj
  have valid (z) (hz : z ∈ S) : z ∈ support G := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (hood G z ∩ S).card by rw [reg.2.1 z hz]; decide)
    exact m.vertex (hood_mem.mp (mem_inter.mp hw).1)
  let Q := fun i => i ∈ S ∨ P i
  have stable : ClosedOn G (support G) Q := by
    intro z w hz hw zw h
    by_cases ws : w ∈ S
    · exact Or.inl ws
    refine Or.inr ?_
    by_cases zs : z ∈ S
    · exact all z zs w zw ws
    exact cl _ _ (mem_sdiff.mpr ⟨hz,zs⟩) (mem_sdiff.mpr ⟨hw,ws⟩) zw (h.resolve_left zs)
  intro y hy
  exact (conn _ stable _ (valid _ hi) (Or.inl hi) y (mem_sdiff.mp hy).1).resolve_left
    (mem_sdiff.mp hy).2

end Mesh
end T21.Hull27


namespace T21.Hull27

variable {G : AdjTable} {x y z w : Vertex}

structure Square (G : AdjTable) (x y z w : Vertex) : Prop where
  a : G x y = true
  b : G y z = true
  c : G z w = true
  d : G w x = true
  ac : G x z = false
  bd : G y w = false
  xz : x ≠ z
  yw : y ≠ w

def four (x y z w : Vertex) : Finset Vertex := {x,y,z,w}

namespace Square
variable (q : Square G x y z w)
include q

theorem rot (m : Mesh G) : Square G y z w x :=
  ⟨q.b,q.c,q.d,q.a,q.bd,(m.sym _ _).trans q.ac,q.yw,q.xz.symm⟩

theorem rotate_set : four x y z w = four y z w x := by
  ext i; simp [four,or_assoc,or_comm,or_left_comm]

theorem size (m : Mesh G) : (four x y z w).card = 4 := by
  simp [four,m.distinct q.a,m.distinct q.b,m.distinct q.c,(m.distinct q.d).symm,q.xz,q.yw]

theorem inside (m : Mesh G) : hood G x ∩ four x y z w = {y,w} := by
  ext i
  simp only [mem_inter,hood_mem,four,mem_insert,mem_singleton]
  exact ⟨fun ⟨e,t⟩ => by
    rcases t with f|f|f|f
    · exact False.elim (m.distinct e f.symm)
    · exact Or.inl f
    · rw [f,q.ac] at e; contradiction
    · exact Or.inr f,
    fun e => by rcases e with rfl|rfl <;> simp [q.a,m.rev q.d]⟩

theorem neighbors (m : Mesh G) : (hood G x ∩ four x y z w).card = 2 := by
  rw [q.inside m];simp [q.yw]

theorem none (m : Mesh G) {i j : Vertex} (hi : i ∈ four x y z w) (hj : j ∈ four x y z w)
    (ix : G i x = true) (xj : G x j = true) : G j i = false := by
  have a := mem_inter.mpr ⟨hood_mem.mpr (m.rev ix),hi⟩
  have b := mem_inter.mpr ⟨hood_mem.mpr xj,hj⟩
  rw [q.inside m,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first
    | exact m.loop _
    | exact q.bd
    | exact (m.sym _ _).trans q.bd

theorem ring (m : Mesh G) : RingSet G (four x y z w) := by
  have h (a b c d : Vertex) (t : Square G a b c d) (i : Vertex) (hi : i ∈ four a b c d) :
      (hood G i ∩ four a b c d).card = 2 ∧
        ∀ j ∈ four a b c d, ∀ k ∈ four a b c d, G j i = true → G i k = true → G k j = false := by
    simp only [four,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨t.neighbors m,fun _ h₁ _ h₂ => t.none m h₁ h₂⟩
    · rw [t.rotate_set]
      exact ⟨(t.rot m).neighbors m,fun _ h₁ _ h₂ => (t.rot m).none m h₁ h₂⟩
    · rw [t.rotate_set,(t.rot m).rotate_set]
      exact ⟨((t.rot m).rot m).neighbors m,fun _ h₁ _ h₂ => ((t.rot m).rot m).none m h₁ h₂⟩
    · rw [t.rotate_set,(t.rot m).rotate_set,((t.rot m).rot m).rotate_set]
      have r := ((t.rot m).rot m).rot m
      exact ⟨r.neighbors m,fun _ h₁ _ h₂ => r.none m h₁ h₂⟩
  exact ⟨⟨x, by simp [four]⟩, fun i hi => (h _ _ _ _ q i hi).1,
    fun j hj i hi k hk => (h _ _ _ _ q i hi).2 _ hj _ hk⟩

theorem conn (_m : Mesh G) : Linked G (four x y z w) := by
  intro P cl i hi pi j hj
  have a := cl x y (by simp [four]) (by simp [four]) q.a
  have b := cl y z (by simp [four]) (by simp [four]) q.b
  have c := cl z w (by simp [four]) (by simp [four]) q.c
  have d := cl w x (by simp [four]) (by simp [four]) q.d
  simp only [four,mem_insert,mem_singleton] at hi hj
  have px : P x := by
    rcases hi with rfl|rfl|rfl|rfl
    · exact pi
    · exact d (c (b pi))
    · exact d (c pi)
    · exact d pi
  rcases hj with rfl|rfl|rfl|rfl
  · exact px
  · exact a px
  · exact b (a px)
  · exact c (b (a px))

theorem split_at (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G) :
    ∃ P, ClosedOn G (support G \ four x y z w) P ∧
      ∃ i ∈ hood G x \ four x y z w, ∃ j ∈ hood G x \ four x y z w, P i ∧ ¬P j := by
  have hn := sep _ (q.ring m)
  unfold Linked at hn
  push Not at hn
  obtain ⟨P,cl,i,hi,pi,j,hj,pj⟩ := hn
  have cl' : ClosedOn G (support G \ four x y z w) (fun k => ¬P k) :=
    fun a b ha hb e np bp => np (cl _ _ hb ha (m.rev e) bp)
  have t (Q : Vertex → Prop) (h : ClosedOn G (support G \ four x y z w) Q)
      (k) (hk : k ∈ support G \ four x y z w) (n : ¬Q k) :
      ∃ i ∈ hood G x \ four x y z w, ¬ Q i := by
    by_contra he
    have e : Mesh.OutsideOn G (four x y z w) Q x :=
      fun y xy hy => Classical.byContradiction fun ny =>
        he ⟨y,mem_sdiff.mpr ⟨hood_mem.mpr xy,hy⟩,ny⟩
    exact n (m.reach_out (q.ring m) (q.conn m) sup (by simp [four]) h e k hk)
  obtain ⟨a,ha,pa⟩ := t _ cl' i hi (not_not.mpr pi)
  obtain ⟨b,hb,pb⟩ := t _ cl j hj pj
  exact ⟨P,cl,a,ha,b,hb,not_not.mp pa,pb⟩

end Square
end T21.Hull27


namespace T21.Hull27
variable {G : AdjTable} {x y z w a b c : Vertex}

theorem square_exhausts {i} (m : Mesh G) (q : Square G x y z w)
    (sub : four x y z w ⊆ hood G i) : hood G i = four x y z w := by
  have cl : ClosedOn G (hood G i) (· ∈ four x y z w) := by
    intro j k hj hk jk js
    have eq : hood G j ∩ four x y z w = hood G j ∩ hood G i :=
      eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) sub)
        (by rw [m.link_reg hj,(q.ring m).2.1 _ js])
    exact (mem_inter.mp (eq.symm ▸ (show k ∈ hood G j ∩ hood G i from
      mem_inter.mpr ⟨hood_mem.mpr jk,hk⟩))).2
  have xs : x ∈ four x y z w := by simp [four]
  exact Subset.antisymm (fun k hk => m.link i _ cl _ (sub xs) xs _ hk) sub

theorem center_four (m : Mesh G) (q : Square G x y z w)
    (xa : G x a = true) (ya : G y a = true) (za : G z a = true) (wa : G w a = true) :
    hood G a = four x y z w := by
  apply square_exhausts m q
  intro i hi
  rw [hood_mem]
  simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> exact m.rev (by assumption)

theorem singleton_cut {S : Finset Vertex} (size : S.card ≤ 3) (P : Vertex → Prop)
    (i) (hi : i ∈ S) (j) (hj : j ∈ S) (pi : P i) (pj : ¬P j) :
    ∃ a ∈ S, ∀ k ∈ S, (P k ↔ P a) → k = a := by
  by_cases a : ∀ k ∈ S, (P k ↔ P i) → k = i
  · exact ⟨i,hi,a⟩
  push Not at a
  obtain ⟨k,hk,t,ki⟩ := a
  have pk := t.mpr pi
  refine ⟨j,hj,fun l hl e => ?_⟩
  by_contra ne
  have pl : ¬P l := mt e.mp pj
  have ij : i ≠ j := fun r => pj (r ▸ pi)
  have il : i ≠ l := fun r => pl (r ▸ pi)
  have kj : k ≠ j := fun r => pj (r ▸ pk)
  have kl : k ≠ l := fun r => pl (r ▸ pk)
  have sub : ({i,k,j,l} : Finset Vertex) ⊆ S :=
    insert_subset hi (insert_subset hk (insert_subset hj (singleton_subset_iff.mpr hl)))
  have card : ({i,k,j,l} : Finset Vertex).card = 4 := by
    simp [ki.symm,ij,il,kj,kl,Ne.symm ne]
  have := card_le_card sub
  omega

namespace Square
variable (q : Square G x y z w)
include q

theorem spoke (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (deg : (hood G x).card ≤ 5) (bad : ∀ i, G x i = true → ¬Mesh.Good G x i) :
    ∃ a b, Square G x a z b ∧ G y a = true ∧ G w a = true ∧ b ≠ y ∧ b ≠ w := by
  obtain ⟨P,cl,i,hi,j,hj,pi,pj⟩ := q.split_at m sup sep
  let S := hood G x \ four x y z w
  have size : S.card ≤ 3 := by
    have ht := card_sdiff_add_card_inter (hood G x) (four x y z w)
    rw [q.neighbors m] at ht
    unfold S;omega
  obtain ⟨a,ha,uniq⟩ := singleton_cut size P _ hi _ hj pi pj
  have xa := hood_mem.mp (mem_sdiff.mp ha).1
  have as' := (mem_sdiff.mp ha).2
  have am : a ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev xa),as'⟩
  have sub : hood G a ∩ hood G x ⊆ hood G x ∩ four x y z w := by
    intro k hk
    have ak := hood_mem.mp (mem_inter.mp hk).1
    refine mem_inter.mpr ⟨(mem_inter.mp hk).2,?_⟩
    by_contra kn
    have hm : k ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev ak),kn⟩
    have eq : P k ↔ P a := ⟨cl k a hm am (m.rev ak),cl a k am hm ak⟩
    exact m.distinct ak (uniq k (mem_sdiff.mpr ⟨(mem_inter.mp hk).2,kn⟩) eq).symm
  have hx : hood G a ∩ hood G x = {y,w} := by
    exact (eq_of_subset_of_card_le sub (by rw [q.neighbors m,m.adj _ _ (m.rev xa)])).trans (q.inside m)
  have ya := m.rev (hood_mem.mp (mem_inter.mp (show y ∈ hood G a ∩ hood G x by simp [hx])).1)
  have wa := m.rev (hood_mem.mp (mem_inter.mp (show w ∈ hood G a ∩ hood G x by simp [hx])).1)
  have sq : ∃ u v, Square G x a u v := by
    have t := mt (fun p => (show Mesh.Good G x a from ⟨xa,p⟩)) (bad a xa)
    push Not at t
    obtain ⟨v,u,va,ux,xv,av,xu,au,vu⟩ := t
    exact ⟨u,v,xa,au,m.rev (Bool.eq_true_of_not_eq_false vu),m.rev xv,xu,av,ux.symm,va.symm⟩
  obtain ⟨c,b,r⟩ := sq
  have by' : b ≠ y := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ ya)))
  have bw : b ≠ w := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ wa)))
  have bs : b ∈ S := by
    refine mem_sdiff.mpr ⟨hood_mem.mpr (m.rev r.d),?_⟩
    have bz : b ≠ z := fun e => Bool.false_ne_true (q.ac.symm.trans (e ▸ m.rev r.d))
    simp [four,by',bw,bz,m.distinct r.d]
  have cz : c = z := by
    by_contra cn
    have cy : c ≠ y := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ q.a))
    have cw : c ≠ w := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ m.rev q.d))
    have cm : c ∈ support G \ four x y z w :=
      mem_sdiff.mpr ⟨m.vertex r.c,by simp [four,r.xz.symm,cy,cw,cn]⟩
    have bm := mem_sdiff.mpr ⟨m.vertex r.d,(mem_sdiff.mp bs).2⟩
    have eq : P b ↔ P a :=
      ⟨fun h => cl _ _ cm am (m.rev r.b) (cl _ _ bm cm (m.rev r.c) h),
       fun h => cl _ _ cm bm r.c (cl _ _ am cm r.b h)⟩
    exact r.yw (uniq _ bs eq).symm
  subst c
  exact ⟨a,b,r,ya,wa,by',bw⟩

end Square
end T21.Hull27


namespace T21.Hull27
variable {G : AdjTable} {x y z w a b : Vertex}

theorem orbit_six (m : Mesh G) (sup : Linked G (support G))
    (q : Square G x y z w) (r : Square G x a z b)
    (ya : G y a = true) (wa : G w a = true) (by' : b ≠ y) (bw : b ≠ w)
    (deg : (hood G x).card ≤ 4) : (support G).card ≤ 6 := by
  have ay := (m.distinct ya).symm
  have aw := (m.distinct wa).symm
  have eq : hood G x = four y a w b := by
    have sz : (four y a w b).card = 4 := by
      simp [four,ay.symm,q.yw,by'.symm,aw,r.yw,bw.symm]
    have sub : four y a w b ⊆ hood G x := by
      intro i hi
      rw [hood_mem];simp only [four,mem_insert,mem_singleton] at hi
      rcases hi with k|k|k|k
      · rw [k];exact q.a
      · rw [k];exact r.a
      · rw [k];exact m.rev q.d
      · rw [k];exact m.rev r.d
    exact (eq_of_subset_of_card_le sub (deg.trans sz.ge)).symm
  have hb : hood G b ∩ hood G x = {y,w} := by
    have sub : hood G b ∩ hood G x ⊆ {y,w} := by
      intro i hi
      obtain ⟨bi,xi⟩ := mem_inter.mp hi
      have ne := m.distinct (hood_mem.mp bi)
      have no : a ≠ i := fun e => Bool.false_ne_true (r.bd.symm.trans (e.symm ▸ m.rev (hood_mem.mp bi)))
      rw [eq] at xi
      simpa [four,Ne.symm ne,Ne.symm no] using xi
    exact eq_of_subset_of_card_le sub (by simp [m.adj _ _ r.d,q.yw])
  have by1 := hood_mem.mp (mem_inter.mp (show y ∈ hood G b ∩ hood G x by simp [hb])).1
  have bw1 := hood_mem.mp (mem_inter.mp (show w ∈ hood G b ∩ hood G x by simp [hb])).1
  have ring : Square G y a w b := ⟨ya,m.rev wa,m.rev bw1,by1,q.bd,r.bd,q.yw,r.yw⟩
  have ez := center_four m ring q.b r.b (m.rev q.c) (m.rev r.c)
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have eb := center_four m q (m.rev r.d) (m.rev by1) r.c (m.rev bw1)
  have ey := center_four m r q.a (m.rev ya) (m.rev q.b) by1
  have ew := center_four m r (m.rev q.d) (m.rev wa) q.c bw1
  let S := insert x (insert z (four y a w b))
  have cl : ClosedOn G (support G) (· ∈ S) := by
    intro i j _ _ ij hi
    have ji := hood_mem.mpr ij
    simp only [S,four,mem_insert,mem_singleton] at hi ⊢
    rcases hi with f|f|f|f|f|f <;> rw [f] at ji <;>
      simp only [eq,ez,ea,eb,ey,ew,four,mem_insert,mem_singleton] at ji <;> tauto
  have sub : support G ⊆ S := fun j hj => sup _ cl x (m.vertex q.a) (by simp [S]) _ hj
  have ht := (card_le_card sub).trans (card_insert_le _ _)
  have he := card_insert_le z (four y a w b)
  rw [ring.size m] at he
  omega

theorem Mesh.contract (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ u v a b, Contractible G u v a b := by
  obtain ⟨x,hx,lo⟩ := exists_min_image (support G) (fun i => (hood G i).card)
    (card_pos.mp (by omega))
  have deg : (hood G x).card ≤ 5 := by
    by_contra h
    have le := sum_le_sum (s := support G)
      (fun i hi => show 6 ≤ (hood G i).card from le_trans (by omega) (lo i hi))
    rw [sum_const,smul_eq_mul] at le
    omega
  obtain ⟨y,xy⟩ := mem_support.mp hx
  by_contra hbad
  have bad (i) (e : G x i = true) : ¬ Mesh.Good G x i :=
    fun h => hbad ⟨_,_,m.contract_of_good h⟩
  have non : ¬(∀ i j, i ≠ y → j ≠ x → G x i = true → G y i = false →
      G x j = false → G y j = true → G i j = false) := fun k => bad y xy ⟨xy,k⟩
  push Not at non
  obtain ⟨w,z,wy,zx,xw,yw,xz,yz,nw⟩ := non
  have q : Square G x y z w :=
    ⟨xy,yz,m.rev (Bool.eq_true_of_not_eq_false nw),m.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨a,b,r,ya,wa,by',bw⟩ := q.spoke m sup sep deg bad
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have dl := lo a (m.vertex r.b)
  rw [ea,q.size m] at dl
  exact (not_le.mpr hn) (orbit_six m sup q r ya wa by' bw dl)

end T21.Hull27



namespace T21.Hull27

variable {G H : AdjTable} {S K : Finset Vertex} {f : Vertex → Vertex}

theorem Linked.map (hc : Linked G S)
    (edges : ∀ i j, i ∈ S → j ∈ S → G i j = true → f i = f j ∨ H (f i) (f j) = true) :
    Linked H (S.image f) := by
  intro P cl x hx px y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have h : ClosedOn G S (fun k => P (f k)) := by
    intro a b ha hb e t
    exact (edges _ _ ha hb e).elim (fun eq => by rw [← eq]; exact t)
      (fun h => cl _ _ (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h t)
  exact hc _ h i hi px j hj

theorem Linked.union (hs : Linked G S) (hk : Linked G K) (h : (S ∩ K).Nonempty) :
    Linked G (S ∪ K) := by
  intro P cl x hx px y hy
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have c : ClosedOn G S P := fun _ _ ha hb =>
    cl _ _ (mem_union_left _ ha) (mem_union_left _ hb)
  have d : ClosedOn G K P := fun _ _ ha hb =>
    cl _ _ (mem_union_right _ ha) (mem_union_right _ hb)
  have pz : P z := (mem_union.mp hx).elim (fun h => hs _ c x h px _ a)
    (fun h => hk _ d x h px _ b)
  exact (mem_union.mp hy).elim (hs _ c z a pz y) (hk _ d z b pz y)

def fold (u v x : Vertex) := if x = v then u else x

namespace Contractible
variable {u v a b i j : Vertex} (h : Contractible G u v a b)
include h

theorem lift_edge (ij : G i j = true) :
    fold u v i = fold u v j ∨ merge G u v (fold u v i) (fold u v j) = true := by
  by_cases iv : i = v
  · subst i
    by_cases jv : j = v
    · simp [jv]
    by_cases ju : j = u
    · simp [fold,ju,h.distinct]
    exact Or.inr (by simp [fold,jv,h.merged_neighbor,ju,ij])
  by_cases jv : j = v
  · subst j
    by_cases iu : i = u
    · simp [fold,iu,h.distinct]
    rw [h.merged_sym]
    exact Or.inr (by simp [fold,iv,h.merged_neighbor,iu,(h.sym _ _).trans ij])
  by_cases e : i = j
  · exact Or.inl (by rw [e])
  right
  simp only [fold,if_neg iv,if_neg jv]
  unfold merge
  split_ifs <;> grind

theorem pull_edge (e : merge G u v i j = true) :
    ∃ x y, G x y = true ∧ fold u v x = i ∧ fold u v y = j := by
  unfold merge at e
  split at e
  · contradiction
  · rename_i hn
    obtain ⟨iv,jv,ij⟩ := (show i ≠ v ∧ j ≠ v ∧ i ≠ j by simpa only [not_or] using hn)
    split at e
    · rename_i eq; subst i
      rcases Bool.or_eq_true_iff.mp e with he|he
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold,jv]⟩
      · exact ⟨_,_,he,by simp [fold],by simp [fold,jv]⟩
    split at e
    · rename_i eq; subst j
      rcases Bool.or_eq_true_iff.mp e with he|he
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold,jv]⟩
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold]⟩
    · exact ⟨_,_,e,by simp [fold,iv],by simp [fold,jv]⟩

theorem subset_fold {x} (hx : x ∈ support G) : fold u v x ∈ support (merge G u v) := by
  by_cases xv : x = v
  · subst x;exact mem_support.mpr ⟨a,by rw [fold,if_pos rfl];exact h.mark_a⟩
  by_cases xu : x = u
  · subst x;exact mem_support.mpr ⟨a,by simp [fold,xv,h.mark_a]⟩
  obtain ⟨y,xy⟩ := mem_support.mp hx
  have ne : fold u v x ≠ fold u v y := by
    by_cases e : y = v
    · simp [fold,xv,e,xu]
    have neq : x ≠ y := fun t => by rw [t,h.loop] at xy; contradiction
    simp [fold,xv,e,neq]
  exact mem_support.mpr ⟨_,(h.lift_edge xy).resolve_left ne⟩

theorem image_support : support (merge G u v) = (support G).image (fold u v) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,xy⟩ := mem_support.mp hx
    obtain ⟨i,j,e,p,_⟩ := h.pull_edge xy
    exact mem_image.mpr ⟨i,mem_support.mpr ⟨j,e⟩,p⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h.subset_fold hi

theorem merge_support : support (merge G u v) = (support G).erase v := by
  rw [h.image_support]
  ext x;rw [mem_image,mem_erase]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases iv : i = v
    · rw [fold,if_pos iv];exact ⟨h.distinct,mem_support.mpr ⟨_,h.edge⟩⟩
    · rw [fold,if_neg iv];exact ⟨iv,hi⟩
  · rintro ⟨xv,hx⟩
    exact ⟨x,hx,if_neg xv⟩

theorem merge_conn (hc : Linked G (support G)) :
    Linked (merge G u v) (support (merge G u v)) := by
  rw [h.image_support]
  exact hc.map (fun i j _ _ e => h.lift_edge e)

theorem merge_off {x y} (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    merge G u v x y = G x y := by
  by_cases e : x = y
  · simp [merge,e,h.loop]
  simp [merge,xv,yv,e,xu,yu]

end Contractible
end T21.Hull27


namespace T21.Hull27.Contractible
variable {G : AdjTable} {u v a b i j : Vertex}
variable (h : Contractible G u v a b)
include h

theorem merged_row (iu : i ≠ u) (iv : i ≠ v) :
    hood (merge G u v) i = (hood G i).image (fold u v) := by
  ext j
  rw [hood_mem,mem_image]
  constructor
  · intro ij
    obtain ⟨x,y,e,hx,hy⟩ := h.pull_edge ij
    have eq : x = i := by
      by_cases t : x = v
      · rw [fold,if_pos t] at hx;exact False.elim (iu hx.symm)
      · rwa [fold,if_neg t] at hx
    exact ⟨y,hood_mem.mpr (eq ▸ e),hy⟩
  · rintro ⟨y,hy,rfl⟩
    have l := h.lift_edge (hood_mem.mp hy)
    rw [show fold u v i = i from if_neg iv] at l
    have ne : i ≠ fold u v y := by
      by_cases yv : y = v
      · rw [fold,if_pos yv];exact iu
      · rw [fold,if_neg yv]
        exact fun e => by
          have t := hood_mem.mp hy;rw [e,h.loop] at t; contradiction
    exact l.resolve_left ne

theorem merged_head :
    hood (merge G u v) u = (hood G u).erase v ∪ (hood G v).erase u := by
  ext i
  rw [hood_mem,h.merged_neighbor,mem_union,mem_erase,mem_erase,hood_mem,hood_mem]
  by_cases e : i = u
  · simp [e,h.loop]
  by_cases t : i = v
  · simp [t,h.loop]
  simp [e,t]

theorem intersection : (hood G u).erase v ∩ (hood G v).erase u = {a,b} := by
  ext i
  simp only [mem_inter,mem_erase,hood_mem,mem_insert,mem_singleton]
  exact ⟨fun e => (h.common i).mp ⟨e.1.2,e.2.2⟩,
    fun e => let ⟨iu,iv,ui,vi⟩ := h.marker e; ⟨⟨iv,ui⟩,⟨iu,vi⟩⟩⟩

theorem merge_link (m : Mesh G) (i : Vertex) :
    Linked (merge G u v) (hood (merge G u v) i) := by
  by_cases iv : i = v
  · subst i
    intro _ _ x hx
    have t := hood_mem.mp hx
    simp [merge] at t
  by_cases iu : i = u
  · subst i
    have hv := m.erase_linked (m.link u) (fun _ e => m.link_reg e) (hood_mem.mpr h.edge)
    have hu := m.erase_linked (m.link v) (fun _ e => m.link_reg e) (hood_mem.mpr (m.rev h.edge))
    rw [h.merged_head]
    have lift {S : Finset Vertex} (hs : Linked G S) (su : u ∉ S) (sv : v ∉ S) :
        Linked (merge G u v) S :=
      fun P c => hs P (fun x y hx hy e => c x y hx hy
        ((h.merge_off (fun eq => su (eq ▸ hx)) (fun eq => sv (eq ▸ hx))
          (fun eq => su (eq ▸ hy)) (fun eq => sv (eq ▸ hy))).trans e))
    exact Linked.union (lift hv (by simp [m.loop]) (notMem_erase _ _))
      (lift hu (notMem_erase _ _) (by simp [m.loop])) (by rw [h.intersection];simp)
  rw [h.merged_row iu iv]
  exact (m.link i).map (fun _ _ _ _ e => h.lift_edge e)

theorem head_size : (hood (merge G u v) u).card + 4 =
    (hood G u).card + (hood G v).card := by
  rw [h.merged_head]
  have eq := card_union_add_card_inter ((hood G u).erase v) ((hood G v).erase u)
  rw [h.intersection,card_pair h.ab] at eq
  have hu := card_erase_add_one (hood_mem.mpr h.edge)
  have hv := card_erase_add_one (hood_mem.mpr ((h.sym _ _).trans h.edge))
  omega

omit h in
theorem card_fold (S : Finset Vertex) (u v : Vertex) (ne : u ≠ v) :
    (S.image (fold u v)).card + (if u ∈ S ∧ v ∈ S then 1 else 0) = S.card := by
  by_cases hv : v ∈ S
  · have e : S.image (fold u v) = insert u (S.erase v) := by
      ext i; rw [mem_image,mem_insert,mem_erase]
      constructor
      · rintro ⟨j,hj,rfl⟩
        by_cases jv : j = v
        · exact Or.inl (if_pos jv)
        exact Or.inr (by rw [fold,if_neg jv];exact ⟨jv,hj⟩)
      · rintro (rfl|⟨iv,hi⟩)
        · exact ⟨v,hv,if_pos rfl⟩
        · exact ⟨i,hi,if_neg iv⟩
    rw [e]
    by_cases hu : u ∈ S
    · rw [insert_eq_of_mem (mem_erase.mpr ⟨ne,hu⟩),if_pos ⟨hu,hv⟩]
      exact card_erase_add_one hv
    rw [card_insert_of_notMem (by simp [hu]),if_neg (fun e => hu e.1),add_zero]
    exact card_erase_add_one hv
  · have e : S.image (fold u v) = S := by
      ext i
      simp only [mem_image]
      exact ⟨fun ⟨x,hx,eq⟩ => by
        have xv : x ≠ v := fun e => hv (e ▸ hx)
        rw [fold,if_neg xv] at eq;exact eq ▸ hx,
        fun hi => ⟨i,hi,if_neg (fun (e : i = v) => hv (e ▸ hi))⟩⟩
    simp [e,hv]

theorem row_size (iu : i ≠ u) (iv : i ≠ v) :
    (hood (merge G u v) i).card + (if i = a ∨ i = b then 1 else 0) = (hood G i).card := by
  rw [h.merged_row iu iv]
  simpa only [hood_mem,h.sym i u,h.sym i v,h.common] using card_fold (hood G i) u v h.distinct

end T21.Hull27.Contractible


namespace T21.Hull27.Contractible
variable {G : AdjTable} {u v a b i j : Vertex}
variable (h : Contractible G u v a b)
include h

theorem no_conflict (ij : G i j = true) (iv : i ≠ v) (ju : j ≠ u)
    (ui : G u i = true) (vj : G v j = true) :
    G v i = true ∨ G u j = true := by
  by_cases vi : G v i = true
  · exact Or.inl vi
  exact Or.inr (Bool.eq_true_of_not_eq_false
    (fun e => Bool.false_ne_true ((h.square i j iv ju ui (Bool.eq_false_iff.mpr vi) e vj).symm.trans ij)))

theorem both_forbidden (ij : G i j = true)
    (ui : G u i = true) (vi : G v i = true)
    (uj : G u j = true) (vj : G v j = true) : False := by
  have ji := (h.sym _ _).trans ij
  rcases (h.common _).mp ⟨ui,vi⟩ with rfl|rfl <;>
    rcases (h.common _).mp ⟨uj,vj⟩ with rfl|rfl <;>
    first | exact Bool.false_ne_true (h.nonedge.symm.trans ij)
          | exact Bool.false_ne_true (h.nonedge.symm.trans ji)
          | exact Bool.false_ne_true ((h.loop _).symm.trans ij)

theorem old_both (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
    (ij : G i j = true) :
    hood (merge G u v) i ∩ hood (merge G u v) j =
      (hood G i ∩ hood G j).image (fold u v) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ix,jx⟩ := mem_inter.mp hx
    rw [hood_mem,h.merged_sym] at ix jx
    by_cases xu : x = u
    · subst x
      obtain ⟨_,_,ei⟩ := h.merged_neighbor.mp ix
      obtain ⟨_,_,ej⟩ := h.merged_neighbor.mp jx
      have both : G u i = true ∧ G u j = true ∨ G v i = true ∧ G v j = true := by
        rcases ei with ui|vi <;> rcases ej with uj|vj
        · exact Or.inl ⟨ui,uj⟩
        · exact (h.no_conflict ij iv ju ui vj).elim
            (fun vi => Or.inr ⟨vi,vj⟩) (fun uj => Or.inl ⟨ui,uj⟩)
        · exact (h.no_conflict ((h.sym _ _).trans ij) jv iu uj vi).elim
            (fun vj => Or.inr ⟨vi,vj⟩) (fun ui => Or.inl ⟨ui,uj⟩)
        · exact Or.inr ⟨vi,vj⟩
      rcases both with ⟨ui,uj⟩|⟨vi,vj⟩
      · exact mem_image.mpr ⟨u,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans ui),
          hood_mem.mpr ((h.sym _ _).trans uj)⟩,if_neg h.distinct⟩
      · exact mem_image.mpr ⟨v,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans vi),
          hood_mem.mpr ((h.sym _ _).trans vj)⟩,if_pos rfl⟩
    have xv : x ≠ v := fun e => merged_deleted (mem_support.mpr ⟨i,e ▸ ix⟩)
    rw [h.merge_off xu xv iu iv] at ix
    rw [h.merge_off xu xv ju jv] at jx
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans ix),
      hood_mem.mpr ((h.sym _ _).trans jx)⟩,if_neg xv⟩
  · rw [h.merged_row iu iv,h.merged_row ju jv]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
      mem_image_of_mem _ (mem_inter.mp hx).2⟩

theorem old_count (m : Mesh G) (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
    (ij : G i j = true) :
    (hood (merge G u v) i ∩ hood (merge G u v) j).card = 2 := by
  have ne : ¬(u ∈ hood G i ∩ hood G j ∧ v ∈ hood G i ∩ hood G j) := by
    simp only [mem_inter,hood_mem]
    exact fun e => h.both_forbidden ij (m.rev e.1.1) (m.rev e.2.1) (m.rev e.1.2) (m.rev e.2.2)
  have ht := card_fold (hood G i ∩ hood G j) u v h.distinct
  rw [if_neg ne,add_zero,m.adj _ _ ij] at ht
  rw [h.old_both iu iv ju jv ij,ht]
end T21.Hull27.Contractible


namespace T21.Hull27.Contractible
variable {G : AdjTable} {u v a b i : Vertex}
variable (h : Contractible G u v a b)
include h

theorem neighbor_split (iu : i ≠ u) (iv : i ≠ v) :
    hood (merge G u v) u ∩ hood (merge G u v) i =
      ((hood G u ∩ hood G i).erase v) ∪ ((hood G v ∩ hood G i).erase u) := by
  ext j
  by_cases ju : j = u
  · simp [ju,h.loop,merge]
  by_cases jv : j = v
  · simp [jv,h.loop,merge]
  rw [mem_inter,hood_mem,hood_mem,h.merge_off iu iv ju jv,h.merged_neighbor]
  simp [ju,jv,or_and_right]

theorem adjacent_count (m : Mesh G) (e : merge G u v u i = true) :
    (hood (merge G u v) u ∩ hood (merge G u v) i).card = 2 := by
  obtain ⟨iu,iv,or⟩ := h.merged_neighbor.mp e
  rw [h.neighbor_split iu iv]
  by_cases both : G u i = true ∧ G v i = true
  · have left := card_erase_add_one (mem_inter.mpr
      ⟨hood_mem.mpr h.edge,hood_mem.mpr (m.rev both.2)⟩)
    have right := card_erase_add_one (mem_inter.mpr
      ⟨hood_mem.mpr (m.rev h.edge),hood_mem.mpr (m.rev both.1)⟩)
    rw [m.adj _ _ both.1] at left
    rw [m.adj _ _ both.2] at right
    have dis : Disjoint ((hood G u ∩ hood G i).erase v) ((hood G v ∩ hood G i).erase u) := by
      rw [disjoint_left]
      intro j hj hk
      simp only [mem_erase,mem_inter,hood_mem] at hj hk
      exact h.both_forbidden hj.2.2 both.1 both.2 hj.2.1 hk.2.1
    rw [card_union_of_disjoint dis]; omega
  rcases or with ui|vi
  · have sub : (hood G v ∩ hood G i).erase u ⊆ (hood G u ∩ hood G i).erase v := by
      intro j hj
      simp only [mem_erase,mem_inter,hood_mem] at hj ⊢
      have uj := (h.no_conflict hj.2.2 iv hj.1 ui hj.2.1).resolve_left (fun vi => both ⟨ui,vi⟩)
      exact ⟨(m.distinct hj.2.1).symm,uj,hj.2.2⟩
    have ne : v ∉ hood G u ∩ hood G i := fun t => both ⟨ui,m.rev (hood_mem.mp (mem_inter.mp t).2)⟩
    rw [union_eq_left.mpr sub,erase_eq_of_notMem ne,m.adj _ _ ui]
  · have sub : (hood G u ∩ hood G i).erase v ⊆ (hood G v ∩ hood G i).erase u := by
      intro j hj
      simp only [mem_erase,mem_inter,hood_mem] at hj ⊢
      have vj := (h.no_conflict (m.rev hj.2.2) hj.1 iu hj.2.1 vi).resolve_right (fun ui => both ⟨ui,vi⟩)
      exact ⟨(m.distinct hj.2.1).symm,vj,hj.2.2⟩
    have ne : u ∉ hood G v ∩ hood G i := fun t => both ⟨m.rev (hood_mem.mp (mem_inter.mp t).2),vi⟩
    rw [union_eq_right.mpr sub,erase_eq_of_notMem ne,m.adj _ _ vi]

theorem merge_adj (m : Mesh G) (i j) (ij : merge G u v i j = true) :
    (hood (merge G u v) i ∩ hood (merge G u v) j).card = 2 := by
  by_cases iu : i = u
  · subst i; exact h.adjacent_count m ij
  by_cases ju : j = u
  · subst j; rw [inter_comm];exact h.adjacent_count m ((h.merged_sym _ _).trans ij)
  have iv : i ≠ v := fun e => merged_deleted (mem_support.mpr ⟨j,e ▸ ij⟩)
  have jv : j ≠ v := fun e => merged_deleted (mem_support.mpr ⟨i,e ▸ (h.merged_sym _ _).trans ij⟩)
  exact h.old_count m iu iv ju jv ((h.merge_off iu iv ju jv).symm.trans ij)

end T21.Hull27.Contractible


namespace T21.Hull27.Contractible
variable {G : AdjTable} {u v a b i : Vertex}
variable (h : Contractible G u v a b)
include h

theorem common_degree (m : Mesh G) (ui : G u i = true) (vi : G v i = true) :
    5 ≤ (hood G i).card := by
  have uv := h.distinct
  have left : ∃ x, x ≠ v ∧ G u x = true ∧ G i x = true := by
    have ht := card_erase_add_one (mem_inter.mpr ⟨hood_mem.mpr h.edge,hood_mem.mpr (m.rev vi)⟩)
    rw [m.adj _ _ ui] at ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((hood G u ∩ hood G i).erase v).card by omega)
    exact ⟨x,by simpa only [mem_erase,mem_inter,hood_mem] using hx⟩
  have right : ∃ y, y ≠ u ∧ G v y = true ∧ G i y = true := by
    have ht := card_erase_add_one (mem_inter.mpr ⟨hood_mem.mpr (m.rev h.edge),hood_mem.mpr (m.rev ui)⟩)
    rw [m.adj _ _ vi] at ht
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((hood G v ∩ hood G i).erase u).card by omega)
    exact ⟨y,by simpa only [mem_erase,mem_inter,hood_mem] using hy⟩
  obtain ⟨x,xv,ux,ix⟩ := left
  obtain ⟨y,yu,vy,iy⟩ := right
  have vx : G v x = false := Bool.eq_false_iff.mpr fun e => h.both_forbidden ix ui vi ux e
  have uy : G u y = false := Bool.eq_false_iff.mpr fun e => h.both_forbidden iy ui vi e vy
  have xy := h.square x y xv yu ux vx uy vy
  have xr : x ≠ y := fun e => Bool.false_ne_true (uy.symm.trans (e ▸ ux))
  have hx : (hood G x ∩ hood G i).card = 2 := m.adj _ _ (m.rev ix)
  have sub : ({u,v,x,y} : Finset Vertex) ⊆ hood G i := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rw [hood_mem]
    rcases hz with e|e|e|e
    · exact e.symm ▸ m.rev ui
    · exact e.symm ▸ m.rev vi
    · exact e.symm ▸ ix
    · exact e.symm ▸ iy
  have cs : ({u,v,x,y} : Finset Vertex).card = 4 := by
    simp [uv,m.distinct ux,yu.symm,xv.symm,m.distinct vy,xr]
  by_contra bad
  have eq : ({u,v,x,y} : Finset Vertex) = hood G i :=
    eq_of_subset_of_card_le sub (by omega)
  have one : hood G x ∩ hood G i ⊆ {u} := by
    intro z hz
    rw [← eq,mem_inter,hood_mem,mem_insert,mem_insert,mem_insert,mem_singleton] at hz
    rw [mem_singleton]
    have e := hz.1
    rcases hz.2 with p|p|p|p
    · exact p
    · rw [p,m.sym,vx] at e;contradiction
    · rw [p,m.loop] at e;contradiction
    · rw [p,xy] at e;contradiction
  have := card_le_card one
  rw [card_singleton] at this
  omega

theorem merge_mesh (m : Mesh G) : Mesh (merge G u v) := by
  refine ⟨h.merged_sym,fun i => by simp [merge],?_,h.merge_adj m,h.merge_link m⟩
  intro i hi
  rw [h.merge_support,mem_erase] at hi
  by_cases iu : i = u
  · subst i
    have := h.head_size
    have hu := m.min u (m.vertex h.edge)
    have hv := m.min v (m.vertex (m.rev h.edge))
    omega
  have he := h.row_size iu hi.1
  split at he
  · rename_i mark
    have hm := (h.common i).mpr mark
    have := h.common_degree m hm.1 hm.2
    omega
  · rw [add_zero] at he
    rw [he]; exact m.min i hi.2


theorem weight (hw : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    (∑ i ∈ support (merge G u v), (hood (merge G u v) i).card) + 12 =
      6 * (support (merge G u v)).card := by
  have vs := mem_support.mpr ⟨_,(h.sym _ _).trans h.edge⟩
  have us := mem_erase.mpr ⟨h.distinct,mem_support.mpr ⟨_,h.edge⟩⟩
  let S := ((support G).erase v).erase u
  let f := fun i => (hood G i).card
  let k := fun i => (hood (merge G u v) i).card
  have mem (i) (e : i = a ∨ i = b) : i ∈ S :=
    let ⟨iu,iv,ui,_⟩ := h.marker e
    mem_erase.mpr ⟨iu,mem_erase.mpr ⟨iv,mem_support.mpr ⟨_,(h.sym _ _).trans ui⟩⟩⟩
  have cnt (i) (hi : i ∈ S) : k i + ((if i = a then 1 else 0) + (if i = b then 1 else 0)) = f i := by
    have ht := h.row_size (mem_erase.mp hi).1 (mem_erase.mp (mem_erase.mp hi).2).1
    by_cases ia : i = a
    · simpa [f,k,ia,h.ab] using ht
    · simpa [f,k,ia] using ht
  have eq := sum_congr (s₁ := S) rfl cnt
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    if_pos (mem a (Or.inl rfl)),if_pos (mem b (Or.inr rfl))] at eq
  have e₁ : (∑ i ∈ S, f i) + f u = ∑ i ∈ (support G).erase v, f i := sum_erase_add _ f us
  have e₂ : (∑ i ∈ (support G).erase v, f i) + f v = ∑ i ∈ support G, f i := sum_erase_add _ f vs
  have e₃ : (∑ i ∈ S, k i) + k u = ∑ i ∈ (support G).erase v, k i := sum_erase_add _ k us
  have e₄ : k u + 4 = f u + f v := h.head_size
  have len := card_erase_add_one vs
  rw [h.merge_support]
  change (∑ i ∈ (support G).erase v, k i) + 12 = _
  change (∑ i ∈ support G, f i) + 12 = _ at hw
  change S.sum k + (1 + 1) = S.sum f at eq
  rw [← e₂,← e₁,← len] at hw
  rw [← e₃]
  change ((S.sum k + k u) + 12) = _
  change ((S.sum f + f u) + f v) + 12 = _ at hw
  omega

end T21.Hull27.Contractible





namespace T21.Hull27.Contractible
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem same_fiber (he : fold u v i = fold u v j) :
    i = j ∨ G i j = true :=
  if hi : i = v then
    if hj : j = v then Or.inl (hi.trans hj.symm)
    else
      have h1 : u = j := by simpa [fold,hi,hj] using he
      Or.inr (by rw [hi,← h1,h.sym]; exact h.edge)
  else if hj : j = v then
    have h1 : i = u := by simpa [fold,hi,hj] using he
    Or.inr (by rw [hj,h1]; exact h.edge)
  else Or.inl (by simpa [fold,hi,hj] using he)

def core (G : AdjTable) (u v : Vertex) (S : Finset Vertex) :=
  (support G).filter fun i => fold u v i ∉ S

theorem core_conn (hc : Linked (merge G u v) (support (merge G u v) \ S)) :
    Linked G (core G u v S) :=
  fun P cl x hx px y hy =>
    let R := fun i => ∀ j ∈ core G u v S, fold u v j = i → P j
    have here : R (fold u v x) :=
      fun j hj he => (h.same_fiber he.symm).elim (fun e => e ▸ px)
        (fun e => cl _ _ hx hj e px)
    have inside : ∀ i ∈ core G u v S, fold u v i ∈ support (merge G u v) \ S :=
      fun _ h₁ => mem_sdiff.mpr
        ⟨h.subset_fold (mem_filter.mp h₁).1, (mem_filter.mp h₁).2⟩
    have hcR : ClosedOn (merge G u v) (support (merge G u v) \ S) R :=
      fun i j hi hj ij hiR k hk he =>
        let ⟨x,y,e,hx,hy⟩ := h.pull_edge ij
        have hx' : x ∈ core G u v S :=
          mem_filter.mpr ⟨mem_support.mpr ⟨_,e⟩,hx.symm ▸ (mem_sdiff.mp hi).2⟩
        have hy' : y ∈ core G u v S :=
          mem_filter.mpr ⟨mem_support.mpr ⟨_,(h.sym _ _).trans e⟩,hy.symm ▸ (mem_sdiff.mp hj).2⟩
        have py := cl _ _ hx' hy' e (hiR _ hx' hx)
        (h.same_fiber (hy.trans he.symm)).elim (fun eq => eq ▸ py)
          (fun ey => cl _ _ hy' hk ey py)
    hc _ hcR _ (inside _ hx) here _ (inside _ hy) _ hy rfl

theorem extend_core (hc : Linked (merge G u v) (support (merge G u v) \ S))
    (hr : ∀ i ∈ T, fold u v i ∈ S)
    (near : ∀ i ∈ support G \ T, ∃ j ∈ core G u v S, i = j ∨ G i j = true) :
    Linked G (support G \ T) :=
  fun P cl x hx px y hy =>
    have sub : core G u v S ⊆ support G \ T :=
      fun i hi => mem_sdiff.mpr ⟨(mem_filter.mp hi).1, fun he => (mem_filter.mp hi).2 (hr i he)⟩
    let ⟨i,hi,hxi⟩ := near x hx
    let ⟨j,hj,hyj⟩ := near y hy
    have pi := hxi.elim (fun e => e ▸ px) (fun e => cl _ _ hx (sub hi) e px)
    have pj := h.core_conn hc P (fun _ _ f g => cl _ _ (sub f) (sub g)) _ hi pi _ hj
    hyj.elim (fun e => e.symm ▸ pj) (fun e => cl _ _ (sub hj) hy ((h.sym _ _).trans e) pj)

end T21.Hull27.Contractible


namespace T21.Hull27.Contractible
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem v_notin (hs : RingSet (merge G u v) S) : v ∉ S :=
  fun hv =>
    let ⟨w, hw⟩ := card_pos.mp ((by decide : 0 < 2).trans_eq (hs.2.1 v hv).symm)
    merged_deleted (H := G) (u := u) (v := v)
      (mem_support.mpr ⟨w,hood_mem.mp (mem_inter.mp hw).1⟩)

theorem outside_neighbor (m : Mesh G) (hs : RingSet (merge G u v) S)
    (he : i = u ∨ i = v) (hi : i ∈ support G) (hu : u ∈ S) :
    ∃ j ∈ core G u v S, G i j = true :=
  let K := hood (merge G u v) u ∩ S
  let t := (if i = u then v else u)
  have size : (insert t K).card < (hood G i).card :=
    (card_insert_le _ _).trans_lt (by
      have hh : K.card = 2 := hs.2.1 _ hu
      have := m.min i hi
      omega)
  let ⟨j,hj,hk⟩ := exists_mem_notMem_of_card_lt_card size
  have ij := hood_mem.mp hj
  have hv : j ≠ v ∧ j ≠ u := by
    have jt : j ≠ t := fun e => hk (mem_insert.mpr (Or.inl e))
    have ji : j ≠ i := (m.distinct ij).symm
    exact he.elim (fun e => ⟨by simpa only [t,if_pos e] using jt, e ▸ ji⟩)
      (fun e => ⟨e ▸ ji, by simpa only [t, if_neg (show i ≠ u from e ▸ h.distinct.symm)] using jt⟩)
  have jp : merge G u v u j = true :=
    h.merged_neighbor.mpr ⟨hv.2,hv.1,he.elim (fun e => Or.inl (e ▸ ij)) (fun e => Or.inr (e ▸ ij))⟩
  have joff : fold u v j ∉ S :=
    fun e => hk (mem_insert.mpr (Or.inr (mem_inter.mpr
      ⟨hood_mem.mpr jp, by simpa only [fold, if_neg hv.1] using e⟩)))
  ⟨j,mem_filter.mpr ⟨mem_support.mpr ⟨_,m.rev ij⟩, joff⟩,ij⟩

theorem transfer (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (ht : RingSet G T) (image : ∀ i ∈ T, fold u v i ∈ S)
    (rest : ∀ i ∈ S, i ≠ u → i ∈ T) :
    ¬ Linked (merge G u v) (support (merge G u v) \ S) :=
  fun hc => sep T ht (h.extend_core hc image (fun i hi =>
    if hf : fold u v i ∈ S then
      have hu : fold u v i = u := Classical.byContradiction fun hne =>
        have hiv : i ≠ v := fun e => hne (by simp [fold,e])
        (mem_sdiff.mp hi).2 (by simpa only [fold, if_neg hiv] using rest _ hf hne)
      have he : i = u ∨ i = v :=
        if e : i = v then Or.inr e else Or.inl (by simpa only [fold,if_neg e] using hu)
      let ⟨j,hj,ij⟩ := h.outside_neighbor m hs he (mem_sdiff.mp hi).1 (hu ▸ hf)
      ⟨j,hj,Or.inr ij⟩
    else ⟨i,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hf⟩, Or.inl rfl⟩))

end T21.Hull27.Contractible


namespace T21.Hull27
open Finset
open scoped Classical
variable {G H : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}

theorem RingSet.rename (hs : RingSet H S) (σ : Equiv.Perm Vertex)
    (he : ∀ i ∈ S, ∀ j ∈ S, G (σ i) (σ j) = H i j) : RingSet G (S.image σ) := by
  refine ⟨hs.1.image _, ?_, ?_⟩
  · exact fun y hy =>
      let ⟨i,hi,e⟩ := mem_image.mp hy
      have hi' : (hood G (σ i) ∩ S.image σ).card = 2 := by
        rw [hood_card, sum_image σ.injective.injOn]
        exact (sum_congr rfl (fun j hj => congrArg Bool.toNat (he i hi j hj))).trans
          ((hood_card H i S).symm.trans (hs.2.1 i hi))
      e ▸ hi'
  · intro i hi j hj k hk
    exact
      let ⟨x,hx,ex⟩ := mem_image.mp hi
      let ⟨y,hy,ey⟩ := mem_image.mp hj
      let ⟨z,hz,ez⟩ := mem_image.mp hk
      by rw [← ex,← ey,← ez,he _ hx _ hy,he _ hy _ hz,he _ hz _ hx]; exact hs.2.2 x hx y hy z hz

namespace Contractible
variable (h : Contractible G u v a b)
include h

theorem thin (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (σ : Equiv.Perm Vertex) (he : σ u = u ∨ σ u = v)
    (fixed : ∀ i ∈ S, i ≠ u → σ i = i)
    (sel : u ∈ S → ∀ y ∈ S, y ≠ u → merge G u v u y = true → G (σ u) y = true) :
    ¬ Linked (merge G u v) (support (merge G u v) \ S) :=
  have nv := h.v_notin hs
  have nonv : ∀ y ∈ S, y ≠ v := fun _ hy e => nv (e ▸ hy)
  have keep (hu : u ∈ S) (y) (hy : y ∈ S) :
      G (σ u) (σ y) = merge G u v u y := by
    by_cases e : y = u
    · simp only [e, h.loop, merge, or_true, if_true]
    · rw [fixed y hy e]
      exact Bool.eq_iff_iff.mpr
        ⟨fun hσ => h.merged_neighbor.mpr ⟨e,nonv y hy,
          he.elim (fun k => Or.inl (k ▸ hσ)) (fun k => Or.inr (k ▸ hσ))⟩,sel hu y hy e⟩
  have e (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      G (σ i) (σ j) = merge G u v i j :=
    if ei : i = u then by subst i; exact keep hi _ hj
    else if ej : j = u then by subst j; rw [h.sym,h.merged_sym]; exact keep hj _ hi
    else by rw [fixed _ hi ei, fixed _ hj ej, h.merge_off ei (nonv _ hi) ej (nonv _ hj)]
  have img : ∀ i ∈ S.image σ, fold u v i ∈ S := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact if xu : x = u then
      have hu : u ∈ S := xu ▸ hx
      he.elim (fun es => by simp only [xu,es,fold,if_neg h.distinct,hu])
        (fun es => by simp [xu,es,fold,hu])
    else by simpa only [fixed x hx xu, fold,if_neg (nonv x hx)] using hx
  have rest : ∀ i ∈ S, i ≠ u → i ∈ S.image σ :=
    fun i hi hu => mem_image.mpr ⟨i,hi,fixed i hi hu⟩
  h.transfer m sep hs (hs.rename σ e) img rest

end Contractible
end T21.Hull27


namespace T21.Hull27.Contractible
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j x y : Vertex} {S : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem thick_free (m : Mesh G) (hs : RingSet (merge G u v) S)
    (hn : hood G v ∩ insert v S = {u,y}) (hy : G u y = false) :
    TriFree G (insert v S) :=
  have nv := h.v_notin hs
  have off (i) (hi : i ∈ S) : i ≠ v := fun e => nv (e ▸ hi)
  have lift {i j} (hi : i ∈ S) (hj : j ∈ S) (ij : G i j = true) : merge G u v i j = true :=
    (h.lift_edge ij).elim (fun e => (m.distinct ij
      (by simpa only [fold,if_neg (off i hi),if_neg (off j hj)] using e)).elim)
      (fun e => by simpa only [fold,if_neg (off i hi),if_neg (off j hj)] using e)
  have via {i j} (hi : i ∈ insert v S) (hj : j ∈ insert v S)
      (vi : G v i = true) (ij : G i j = true) (jv : G j v = true) : False :=
    have hi' : i = u ∨ i = y := by
      simpa only [hn,mem_insert,mem_singleton] using
        (mem_inter.mpr ⟨hood_mem.mpr vi,hi⟩ : i ∈ hood G v ∩ insert v S)
    have hj' : j = u ∨ j = y := by
      simpa only [hn,mem_insert,mem_singleton] using
        (mem_inter.mpr ⟨hood_mem.mpr (m.rev jv),hj⟩ : j ∈ hood G v ∩ insert v S)
    by
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      all_goals first | exact m.distinct ij rfl | exact Bool.false_ne_true (hy.symm.trans ij) |
        exact Bool.false_ne_true (hy.symm.trans (m.rev ij))
  fun i hi j hj k hk ij jk => Bool.eq_false_iff.mpr fun ki =>
    (mem_insert.mp hi).elim (fun iv => via hj hk (iv ▸ ij) jk (iv ▸ ki)) fun iS =>
    (mem_insert.mp hj).elim (fun jv => via hk hi (jv ▸ jk) ki (jv ▸ ij)) fun jS =>
    (mem_insert.mp hk).elim (fun kv => via hi hj (kv ▸ ki) ij (kv ▸ jk)) fun kS =>
      Bool.false_ne_true ((hs.2.2 i iS j jS k kS (lift iS jS ij) (lift jS kS jk)).symm.trans
        (lift kS iS ki))

theorem other_count (m : Mesh G) (hs : RingSet (merge G u v) S)
    (hu : u ∈ S) (apart : ∀ i ∈ S, i ≠ u → G u i = true → G v i = true → False)
    (hi : i ∈ S) (iu : i ≠ u) : (hood G i ∩ insert v S).card = 2 :=
  have nv := h.v_notin hs
  have iv : i ≠ v := fun e => nv (e ▸ hi)
  have both : (G i u).toNat + (G i v).toNat = (merge G u v i u).toNat := by
    have bad : G i u = true → G i v = true → False := fun hu hv => apart i hi iu (m.rev hu) (m.rev hv)
    simp only [merge,iv,iu,h.distinct,or_self,if_false,if_true]
    cases hx : G i u <;> cases hy : G i v <;> first | rfl | exact (bad hx hy).elim
  have inside : ∑ j ∈ S.erase u, (G i j).toNat = ∑ j ∈ S.erase u, (merge G u v i j).toNat :=
    sum_congr rfl (fun j hj => congrArg Bool.toNat
      (h.merge_off iu iv (mem_erase.mp hj).1 (fun e => nv (e ▸ (mem_erase.mp hj).2))).symm)
  by
    rw [hood_card, sum_insert nv, ← hs.2.1 i hi, hood_card]
    rw [← add_sum_erase S (fun j => (G i j).toNat) hu,
        ← add_sum_erase S (fun j => (merge G u v i j).toNat) hu, inside, ← both]
    omega



theorem thick (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (hu : u ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (yu : y ≠ u) (gx : merge G u v u x = true)
    (gy : merge G u v u y = true) (vx : G v x = false) (uy : G u y = false) :
    ¬Linked (merge G u v) (support (merge G u v) \ S) :=
  have nv := h.v_notin hs
  have ux := (h.merged_neighbor.mp gx).2.2.resolve_right (by simp [vx])
  have vy := (h.merged_neighbor.mp gy).2.2.resolve_left (by simp [uy])
  have xy : x ≠ y := fun e => Bool.false_ne_true (uy.symm.trans (e ▸ ux))
  have two : hood (merge G u v) u ∩ S = {x,y} :=
    pair_of_card (hs.2.1 u hu) (mem_inter.mpr ⟨hood_mem.mpr gx,hx⟩)
      (mem_inter.mpr ⟨hood_mem.mpr gy,hy⟩) xy
  have outer (i) (hi : i ∈ S) (n : i ≠ u) (he : G u i = true ∨ G v i = true) :
      i = x ∨ i = y :=
    have e : i ∈ hood (merge G u v) u ∩ S := mem_inter.mpr ⟨hood_mem.mpr
      (h.merged_neighbor.mpr ⟨n,fun e => nv (e ▸ hi),he⟩),hi⟩
    by simpa only [two,mem_insert,mem_singleton] using e
  have first (i) (hi : i ∈ S) (e : G u i = true) : i = x :=
    (outer _ hi (m.distinct e).symm (.inl e)).resolve_right
      (fun eq => Bool.false_ne_true (uy.symm.trans (eq ▸ e)))
  have second (i) (hi : i ∈ S) (n : i ≠ u) (e : G v i = true) : i = y :=
    (outer _ hi n (.inr e)).resolve_left (fun eq => Bool.false_ne_true (vx.symm.trans (eq ▸ e)))
  have third (i) (hi : i ∈ S) (n : i ≠ u) (ui : G u i = true) (vi : G v i = true) : False :=
    xy ((first i hi ui).symm.trans (second i hi n vi))
  have cu : hood G u ∩ insert v S = {v,x} :=
    ext fun i => by
      simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      exact ⟨fun h₁ => h₁.2.imp_right (fun hi => first i hi h₁.1),
        fun h₁ => h₁.elim (fun e => ⟨e.symm ▸ h.edge, Or.inl e⟩)
          (fun e => ⟨e.symm ▸ ux, Or.inr (e.symm ▸ hx)⟩)⟩
  have cv : hood G v ∩ insert v S = {u,y} :=
    ext fun i => by
      simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      exact ⟨fun h₁ => or_iff_not_imp_left.mpr fun e =>
        second i (h₁.2.resolve_left (m.distinct h₁.1).symm) e h₁.1,
        fun h₁ => h₁.elim (fun e => ⟨e.symm ▸ m.rev h.edge, Or.inr (e.symm ▸ hu)⟩)
          (fun e => ⟨e.symm ▸ vy, Or.inr (e.symm ▸ hy)⟩)⟩
  have ht : RingSet G (insert v S) :=
    ⟨insert_nonempty _ _, fun i hi =>
      if ei : i = u then by simp [ei,cu,(h.merged_neighbor.mp gx).2.1.symm]
      else (mem_insert.mp hi).elim (fun e => by simp [e,cv,yu.symm])
        (fun e => h.other_count m hs hu third e ei),
      h.thick_free m hs cv uy⟩
  h.transfer m sep hs ht (fun i hi =>
    (mem_insert.mp hi).elim (fun e => by simp [fold,e,hu])
      (fun hc => by simp [fold,show i ≠ v from fun e => nv (e ▸ hc),hc]))
    (fun _ hi _ => mem_insert_of_mem hi)


theorem merge_separates (m : Mesh G) (sep : Separates G) :
    Separates (merge G u v) :=
  fun S hs =>
    if hu : u ∈ S then
      if left : ∀ y ∈ S, y ≠ u → merge G u v u y = true → G u y = true then
        h.thin m sep hs (Equiv.refl _) (Or.inl rfl) (fun _ _ _ => rfl) (fun _ => left)
      else if right : ∀ x ∈ S, x ≠ u → merge G u v u x = true → G v x = true then
        h.thin m sep hs (Equiv.swap u v) (.inr (Equiv.swap_apply_left _ _))
          (fun i hi iu => Equiv.swap_apply_of_ne_of_ne iu (fun e => h.v_notin hs (e ▸ hi)))
          (by simpa only [Equiv.swap_apply_left] using fun _ : u ∈ S => right)
      else by
        push Not at left right
        exact
          let ⟨x,hx,_,gx,xv⟩ := right
          let ⟨y,hy,yu,gy,uy⟩ := left
          h.thick m sep hs hu hx hy yu gx gy (Bool.eq_false_iff.mpr xv) (Bool.eq_false_iff.mpr uy)
    else h.thin m sep hs (Equiv.refl _) (Or.inl rfl) (fun _ _ _ => rfl)
      (fun h₁ => (hu h₁).elim)

end T21.Hull27.Contractible



namespace T21.Hull27
open Finset
open scoped Classical
namespace Base
variable {G : AdjTable}

def miss (G : AdjTable) (x : Vertex) := support G \ hood G x

structure Six (G : AdjTable) : Prop where
  graph : Mesh G
  size : (support G).card = 6
  deg : ∀ x ∈ support G, (hood G x).card = 4

theorem six_of_sum (m : Mesh G) (n : (support G).card = 6)
    (w : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) : Six G :=
  have h : (∑ _ ∈ support G, (4:ℕ)) = ∑ i ∈ support G, (hood G i).card := by
    rw [sum_const, smul_eq_mul]
    omega
  ⟨m, n, fun i hi => ((sum_eq_sum_iff_of_le m.min).mp h i hi).symm⟩

variable (m : Six G) {x y z : Vertex}
include m

theorem misses (hx : x ∈ support G) : (miss G x).card = 2 :=
  have hs : hood G x ⊆ support G :=
    fun _ hj => mem_support.mpr ⟨_,(m.graph.sym _ _).trans (hood_mem.mp hj)⟩
  by rw [miss,card_sdiff_of_subset hs,m.size,m.deg x hx]

theorem self_mem (hx : x ∈ support G) : x ∈ miss G x :=
  mem_sdiff.mpr ⟨hx, fun e => Bool.false_ne_true ((m.graph.loop _).symm.trans (hood_mem.mp e))⟩

theorem same (hx : x ∈ support G) (hy : y ∈ miss G x) : miss G y = miss G x :=
  have hs := (mem_sdiff.mp hy).1
  if e : x = y then by rw [e]
  else
    have f : x ∈ miss G y :=
      mem_sdiff.mpr ⟨hx, fun h => (mem_sdiff.mp hy).2
        (hood_mem.mpr ((m.graph.sym _ _).trans (hood_mem.mp h)))⟩
    have eq : ∀ S : Finset Vertex, S.card = 2 → x ∈ S → y ∈ S → S = {x,y} :=
      fun _ h hx hy => (eq_of_subset_of_card_le
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [h,e])).symm
    (eq _ (misses m hs) f (self_mem m hs)).trans
      (eq _ (misses m hx) (self_mem m hx) hy).symm

theorem disjoint_of_distinct (hx : x ∈ support G) (hy : y ∈ support G)
    (hn : y ∉ miss G x) : Disjoint (miss G x) (miss G y) :=
  Finset.disjoint_left.mpr fun _ ha hb => hn
    (((same m hy hb).symm.trans (same m hx ha)) ▸ self_mem m hy)

theorem centers : ∃ p : Fin 3 → Vertex, (∀ i, p i ∈ support G) ∧
    ∀ i j, i ≠ j → Disjoint (miss G (p i)) (miss G (p j)) :=
  let ⟨x,hx⟩ := card_pos.mp (show 0 < (support G).card by rw [m.size]; decide)
  let ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card
    (show (miss G x).card < (support G).card by rw [misses m hx,m.size];decide)
  have hxy := disjoint_of_distinct m hx hy hny
  have h : (miss G x ∪ miss G y).card < (support G).card := by
    rw [card_union_of_disjoint hxy,misses m hx,misses m hy,m.size]
    decide
  let ⟨z,hz,hnz⟩ := exists_mem_notMem_of_card_lt_card h
  have hxz := disjoint_of_distinct m hx hz (fun e => hnz (mem_union_left _ e))
  have hyz := disjoint_of_distinct m hy hz (fun e => hnz (mem_union_right _ e))
  ⟨![x,y,z], by intro i; fin_cases i <;> assumption, by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hxz,hxz.symm,hyz,hyz.symm]⟩


def active (p : Fin 3 × Bool) : Vertex := ⟨2*p.1.val + p.2.toNat,
  by have := p.1.isLt; cases p.2 <;> simp <;> omega⟩

omit m in
theorem inj_active : Function.Injective active :=
  show ∀ ⦃a b⦄, active a = active b → a = b by decide

omit m in
theorem active_lt (i : Fin 3 × Bool) : (active i).val < 6 :=
  (show ∀ j, (active j).val < 6 by decide) i

omit m in
theorem active_pairs (i j : Fin 3 × Bool) :
    octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 :=
  (show ∀ i j, octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 by decide) i j

theorem index_pair : ∃ f : Fin 3 × Bool → Vertex,
    Function.Injective f ∧ (∀ i, f i ∈ support G) ∧
    ∀ i j, G (f i) (f j) = true ↔ i.1 ≠ j.1 :=
  let ⟨p,hp,dis⟩ := centers m
  have choose : ∀ i, ∃ g : Bool → Vertex, Function.Injective g ∧ ∀ j, g j ∈ miss G (p i) :=
    fun i =>
      let ⟨x,y,ne,e⟩ := card_eq_two.mp (misses m (hp i))
      ⟨fun j => if j then x else y,
        fun a b => by cases a <;> cases b <;> simp [ne,ne.symm],
        fun j => by cases j <;> simp [e]⟩
  let f := fun a : Fin 3 × Bool => (choose a.1).choose a.2
  have hit (a : Fin 3 × Bool) : f a ∈ miss G (p a.1) := (choose a.1).choose_spec.2 a.2
  have fs (a) : f a ∈ support G := (mem_sdiff.mp (hit a)).1
  have eq (a b : Fin 3 × Bool) (e : f a = f b) : a.1 = b.1 :=
    Classical.byContradiction fun n =>
      (disjoint_left.mp (dis _ _ n)) (hit a) (e.symm ▸ hit b)
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have hi : i = j := eq _ _ e
    subst j
    exact congrArg (Prod.mk i) ((choose i).choose_spec.1 e)
  have iff (a b : Fin 3 × Bool) : f b ∈ miss G (f a) ↔ a.1 = b.1 :=
    (show f b ∈ miss G (f a) ↔ f b ∈ miss G (p a.1) by rw [same m (hp _) (hit a)]).trans
      ⟨fun h => Classical.byContradiction fun n => disjoint_left.mp (dis _ _ n) h (hit b),
       fun h => by rw [h]; exact hit b⟩
  ⟨f, inj, fs, fun a b => by
    simp only [miss, mem_sdiff, fs, true_and, hood_mem] at iff
    exact (not_not.symm.trans (not_congr (iff a b)))⟩


theorem identify : Same octahedral G :=
  let ⟨g,hg,hs,adj⟩ := index_pair m
  let ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair active g inj_active hg
  have im : univ.image g = support G :=
    eq_of_subset_of_card_le (fun _ hi => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hs j)
      (by rw [m.size,card_image_of_injective _ hg,card_univ];decide)
  have from_active (i : Vertex) (h : σ i ∈ support G) : ∃ j, active j = i :=
    let ⟨j,_,hj⟩ := mem_image.mp (show σ i ∈ univ.image g by rwa [im])
    ⟨j,σ.injective ((hσ j).trans hj)⟩
  have from_index (i : Vertex) (hi : i.val < 6) : ∃ j, active j = i :=
    (show ∀ k : Vertex, k.val < 6 → ∃ j, active j = k by decide) i hi
  have e (i j) : octahedral i j = G (σ i) (σ j) := by
    apply Bool.eq_iff_iff.mpr
    exact
      have both (ex : ∃ a, active a = i) (ey : ∃ b, active b = j) :
          octahedral i j = true ↔ G (σ i) (σ j) = true :=
        let ⟨a,ea⟩ := ex
        let ⟨b,eb⟩ := ey
        by rw [← ea, ← eb, hσ, hσ, active_pairs, adj]
      ⟨fun h =>
          have hv := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
          (both (from_index _ (Nat.blt_eq.mp hv.1)) (from_index _ (Nat.blt_eq.mp hv.2))).mp h,
        fun h => (both (from_active _ (mem_support.mpr ⟨_, h⟩))
          (from_active _ (mem_support.mpr ⟨_, (m.graph.sym _ _).trans h⟩))).mpr h⟩
  ⟨σ,e⟩

end Base
end T21.Hull27



namespace T21.Hull27
inductive Stack : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) : Stack 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b)
      (size : (support (merge H u v)).card = n)
      (prev : Stack n (merge H u v)) : Stack (n+1) H
theorem reduce_mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Stack (n+6) G := by
  induction n with
  | zero => exact fun _ m _ _ hn hw => .oct (Base.identify (Base.six_of_sum m hn hw))
  | succ n ih =>
    intro G m hc hs hn hw
    exact
      let ⟨u,v,a,b,c⟩ := m.contract hc hs (by omega) hw
      have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
      have ne : (support (merge G u v)).card = n + 6 := by
        rw [c.merge_support,card_erase_of_mem hv,hn]
        omega
      Stack.contract c ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        ne (c.weight hw))


end T21.Hull27
