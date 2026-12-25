import T21.GlobalAtlas
import Mathlib.LinearAlgebra.Matrix.Rank
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace T21.Hull27.Darts
abbrev Dart (E : Type) := Bool × E
variable {E F : Type}

def rev (d : Dart E) : Dart E := (!d.1, d.2)
@[simp] theorem rev_rev (d : Dart E) : rev (rev d) = d := by simp [rev]

structure Map (E F : Type) where
  src : Dart E → Label
  face : Dart E → F
  step : Equiv.Perm (Dart E)
  src_onto : Function.Surjective src
  face_onto : Function.Surjective face
  step_src : ∀ d, src (step d) = src (rev d)
  step_face : ∀ d, face (step d) = face d
  src_cycle : ∀ d e, src d = src e → ∃ n : ℕ, (step ∘ rev)^[n] d = e
  face_cycle : ∀ d e, face d = face e → ∃ n : ℕ, (⇑step)^[n] d = e
def grad {A : Type} [DecidableEq A] (lab : Dart E → A) : Matrix E A ℝ :=
  Matrix.of fun e a => (if lab (false,e) = a then 1 else 0) -
                         (if lab (true,e) = a then 1 else 0)

theorem grad_apply {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) (e : E) :
    (grad lab).mulVecLin x e = x (lab (false,e)) - x (lab (true,e)) := by
  simp [grad, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem grad_ker {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) :
    x ∈ LinearMap.ker (grad lab).mulVecLin ↔ ∀ d, x (lab d) = x (lab (rev d)) :=
  ⟨fun h ⟨b,e⟩ =>
    have he := sub_eq_zero.mp ((grad_apply lab x e).symm.trans (congrFun (LinearMap.mem_ker.mp h) e))
    by cases b; exact he; exact he.symm,
   fun h => LinearMap.mem_ker.mpr (funext fun e =>
     (grad_apply lab x e).trans (sub_eq_zero.mpr (h (false,e))))⟩

theorem descend {A : Type} (lab : Dart E → A) (σ : Dart E → Dart E)
    (surj : Function.Surjective lab)
    (cyc : ∀ d e, lab d = lab e → ∃ n : ℕ, σ^[n] d = e)
    (x : Dart E → ℝ) (hx : ∀ d, x (σ d) = x d) :
    ∃ y : A → ℝ, ∀ d, y (lab d) = x d := by
  obtain ⟨s,hs⟩ := surj.hasRightInverse
  refine ⟨x ∘ s,fun d => ?_⟩
  have eqn : ∀ n : ℕ, x (σ^[n] d) = x d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',hx,ih]
  obtain ⟨n,hn⟩ := cyc d (s (lab d)) (hs _).symm
  exact (congrArg x hn.symm).trans (eqn n)

def lift {A : Type} (lab : Dart E → A) : (A → ℝ) →ₗ[ℝ] (Dart E → ℝ) where
  toFun x := x ∘ lab
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



def components (M : Map E F) : ℕ := finrank ℝ (LinearMap.ker (grad M.src).mulVecLin)

theorem components_pos (M : Map E F) : 0 < components M :=
  have he : (fun _ : Label => (1:ℝ)) ∈ LinearMap.ker (grad M.src).mulVecLin :=
    (grad_ker _ _).mpr fun _ => rfl
  finrank_pos_iff.mpr ⟨⟨⟨_,he⟩,0, fun h => by
    have e : (1:ℝ) = 0 := congrFun (congrArg Subtype.val h) 0
    exact one_ne_zero e⟩⟩


variable [Fintype F] [DecidableEq F]

theorem components_dual (M : Map E F) :
    components M = finrank ℝ (LinearMap.ker (grad M.face).mulVecLin) := by
  let A := LinearMap.ker (grad M.src).mulVecLin
  let B := LinearMap.ker (grad M.face).mulVecLin
  have eu : A.map (lift M.src) = B.map (lift M.face) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he := (grad_ker _ _).mp hx
      obtain ⟨y,hy⟩ := descend M.face M.step M.face_onto M.face_cycle (x ∘ M.src) (fun d => by
        rw [Function.comp_apply,Function.comp_apply,M.step_src]; exact (he d).symm)
      exact ⟨y, (grad_ker _ _).mpr (fun d => by rw [hy,hy]; exact he d), funext hy⟩
    · rintro ⟨y,hy,rfl⟩
      have he := (grad_ker _ _).mp hy
      obtain ⟨x,hx⟩ := descend M.src (M.step ∘ rev) M.src_onto M.src_cycle
        (y ∘ M.face) (fun d => by
          simp only [Function.comp_apply, M.step_face]; exact (he d).symm)
      exact ⟨x, (grad_ker _ _).mpr (fun d => by rw [hx,hx]; exact he d), funext hx⟩
  have ea := (A.equivMapOfInjective (lift M.src) M.src_onto.injective_comp_right).finrank_eq
  have eb := (B.equivMapOfInjective (lift M.face) M.face_onto.injective_comp_right).finrank_eq
  rw [eu] at ea
  exact ea.trans eb.symm

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
theorem boundary_zero (M : Map E F) :
    LinearMap.range (grad M.face).mulVecLin ≤ LinearMap.ker (grad M.src)ᵀ.mulVecLin := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  ext v
  let f : Dart E → ℝ := fun d => (if M.src d = v then 1 else 0) * x (M.face d)
  have h : ∑ d, (f d - f (M.step d)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib] at h
  rw [Matrix.mulVecLin_apply]
  change (∑ i, (grad M.src)ᵀ v i * (grad M.face).mulVecLin x i) = 0
  refine Eq.trans (sum_congr rfl (fun e _ => ?_)) h
  rw [grad_apply]
  simp only [grad, Matrix.transpose_apply, Matrix.of_apply, f, M.step_src,
    M.step_face, rev, Bool.not_true, Bool.not_false]
  ring

theorem integrate_euler (M : Map E F) (eu : 21+Fintype.card F = Fintype.card E + 2 * components M)
    (x : E → ℝ) (hx : x ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin) : x ∈ LinearMap.range (grad M.face).mulVecLin := by
  have v : (grad M.src).rank + components M=21 := by
    simpa [Matrix.rank,components,finrank_pi,Label,Vertex] using (grad M.src).mulVecLin.finrank_range_add_finrank_ker
  have f : (grad M.face).rank + components M = Fintype.card F := by
    rw [components_dual M]
    simpa [Matrix.rank,finrank_pi] using (grad M.face).mulVecLin.finrank_range_add_finrank_ker
  have e : (grad M.src).rank + finrank ℝ (LinearMap.ker (grad M.src)ᵀ.mulVecLin) = Fintype.card E := by
    rw [← Matrix.rank_transpose (grad M.src)]
    simpa [Matrix.rank,finrank_pi] using (grad M.src)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have eq := Submodule.eq_of_le_of_finrank_eq (boundary_zero M) (show finrank ℝ (LinearMap.range (grad M.face).mulVecLin) = _ by change (grad M.face).rank = _; omega)
  exact eq.symm ▸ hx

section
variable {E F : Type} {Y : Label → Label → Prop} {M : Map E F}
def target (M : Map E F) (d : Dart E) := M.src (rev d)
def rotate (M : Map E F) (d : Dart E) := M.step (rev d)
@[simp] theorem rotate_src (M : Map E F) (d : Dart E) : M.src (rotate M d) = M.src d := by
  simp [rotate, M.step_src]

structure Embeds (Y : Label → Label → Prop) (M : Map E F) : Prop where
  simple : ∀ d e, M.src d = M.src e → M.src (rev d) = M.src (rev e) → d = e
  edges : ∀ i j, Y i j ↔ ∃ d, M.src d = i ∧ M.src (rev d) = j

theorem Embeds.adj (h : Embeds Y M) (d : Dart E) : Y (M.src d) (M.src (rev d)) := (h.edges _ _).mpr ⟨d,rfl,rfl⟩
theorem Embeds.reverse (h : Embeds Y M) {i j : Label} (he : Y i j) : Y j i := by
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp he
  simpa using h.adj (rev d)
def Embeds.pick (h : Embeds Y M) (i j : Label) (e : Y i j) :=
  Classical.choose ((h.edges i j).mp e)

theorem Embeds.pick_spec (h : Embeds Y M) (i j : Label) (e : Y i j) :
    M.src (h.pick i j e) = i ∧ target M (h.pick i j e) = j :=
  Classical.choose_spec ((h.edges i j).mp e)

theorem Embeds.pick_dart (h : Embeds Y M) (d : Dart E) (e : Y (M.src d) (target M d)) :
    h.pick _ _ e = d :=
  h.simple _ _ (h.pick_spec _ _ e).1 (h.pick_spec _ _ e).2

def Embeds.atlas (h : Embeds Y M) : Atlas where
  edge := Y
  turn i j := if e : Y i j then target M (M.step (h.pick i j e)) else i

theorem Embeds.recover (h : Embeds Y M) (d : Dart E) :
    h.atlas.turn (M.src d) (target M d) = target M (M.step d) := by
  simp only [atlas, dif_pos (show Y (M.src d) (target M d) from h.adj d),h.pick_dart]

theorem Embeds.arc (h : Embeds Y M) (d : Dart E) :
    h.atlas.Arc (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d))) := by
  rw [M.step_src (M.step d),M.step_src d]
  exact ⟨h.adj d,h.recover d⟩
theorem Embeds.local_cycle (h : Embeds Y M) : h.atlas.LocalCycle := by
  intro u P hp x hx px y hy
  obtain ⟨d,hd,tx⟩ := (h.edges _ _).mp (h.reverse hx)
  obtain ⟨e,he,ty⟩ := (h.edges _ _).mp (h.reverse hy)
  have hh : P (target M d) := by rw [target,tx]; exact px
  have hn (n : ℕ) : M.src ((rotate M)^[n] d) = u ∧ P (target M ((rotate M)^[n] d)) := by
    induction n with
    | zero => exact ⟨hd,hh⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(rotate_src M _).trans ih.1,?_⟩
      have e := h.recover (rev ((rotate M)^[n] d))
      have ax : h.atlas.edge (target M ((rotate M)^[n] d)) u := by
        rw [← ih.1]; exact h.reverse (h.adj _)
      have ha := hp _ ax ih.2
      simp only [target,rev_rev,ih.1] at e
      rw [target,rotate,← e]; exact ha
  obtain ⟨n,eq⟩ := M.src_cycle d e (hd.trans he.symm)
  rw [←ty,←eq]; exact (hn n).2

section
def directed (M : Map E F) (x u : Label) (d : Dart E) : ℝ :=
  (if M.src d = x ∧ target M d = u then 1 else 0) -
  (if M.src d = u ∧ target M d = x then 1 else 0)
def value (z : E → ℝ) (d : Dart E) : ℝ := if d.1 then -z d.2 else z d.2

variable [DecidableEq E]
def pulse (d : Dart E) (k : E) : ℝ := if k = d.2 then (if d.1 then -1 else 1) else 0

theorem pulse_val (h : Embeds Y M) (d e : Dart E) :
    value (pulse d) e = directed M (M.src d) (target M d) e := by
  have f : (M.src e = M.src d ∧ target M e = target M d) ↔ e = d :=
    ⟨fun p => h.simple e d p.1 p.2, fun eq => by rw [eq]; simp⟩
  have g : (M.src e = target M d ∧ target M e = M.src d) ↔ e = rev d :=
    ⟨fun p => h.simple e _ p.1 (by rw [rev_rev]; exact p.2),
      fun eq => by rw [eq]; simp [target]⟩
  rw [directed,if_congr f rfl rfl,if_congr g rfl rfl]
  rcases d with ⟨b,k⟩
  rcases e with ⟨c,l⟩
  cases b <;> cases c <;> simp [value,pulse,rev] <;> split <;> norm_num

variable [Fintype E]

theorem div_pulse (M : Map E F) (d : Dart E) (v : Label) :
    (grad M.src)ᵀ.mulVecLin (pulse d) v =
    (if M.src d = v then 1 else 0) - (if target M d = v then 1 else 0) := by
  rcases d with ⟨b,k⟩
  cases b <;> simp [pulse, target, rev, Matrix.vecMul, dotProduct,grad, ite_mul] <;> ring

end
variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
open Atlas

omit [Fintype F] [DecidableEq F] in
theorem Embeds.route (h : Embeds Y M) (L : Route) (fit : h.atlas.Fits L) :
    ∃ z : E → ℝ, (∀ v, (grad M.src)ᵀ.mulVecLin z v = flux L v) ∧
      ∀ d, value z d = wind L (M.src d) (target M d) := by
  induction L with
  | nil => exact ⟨0,by simp [flux],by simp [value,wind]⟩
  | cons ij L ih =>
    obtain ⟨z,hz,he⟩ := ih (fun e eh => fit e (List.mem_cons_of_mem _ eh))
    obtain ⟨d,hi,hj⟩ := (h.edges _ _).mp (fit ij List.mem_cons_self)
    have ej : target M d = ij.2 := hj
    refine ⟨pulse d + z,?_,?_⟩
    · intro v
      rw [map_add,Pi.add_apply,div_pulse,hz,hi,ej]
      simp [flux,hit]
    · intro k
      have e : value (pulse d + z) k = value (pulse d) k + value z k := by
        unfold value; split <;> simp [add_comm]
      rw [e, pulse_val h, hi,ej, he]
      simp [wind,mark,directed,hit,eq_comm,mul_ite,ite_and]
      split_ifs <;> simp_all

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem Embeds.read_face (h : Embeds Y M) (p : F → ℝ) :
    ∃ q : Label → Label → ℝ, ∀ d : Dart E, q (M.src d) (target M d) = p (M.face d) :=
  ⟨fun x u => if e : Y x u then p (M.face (h.pick x u e)) else 0,
   fun d => by simp only [dif_pos (show Y (M.src d) (target M d) from h.adj d),h.pick_dart]⟩

theorem Embeds.fill (h : Embeds Y M) (eu : 21+Fintype.card F = Fintype.card E + 2 * components M) : h.atlas.Fills := by
  intro L fit zero
  obtain ⟨z,hz,he⟩ := h.route L fit
  have hc : z ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin :=
    LinearMap.mem_ker.mpr (funext fun i => (hz i).trans (zero i))
  obtain ⟨p,hp⟩ := integrate_euler M eu z hc
  obtain ⟨q,hq⟩ := h.read_face p
  refine ⟨q,?_⟩
  intro x u xu
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp xu
  have revq : q (target M d) (M.src d) = p (M.face (rev d)) := by
    simpa only [target,rev_rev] using hq (rev d)
  have ht : q (target M d) (target M (M.step d)) = p (M.face d) := by
    rw [← M.step_face d,← hq, M.step_src]; rfl
  change q (M.src d) (target M d) = q (target M d) (h.atlas.turn (M.src d) (target M d)) ∧
    q (M.src d) (target M d) - q (target M d) (M.src d) = wind L (M.src d) (target M d)
  rw [h.recover,ht,hq,revq,← he,←hp]
  rcases d with ⟨b,k⟩
  cases b <;> simp only [value,rev,grad_apply,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> simp [neg_sub]

end

end T21.Hull27.Darts
