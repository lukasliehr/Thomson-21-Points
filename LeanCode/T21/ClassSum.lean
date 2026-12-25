import T21.HullDartEncoding
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Stars of the triangulation as cyclic lists, and face terms as vertex terms -/

namespace T21.Hull27.Atlas
open Finset
open scoped Classical
noncomputable section

/-- The neighbours of `v` from `u` on, in the order of `turn`. -/
def ringAt (T : Atlas) (v u : Label) (i : ℕ) : Label := (fun x => T.turn x v)^[i] u
/-- The degrees of the neighbours of `v`, read from `u` on. -/
def word (T : Atlas) (v u : Label) : List ℕ := (List.range (T.nbr v).card).map fun i => (T.nbr (T.ringAt v u i)).card

variable {T : Atlas} {v u : Label}

@[simp] theorem ringAt_zero : T.ringAt v u 0 = u := rfl
theorem ringAt_succ (i : ℕ) : T.ringAt v u (i + 1) = T.turn (T.ringAt v u i) v := Function.iterate_succ_apply' _ _ _

theorem ringAt_edge (r : T.Regular) (e : T.edge v u) (i : ℕ) : T.edge v (T.ringAt v u i) := by
  induction i with
  | zero => exact e
  | succ i ih => rw [ringAt_succ]; exact r.post (r.rev ih)

theorem ringAt_all (r : T.Regular) (e : T.edge v u) {x : Label} (h : T.edge v x) : ∃ i, T.ringAt v u i = x :=
  r.cycle v (fun x => ∃ i, T.ringAt v u i = x) (by rintro x - ⟨i, rfl⟩; exact ⟨i + 1, ringAt_succ i⟩) u (r.rev e) ⟨0, rfl⟩ x (r.rev h)

/-- The cycle around `v` has as many places as `v` has neighbours. -/
theorem ring_period (r : T.Regular) (e : T.edge v u) :
    Function.minimalPeriod (fun x => T.turn x v) u = (T.nbr v).card := by
  set f := fun x => T.turn x v with hf
  have maps : ∀ x ∈ T.nbr v, f x ∈ T.nbr v := fun x hx => mem_nbr.mpr (r.post (r.rev (mem_nbr.mp hx)))
  have inj : ∀ x ∈ T.nbr v, ∀ y ∈ T.nbr v, f x = f y → x = y := fun x hx y hy h =>
    r.inj (r.rev (mem_nbr.mp hx)) (r.rev (mem_nbr.mp hy)) h
  -- `u` returns
  have per : u ∈ Function.periodicPts f := by
    obtain ⟨i, j, ij, h⟩ : ∃ i j, i < j ∧ f^[i] u = f^[j] u := by
      by_contra! bad
      have : Function.Injective fun i : ℕ => f^[i] u := by
        intro i j h
        rcases lt_trichotomy i j with l | l | l
        · exact absurd h (bad i j l)
        · exact l
        · exact absurd h.symm (bad j i l)
      exact not_injective_infinite_finite _ this
    have back : ∀ i j, i < j → f^[i] u = f^[j] u → ∃ n, 0 < n ∧ f^[n] u = u := by
      intro i
      induction i with
      | zero => intro j h e; exact ⟨j, h, e.symm⟩
      | succ i ih =>
        intro j h e'
        obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e'
        exact ih j (by omega) (inj _ (mem_nbr.mpr (ringAt_edge r e i)) _ (mem_nbr.mpr (ringAt_edge r e j)) e')
    obtain ⟨n, n0, hn⟩ := back i j ij h
    exact Function.mk_mem_periodicPts n0 hn
  have pos := Function.minimalPeriod_pos_of_mem_periodicPts per
  have im : (range (Function.minimalPeriod f u)).image (fun i => f^[i] u) = T.nbr v := by
    ext x; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩; exact mem_nbr.mpr (ringAt_edge r e i)
    · intro hx
      obtain ⟨i, hi⟩ := ringAt_all r e (mem_nbr.mp hx)
      exact ⟨i % Function.minimalPeriod f u, Nat.mod_lt _ pos, by rw [Function.iterate_mod_minimalPeriod_eq]; exact hi⟩
  rw [← im, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) h

theorem ringAt_add_card (r : T.Regular) (e : T.edge v u) (i : ℕ) : T.ringAt v u (i + (T.nbr v).card) = T.ringAt v u i := by
  rw [← ring_period r e]; exact Function.iterate_add_minimalPeriod_eq

theorem ringAt_injOn (r : T.Regular) (e : T.edge v u) : Set.InjOn (T.ringAt v u) (range (T.nbr v).card) := by
  rw [← ring_period r e]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) h

theorem ringAt_image (r : T.Regular) (e : T.edge v u) : (range (T.nbr v).card).image (T.ringAt v u) = T.nbr v := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact mem_nbr.mpr (ringAt_edge r e i)
  · rw [card_image_of_injOn (ringAt_injOn r e), card_range]

/-- A sum over the neighbours is a sum along the cycle. -/
theorem sum_ring (r : T.Regular) (e : T.edge v u) (F : Label → ℝ) :
    ∑ x ∈ T.nbr v, F x = ∑ i ∈ range (T.nbr v).card, F (T.ringAt v u i) := by
  conv_lhs => rw [← ringAt_image r e]
  exact sum_image (ringAt_injOn r e)

/-- Terms of the corners, summed over the faces and over the stars. The corner of the face `x y (turn x y)` at `y` lies
between the neighbours `x` and `turn x y` of `y`. -/
theorem regroup (r : T.Regular) (pure : T.Pure) (W : Label → Label → ℝ) :
    ∃ m : Finset Label → ℝ,
      (∀ x y, T.edge x y → m {x, y, T.turn x y} = W y x + W (T.turn x y) y + W x (T.turn x y)) ∧
      ∑ t ∈ T.surface, m t = ∑ v, ∑ x ∈ T.nbr v, W v x := by
  refine ⟨fun t => ∑ e ∈ univ.filter fun e : Ends T => T.tile e = t, W e.val.2 e.val.1, fun x y h => ?_, ?_⟩
  · let e : Ends T := ⟨(x, y), h⟩
    have fib : (univ.filter fun f : Ends T => T.tile f = {x, y, T.turn x y}) = {e, r.advance e, r.advance (r.advance e)} := by
      ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hf; exact r.tile_fiber pure e f hf.symm
      · rintro (rfl | rfl | rfl)
        · rfl
        · exact r.advances_face pure e
        · exact (r.advances_face pure _).trans (r.advances_face pure e)
    obtain ⟨n1, n2, n3⟩ := r.triangle_vertices pure e
    have s1 : (r.advance e).val.1 = y := rfl
    have s2 : (r.advance (r.advance e)).val.1 = T.turn x y := rfl
    have a1 : (r.advance e).val.2 = T.turn x y := rfl
    have a2 : (r.advance (r.advance e)).val.2 = x := (r.corner pure e).b.next
    have d1 : e ≠ r.advance e := fun h => n1 (congrArg (·.val.1) h)
    have d2 : e ≠ r.advance (r.advance e) := fun h => n3 (congrArg (·.val.1) h).symm
    have d3 : r.advance e ≠ r.advance (r.advance e) := fun h => n2 (congrArg (·.val.1) h)
    show ∑ f ∈ _, _ = _
    rw [fib, sum_insert (by simp [d1, d2]), sum_insert (by simp [d3]), sum_singleton, s1, s2, a1, a2]
    show W y x + _ = _
    ring
  · have maps : ∀ e ∈ (univ : Finset (Ends T)), T.tile e ∈ T.surface := fun e _ => mem_image_of_mem _ (mem_univ _)
    rw [sum_fiberwise_of_maps_to maps fun e : Ends T => W e.val.2 e.val.1]
    have s : ∑ p ∈ univ.filter (fun p : Label × Label => T.edge p.1 p.2), W p.2 p.1 = ∑ e : Ends T, W e.val.2 e.val.1 :=
      sum_subtype _ (by simp) fun p : Label × Label => W p.2 p.1
    rw [← s, sum_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [nbr, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : T.edge x v
    · rw [if_pos h, if_pos (r.rev h)]
    · rw [if_neg h, if_neg fun g => h (r.rev g)]

end
end T21.Hull27.Atlas
