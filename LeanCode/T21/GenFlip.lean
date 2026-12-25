import T21.GenRun
import T21.ClassSum

/-! # The mirror image of a triangulation, and turning the word of a star -/

noncomputable section
open Finset
open scoped Classical
namespace T21.Gen
open Hull27 Hull27.Atlas

variable {T : Atlas} {s : Label → ℕ} {C : Cls} {u v x y : Label} {n : ℕ}

/-- The mirror image -/
def flip (T : Atlas) : Atlas := ⟨T.edge, fun x y => T.turn y x⟩

theorem flip_flip (T : Atlas) : flip (flip T) = T := rfl
theorem deg_flip (T : Atlas) (v : Label) : deg (flip T) v = deg T v := rfl
theorem num_flip (T : Atlas) (h : ℕ) : num (flip T) h = num T h := rfl

theorem tri_flip (r : T.Regular) (t : T.Tri u x y) : (flip T).Tri x u y :=
  ⟨⟨r.rev t.a.edge, t.a.next⟩, ⟨r.rev t.c.edge, t.c.next⟩, ⟨r.rev t.b.edge, t.b.next⟩⟩

theorem flip_pure (r : T.Regular) (p : T.Pure) : (flip T).Pure := fun _ _ e =>
  let ⟨y, t⟩ := p _ _ (r.rev e)
  ⟨y, tri_flip r t⟩

theorem flip_regular (r : T.Regular) (p : T.Pure) : (flip T).Regular where
  rev := r.rev
  ne := r.ne
  degree := r.degree
  cycle := by
    intro u P h x hx px y hy
    by_contra k
    refine r.cycle u (fun z => ¬P z) (fun z hz nz pz => nz ?_) y hy k x hx px
    obtain ⟨w, t⟩ := p _ _ hz
    rw [t.a.next] at pz
    have := h w (r.rev t.b.edge) pz
    rwa [show (flip T).turn w u = z from t.b.next] at this
  short := fun x u e => Or.inl (flip_pure r p x u e)
  clique := by
    intro x u y h1 h2 h3
    rcases r.clique u x y (r.rev h1) (r.rev h3) (r.rev h2) with t | t
    · exact Or.inl (tri_flip r t)
    · exact Or.inr (tri_flip r t.rot.rot)

theorem flip_sphere (h : T.Sphere) (p : T.Pure) : (flip T).Sphere where
  toRegular := flip_regular h.toRegular p
  fill := by
    intro L fit fl
    obtain ⟨q, hq⟩ := h.fill L fit fl
    refine ⟨fun a b => -q b a, fun a b e => ?_⟩
    obtain ⟨z, t⟩ := p _ _ (h.rev e)
    have h1 := (hq _ _ t.a.edge).1
    have h2 := (hq _ _ t.b.edge).1
    rw [t.a.next] at h1; rw [t.b.next] at h2
    refine ⟨?_, ?_⟩
    · show -q b a = -q (T.turn b a) b
      rw [t.a.next, h1, h2]
    · have := (hq _ _ e).2
      show -q b a - -q a b = _
      linarith

theorem Ctx.flip (X : Ctx T s C) : Ctx (flip T) s C where
  ht := flip_sphere X.ht X.pure
  pure := flip_pure X.ht.toRegular X.pure
  conn := X.conn
  reg := X.reg
  sum := X.sum

/-! ## Words -/

theorem letters_ring (T : Atlas) (v : Label) : ∀ n u, letters T v n u = (List.range n).map fun i => deg T (T.ringAt v u i)
  | 0, _ => rfl
  | n + 1, u => by
    rw [letters, letters_ring T v n, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ rfl (List.map_congr_left fun i _ => ?_)
    show deg T ((fun x => T.turn x v)^[i] (T.turn u v)) = deg T ((fun x => T.turn x v)^[i + 1] u)
    rw [Function.iterate_succ_apply]

/-- My word is the word of `ClassSum`. -/
theorem letters_word {T : Atlas} (cap : Cap T) (v u : Label) : letters T v (deg T v) u = T.word v u := by
  rw [letters_ring, Atlas.word, cap.deg v]; exact List.map_congr_left fun i _ => cap.deg _

theorem ringAt_add (T : Atlas) (v u : Label) (i j : ℕ) : T.ringAt v (T.ringAt v u i) j = T.ringAt v u (j + i) := by
  unfold Atlas.ringAt; rw [Function.iterate_add_apply]

theorem word_rotate (r : T.Regular) (e : T.edge v u) (k : ℕ) : T.word v (T.ringAt v u k) = (T.word v u).rotate k := by
  refine List.ext_getElem (by simp [Atlas.word]) fun i h1 h2 => ?_
  have h3 : i < (T.nbr v).card := by simpa [Atlas.word] using h1
  rw [List.getElem_rotate]
  simp only [Atlas.word, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [ringAt_add]
  have per : ∀ m j, T.ringAt v u (j + (T.nbr v).card * m) = T.ringAt v u j := by
    intro m; induction m with
    | zero => intro j; rfl
    | succ m ih => intro j; rw [Nat.mul_succ, ← add_assoc, ringAt_add_card r e, ih]
  conv_lhs => rw [← Nat.mod_add_div (i + k) (T.nbr v).card, per]

theorem ring_flip (p : T.Pure) (r : T.Regular) (e : T.edge v u) : ∀ i, i ≤ n → (flip T).ringAt v (T.ringAt v u n) i = T.ringAt v u (n - i)
  | 0, _ => rfl
  | i + 1, h => by
    rw [Atlas.ringAt_succ, ring_flip p r e i (by omega)]
    obtain ⟨z, t⟩ := p _ _ (r.rev (ringAt_edge r e (n - (i + 1))))
    have : T.ringAt v u (n - i) = z := by
      rw [show n - i = n - (i + 1) + 1 by omega, Atlas.ringAt_succ, t.a.next]
    rw [this]; exact t.b.next

theorem word_flip (p : T.Pure) (r : T.Regular) (e : T.edge v u) : (flip T).word v u = (T.word v (T.turn u v)).reverse := by
  have h4 := r.degree v
  refine List.ext_getElem (by simp [Atlas.word]; rfl) fun i h1 h2 => ?_
  have h3 : i < (T.nbr v).card := by
    have := h1; simp only [Atlas.word, List.length_map, List.length_range] at this; exact this
  rw [List.getElem_reverse]
  simp only [Atlas.word, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  have u' : u = T.ringAt v u (T.nbr v).card := by
    have := ringAt_add_card r e 0; rw [zero_add] at this; exact this.symm
  have s1 : T.turn u v = T.ringAt v u 1 := rfl
  rw [s1, ringAt_add]
  conv_lhs => rw [u']
  rw [ring_flip p r e i h3.le]
  show ((T.nbr _).card) = _
  congr 3
  omega

/-- The slacks of the lead's certificate: both directions of every star. -/
structure Both (T : Atlas) (s : Label → ℕ) (f : ℕ → List ℕ → ℕ) : Prop where
  fw : ∀ v u, T.edge v u → f (T.nbr v).card (T.word v u) ≤ s v
  bw : ∀ v u, T.edge v u → f (T.nbr v).card (T.word v u).reverse ≤ s v

theorem Both.flip {f} (X : Ctx T s C) (B : Both T s f) : Both (flip T) s f where
  fw := fun v u e => by
    rw [word_flip X.pure X.ht.toRegular e]
    exact B.bw v _ (X.ht.toRegular.post (X.ht.rev e))
  bw := fun v u e => by
    rw [word_flip X.pure X.ht.toRegular e, List.reverse_reverse]
    exact B.fw v _ (X.ht.toRegular.post (X.ht.rev e))

end T21.Gen
