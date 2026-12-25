import T21.ClassLeaf
import T21.ClassSum

/-! # The star check on a triangulation -/
noncomputable section
namespace T21.Cls
open Finset T21.Hull27
open scoped Classical

variable {T : Atlas} {v u : Label}

/-- degree minus four -/
def dc (T : Atlas) (v : Label) : ℕ := (T.nbr v).card - 4
/-- the word of `v`, read from `u` on -/
def wd (T : Atlas) (v u : Label) (i : ℕ) : ℕ := dc T (T.ringAt v u i)
/-- the four degrees around the corner of `v` between `x` and the next neighbour -/
def win (T : Atlas) (v x : Label) : ℕ := dc T (T.turn v x) + 4 * dc T x + 16 * dc T (T.turn x v) + 64 * dc T (T.turn (T.turn x v) v)

theorem ring_mod (r : T.Regular) (e : T.edge v u) (i : ℕ) : T.ringAt v u (i % (T.nbr v).card) = T.ringAt v u i := by
  conv_rhs => rw [← Nat.mod_add_div i (T.nbr v).card]
  induction i / (T.nbr v).card with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, T.ringAt_add_card r e, ih]

theorem nbr_pos (r : T.Regular) (v : Label) : 4 ≤ (T.nbr v).card := r.degree v

theorem ring_back (r : T.Regular) (pure : T.Pure) (e : T.edge v u) (i : ℕ) :
    T.turn v (T.ringAt v u (i + 1)) = T.ringAt v u i := by
  have ev := (Atlas.ringAt_edge r e i)
  obtain ⟨k, f⟩ := pure _ _ (r.rev ev)
  rw [Atlas.ringAt_succ, f.a.next]
  exact f.b.next

theorem win_ring (r : T.Regular) (pure : T.Pure) (e : T.edge v u) (i : ℕ) :
    num (fun j => ext (wd T v u) (T.nbr v).card (i + j)) 4 = win T v (T.ringAt v u i) := by
  have h4 := nbr_pos r v
  have w (j : ℕ) : ext (wd T v u) (T.nbr v).card j = wd T v u (j + (T.nbr v).card - 1) := congrArg (dc T) (ring_mod r e _)
  have p (j : ℕ) : wd T v u (j + (T.nbr v).card) = wd T v u j := congrArg (dc T) (Atlas.ringAt_add_card r e _)
  simp only [num, sum_range_succ, sum_range_zero, w]
  rw [show i + 0 + (T.nbr v).card - 1 = i + (T.nbr v).card - 1 by omega, show i + 1 + (T.nbr v).card - 1 = i + (T.nbr v).card by omega,
    show i + 2 + (T.nbr v).card - 1 = i + 1 + (T.nbr v).card by omega, show i + 3 + (T.nbr v).card - 1 = i + 1 + 1 + (T.nbr v).card by omega, p, p, p]
  have b : wd T v u (i + (T.nbr v).card - 1) = dc T (T.turn v (T.ringAt v u i)) := by
    have := ring_back r pure e (i + (T.nbr v).card - 1)
    rw [show i + (T.nbr v).card - 1 + 1 = i + (T.nbr v).card by omega, Atlas.ringAt_add_card r e] at this
    rw [this]; rfl
  rw [b]; simp only [wd, win, Atlas.ringAt_succ]; ring

theorem rot_num {c : ℕ → ℕ} {h : ℕ} (h1 : 1 ≤ h) (hc : ∀ i < h, c i < 4) (p : c h = c 0) : rot h (num c h) = num (fun i => c (i + 1)) h := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have a : num c (g + 1) >>> 2 = num (fun i => c (i + 1)) g := by
    have := num_shift (c := c) (a := 1) (b := g) fun i hi => hc i (by omega)
    rw [add_comm] at this; simpa [add_comm] using this
  have b : num c (g + 1) &&& 3 = c 0 := by
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, num_succ']
    have := hc 0 (by omega); omega
  show num c (g + 1) >>> 2 + (num c (g + 1) &&& 3) <<< (2 * (g + 1 - 1)) = _
  rw [a, b, num_succ, p, Nat.shiftLeft_eq, Nat.add_sub_cancel, pow_mul]; norm_num

/-- label of a vertex: `Lb h` is the table of the degree `h` -/
def lb (T : Atlas) (Lb : ℕ → ℕ) (v : Label) : ℕ :=
  if h : ∃ u, T.edge v u then tb (Lb (T.nbr v).card) 8 255 (num (wd T v h.choose) (T.nbr v).card) else 0

/-- All stars of `T` pass. -/
def Stars (T : Atlas) (D : CT) (Lb : ℕ → ℕ) (B V : ℕ → ℕ) (w : ℕ) : Prop :=
  ∀ v u, T.edge v u → Leaf D (Lb (T.nbr v).card) (B (T.nbr v).card) (V (T.nbr v).card) w (T.nbr v).card (wd T v u)

variable {D : CT} {Lb B V : ℕ → ℕ} {w : ℕ}

theorem lb_eq (r : T.Regular) (small : ∀ x, dc T x < 4) (S : Stars T D Lb B V w) (e : T.edge v u) :
    lb T Lb v = tb (Lb (T.nbr v).card) 8 255 (num (wd T v u) (T.nbr v).card) := by
  have ex : ∃ u, T.edge v u := ⟨u, e⟩
  have h4 := nbr_pos r v
  have step (x : Label) (ex : T.edge v x) (i : ℕ) : tb (Lb (T.nbr v).card) 8 255 (num (wd T v (T.ringAt v x i)) (T.nbr v).card) =
      tb (Lb (T.nbr v).card) 8 255 (num (wd T v x) (T.nbr v).card) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ei := Atlas.ringAt_edge r ex i
      have q := (S v _ ei).rot
      rw [rot_num (c := wd T v (T.ringAt v x i)) (by omega) (fun _ _ => small _) (congrArg (dc T) (by simpa using Atlas.ringAt_add_card r ei 0))] at q
      rw [← ih, q]
      congr 2; funext j
      show dc T (T.ringAt v (T.ringAt v x (i + 1)) j) = dc T (T.ringAt v (T.ringAt v x i) (j + 1))
      rw [Atlas.ringAt_succ]; rfl
  rw [lb, dif_pos ex]
  obtain ⟨i, hi⟩ := Atlas.ringAt_all r ex.choose_spec e
  rw [← step _ ex.choose_spec i, hi]

theorem sum_ring_nat (r : T.Regular) (e : T.edge v u) (F : Label → ℕ) :
    ∑ x ∈ T.nbr v, F x = ∑ i ∈ range (T.nbr v).card, F (T.ringAt v u i) := by
  conv_lhs => rw [← Atlas.ringAt_image r e]
  exact sum_image (Atlas.ringAt_injOn r e)

/-- the corner value of `v` between `x` and the next neighbour, `y`: long edges -/
def cval (T : Atlas) (D : CT) (Lb : ℕ → ℕ) (y : Label → Label → Bool) (v x : Label) : ℕ :=
  cv D.M (win T v x + 256 * lb T Lb v) (y v x) (y v (T.turn x v))

theorem star_le (r : T.Regular) (pure : T.Pure) (small : ∀ x, dc T x < 4) (S : Stars T D Lb B V w) (y : Label → Label → Bool) (e : T.edge v u) :
    tb (B (T.nbr v).card) 32 4294967295 (lb T Lb v) + w * tb (V (T.nbr v).card) 16 65535 (num (wd T v u) (T.nbr v).card) ≤ ∑ x ∈ T.nbr v, cval T D Lb y v x := by
  have h := (S v u e).sum (fun i => y v (T.ringAt v u i)) (congrArg (y v) (by simpa using Atlas.ringAt_add_card r e 0))
  rw [← lb_eq r small S e] at h
  refine h.trans_eq ?_
  rw [sum_ring_nat r e]
  exact sum_congr rfl fun i _ => by rw [win_ring r pure e, cval, Atlas.ringAt_succ]

theorem win_used (r : T.Regular) (pure : T.Pure) (small : ∀ x, dc T x < 4) (S : Stars T D Lb B V w) {x : Label} (e : T.edge v x) :
    bit D.A (win T v x + 256 * lb T Lb v) = true := by
  have h := (S v x e).bit 0 (by have := nbr_pos r v; omega)
  rwa [← lb_eq r small S e, win_ring r pure e] at h

end T21.Cls
