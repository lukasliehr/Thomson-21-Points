import T21.Harmonic
import T21.Minimizer

/-! # Four-point certificates: the theorem without the kernel

`Quad.master`: local inequalities on quadruples, roots and triples of points, together with one inequality in one variable for each
class of pairs, exclude all configurations in a box of products that are outside of the balls around the tables `c b`. The local
inequalities are proved by the kernel in `T21/Quad*.lean`; here they are hypotheses. A group `G` of relabellings that preserves the box
is used by summation over `G`. -/

noncomputable section
namespace T21.Quad
open Finset
open scoped RealInnerProductSpace

abbrev Sym := Equiv.Perm Label

/-- Windows for the products `⟪Y i, Y j⟫`, `i < j`, in millionths. -/
structure Box where
  l : ℕ → ℕ → ℤ
  h : ℕ → ℕ → ℤ

namespace Box
variable (B : Box)
def lo (i j : Label) : ℤ := B.l (min i.val j.val) (max i.val j.val)
def hi (i j : Label) : ℤ := B.h (min i.val j.val) (max i.val j.val)
def Mem (Y : Config) : Prop := (∀ i, ‖Y i‖ = 1) ∧ ∀ i j, i ≠ j →
  (B.lo i j : ℝ) ≤ 1000000 * ⟪Y i, Y j⟫ ∧ 1000000 * ⟪Y i, Y j⟫ ≤ (B.hi i j : ℝ)
/-- The product `t` in the variable of the window of the pair `i, j`, a number in `[-1, 1]`. -/
def loc (i j : Label) (t : ℝ) : ℝ := (2000000 * t - (B.lo i j + B.hi i j)) / (B.hi i j - B.lo i j)
def x (Y : Config) (i j : Label) : ℝ := B.loc i j ⟪Y i, Y j⟫

theorem lo_comm (i j : Label) : B.lo i j = B.lo j i := by simp only [lo, min_comm, max_comm]
theorem hi_comm (i j : Label) : B.hi i j = B.hi j i := by simp only [hi, min_comm, max_comm]
theorem x_comm (Y : Config) (i j : Label) : B.x Y i j = B.x Y j i := by
  simp only [x, loc, B.lo_comm i j, B.hi_comm i j, real_inner_comm]

theorem mem_of_lt {Y : Config} (h1 : ∀ i, ‖Y i‖ = 1) (h : ∀ i j : Label, i < j →
    (B.l i j : ℝ) ≤ 1000000 * ⟪Y i, Y j⟫ ∧ 1000000 * ⟪Y i, Y j⟫ ≤ (B.h i j : ℝ)) : B.Mem Y := by
  refine ⟨h1, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with e | e
  · have e' : i.val ≤ j.val := e.le
    simpa only [lo, hi, min_eq_left e', max_eq_right e'] using h i j e
  · have e' : j.val ≤ i.val := e.le
    have := h j i e
    rw [real_inner_comm] at this
    simpa only [lo, hi, min_eq_right e', max_eq_left e'] using this

/-- The box is preserved by a relabelling. -/
def Inv (p : Sym) : Prop := ∀ i j, i ≠ j → B.lo (p i) (p j) = B.lo i j ∧ B.hi (p i) (p j) = B.hi i j

variable {B}
theorem Inv.mem {p : Sym} (hp : B.Inv p) {Y : Config} (hY : B.Mem Y) : B.Mem fun i => Y (p i) :=
  ⟨fun i => hY.1 _, fun i j hij => by
    have := hY.2 (p i) (p j) (p.injective.ne hij)
    rwa [(hp i j hij).1, (hp i j hij).2] at this⟩
theorem Inv.x {p : Sym} (hp : B.Inv p) (Y : Config) {i j : Label} (hij : i ≠ j) :
    B.x (fun i => Y (p i)) i j = B.x Y (p i) (p j) := by
  simp only [Box.x, loc, (hp i j hij).1, (hp i j hij).2]
end Box

/-- Sum over the relabellings. -/
def tot (G : Finset Sym) (φ : Config → ℝ) (Y : Config) : ℝ := ∑ p ∈ G, φ fun i => Y (p i)

theorem tot_shift {G : Finset Sym} (hG : ∀ p ∈ G, ∀ q ∈ G, p * q ∈ G) {q : Sym} (hq : q ∈ G) (φ : Config → ℝ) (Y : Config) :
    tot G (fun Z => φ fun i => Z (q i)) Y = tot G φ Y := by
  have inj : Set.InjOn (fun p : Sym => p * q) (G : Set Sym) := fun a _ b _ h => mul_right_cancel h
  have im : G.image (fun p : Sym => p * q) = G := Finset.eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hG p hp q hq) (card_image_of_injOn inj).ge
  calc tot G (fun Z => φ fun i => Z (q i)) Y = ∑ p ∈ G, (fun r : Sym => φ fun i => Y (r i)) (p * q) := rfl
    _ = ∑ r ∈ G.image (fun p : Sym => p * q), φ (fun i => Y (r i)) :=
      (sum_image (f := fun r : Sym => φ fun i => Y (r i)) inj).symm
    _ = tot G φ Y := by rw [im]; rfl

theorem tot_mono {G : Finset Sym} {φ ψ : Config → ℝ} {Y : Config} (h : ∀ p ∈ G, φ (fun i => Y (p i)) ≤ ψ fun i => Y (p i)) :
    tot G φ Y ≤ tot G ψ Y := sum_le_sum h
theorem tot_add (G : Finset Sym) (φ ψ : Config → ℝ) (Y : Config) :
    tot G (fun Z => φ Z + ψ Z) Y = tot G φ Y + tot G ψ Y := sum_add_distrib
theorem tot_sum (G : Finset Sym) {κ : Type*} (s : Finset κ) (φ : κ → Config → ℝ) (Y : Config) :
    tot G (fun Z => ∑ a ∈ s, φ a Z) Y = ∑ a ∈ s, tot G (φ a) Y := sum_comm
theorem tot_const (G : Finset Sym) (c : ℝ) (Y : Config) : tot G (fun _ => c) Y = G.card * c := by simp [tot]

/-- The pairs `i < j`. -/
def E : Finset (Label × Label) := univ.filter fun e => e.1 < e.2

theorem pairs_eq (f : Label → Label → ℝ) : pairs f = ∑ e ∈ E, f e.1 e.2 := by
  rw [E, sum_filter, ← univ_product_univ, sum_product]; rfl

theorem mem_E {e : Label × Label} : e ∈ E ↔ e.1 < e.2 := by simp [E]

/-- Energy of a pair as a function of the product. -/
def en (t : ℝ) : ℝ := (Real.sqrt (2 - 2 * t))⁻¹

theorem en_inner {Y : Config} (h : ∀ i, ‖Y i‖ = 1) (i j : Label) : en ⟪Y i, Y j⟫ = ‖Y i - Y j‖⁻¹ := by
  have : 2 - 2 * ⟪Y i, Y j⟫ = ‖Y i - Y j‖ ^ 2 := by rw [inner_eq_chord h]; ring
  rw [en, this, Real.sqrt_sq (norm_nonneg _)]

/-- Squared distance of the products of `Y` from a table of 210 products. -/
def dev (c : Label → Label → ℝ) (Y : Config) : ℝ := ∑ e ∈ E, (⟪Y e.1, Y e.2⟫ - c e.1 e.2) ^ 2

/-- A pair `e` is the image of its representative `d` under a relabelling, in one of the two orders. -/
def Img (G : Finset Sym) (d e : Label × Label) : Prop :=
  ∃ q ∈ G, (q d.1 = e.1 ∧ q d.2 = e.2) ∨ (q d.1 = e.2 ∧ q d.2 = e.1)

/-- **Composition.** `M m` are the messages: functions of the three local variables of an ordered triple. `H1` is the sum of all valid
inequalities of quadruples, roots and zonal sums, in which the message `m` is on the triple `src m`; `H2` is the sum of the
inequalities of the triples, in which it is on the triple `tgt m`; `H3` is one inequality in one variable for each class of pairs. -/
theorem master {B : Box} {G : Finset Sym} (hne : G.Nonempty) (hmul : ∀ p ∈ G, ∀ q ∈ G, p * q ∈ G) (hinv : ∀ p ∈ G, B.Inv p)
    {κ : Type*} [Fintype κ] (M : κ → ℝ → ℝ → ℝ → ℝ) (src tgt : κ → Fin 3 → Label)
    (hinj : ∀ m, Function.Injective (tgt m)) (hw : ∀ m, ∃ p ∈ G, ∀ a, src m a = p (tgt m a))
    (k1 k2 : Label × Label → ℝ → ℝ) (ε1 ε2 : ℝ)
    (H1 : ∀ Y, B.Mem Y → 0 ≤ ε1 + ∑ m, M m (B.x Y (src m 0) (src m 1)) (B.x Y (src m 0) (src m 2)) (B.x Y (src m 1) (src m 2))
      + ∑ e ∈ E, k1 e (B.x Y e.1 e.2))
    (H2 : ∀ Y, B.Mem Y → ∑ m, M m (B.x Y (tgt m 0) (tgt m 1)) (B.x Y (tgt m 0) (tgt m 2)) (B.x Y (tgt m 1) (tgt m 2))
      ≤ ε2 + ∑ e ∈ E, k2 e (B.x Y e.1 e.2))
    (rep : Label × Label → Label × Label) (R : Finset (Label × Label)) (hR : ∀ d ∈ R, d.1 ≠ d.2)
    (hrep : ∀ e ∈ E, rep e ∈ R ∧ Img G (rep e) e)
    {β : Type*} [Fintype β] (lam r2 : β → ℝ) (hlam : ∀ b, 0 ≤ lam b) (c : β → Label → Label → ℝ) (low : Label × Label → ℝ)
    (H3 : ∀ d ∈ R, ∀ t : ℝ, (B.lo d.1 d.2 : ℝ) ≤ 1000000 * t → 1000000 * t ≤ (B.hi d.1 d.2 : ℝ) →
      low d ≤ ∑ e ∈ E with rep e = d, (en t - ∑ b, lam b * (t - c b e.1 e.2) ^ 2 - (k1 e (B.loc d.1 d.2 t) + k2 e (B.loc d.1 d.2 t))))
    (hU : U < ∑ d ∈ R, low d + ∑ b, lam b * r2 b - (ε1 + ε2))
    {Y : Config} (hY : B.Mem Y) (hE : energy Y ≤ U) :
    ∃ b, ∃ p ∈ G, dev (c b) (fun i => Y (p i)) < r2 b := by
  by_contra hcon
  push Not at hcon
  have hZ : ∀ p ∈ G, B.Mem fun i => Y (p i) := fun p hp => (hinv p hp).mem hY
  have hcard : (0 : ℝ) < G.card := by exact_mod_cast hne.card_pos
  -- the messages cancel
  have s1 := tot_mono (G := G) (φ := fun _ => 0) (ψ := fun Y => ε1 + ∑ m, M m (B.x Y (src m 0) (src m 1)) (B.x Y (src m 0) (src m 2))
      (B.x Y (src m 1) (src m 2)) + ∑ e ∈ E, k1 e (B.x Y e.1 e.2)) (Y := Y) fun p hp => H1 _ (hZ p hp)
  have s2 := tot_mono (G := G) (φ := fun Y => ∑ m, M m (B.x Y (tgt m 0) (tgt m 1)) (B.x Y (tgt m 0) (tgt m 2)) (B.x Y (tgt m 1) (tgt m 2)))
      (ψ := fun Y => ε2 + ∑ e ∈ E, k2 e (B.x Y e.1 e.2)) (Y := Y) fun p hp => H2 _ (hZ p hp)
  have s3 : ∀ m, tot G (fun Y => M m (B.x Y (src m 0) (src m 1)) (B.x Y (src m 0) (src m 2)) (B.x Y (src m 1) (src m 2))) Y
      = tot G (fun Y => M m (B.x Y (tgt m 0) (tgt m 1)) (B.x Y (tgt m 0) (tgt m 2)) (B.x Y (tgt m 1) (tgt m 2))) Y := by
    intro m
    obtain ⟨q, hq, e⟩ := hw m
    symm
    rw [← tot_shift hmul hq]
    refine sum_congr rfl fun p _ => ?_
    simp only [e]
    rw [← (hinv q hq).x _ ((hinj m).ne (by decide : (0 : Fin 3) ≠ 1)), ← (hinv q hq).x _ ((hinj m).ne (by decide : (0 : Fin 3) ≠ 2)),
      ← (hinv q hq).x _ ((hinj m).ne (by decide : (1 : Fin 3) ≠ 2))]
  simp only [tot_add, tot_sum, tot_const, mul_zero] at s1 s2
  rw [sum_congr rfl fun m _ => s3 m] at s1
  -- the pairs
  let g : Label × Label → Config → ℝ := fun e Z => en ⟪Z e.1, Z e.2⟫ - ∑ b, lam b * (⟪Z e.1, Z e.2⟫ - c b e.1 e.2) ^ 2
    - (k1 e (B.x Z e.1 e.2) + k2 e (B.x Z e.1 e.2))
  let h : Label × Label → Config → ℝ := fun e Z => en ⟪Z (rep e).1, Z (rep e).2⟫
    - ∑ b, lam b * (⟪Z (rep e).1, Z (rep e).2⟫ - c b e.1 e.2) ^ 2
    - (k1 e (B.x Z (rep e).1 (rep e).2) + k2 e (B.x Z (rep e).1 (rep e).2))
  have s4 : ∀ e ∈ E, tot G (g e) Y = tot G (h e) Y := by
    intro e he
    obtain ⟨hr, q, hq, hh⟩ := hrep e he
    rw [← tot_shift hmul hq (h e)]
    refine sum_congr rfl fun p _ => ?_
    have hx := (hinv q hq).x (fun i => Y (p i)) (hR _ hr)
    rcases hh with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [g, h, hx, a, b]
    · simp only [g, h, hx, a, b, B.x_comm _ e.2 e.1, real_inner_comm (Y (p e.1))]
  have s5 : ∀ p ∈ G, ∑ d ∈ R, low d ≤ ∑ e ∈ E, h e fun i => Y (p i) := by
    intro p hp
    rw [← sum_fiberwise_of_maps_to fun e he => (hrep e he).1]
    refine sum_le_sum fun d hd => ?_
    have hb := (hZ p hp).2 d.1 d.2 (hR d hd)
    refine (H3 d hd _ hb.1 hb.2).trans_eq (sum_congr rfl fun e he => ?_)
    rw [(mem_filter.1 he).2.symm]; rfl
  have s6 := tot_mono (G := G) (φ := fun _ => ∑ d ∈ R, low d) (ψ := fun Z => ∑ e ∈ E, h e Z) (Y := Y) s5
  rw [tot_const, tot_sum, ← sum_congr rfl s4, ← tot_sum] at s6
  have s7 : ∀ p ∈ G, (∑ e ∈ E, g e fun i => Y (p i)) ≤ U - ∑ b, lam b * r2 b
      - (∑ e ∈ E, k1 e (B.x (fun i => Y (p i)) e.1 e.2) + ∑ e ∈ E, k2 e (B.x (fun i => Y (p i)) e.1 e.2)) := by
    intro p hp
    have e1 : ∑ e ∈ E, en ⟪Y (p e.1), Y (p e.2)⟫ = energy Y := by
      rw [← show energy (Y ∘ p) = energy Y from energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, p, fun _ => rfl⟩, energy_eq_pairs, pairs_eq]
      exact sum_congr rfl fun e _ => en_inner hY.1 _ _
    have e2 : ∑ b, lam b * r2 b ≤ ∑ e ∈ E, ∑ b, lam b * (⟪Y (p e.1), Y (p e.2)⟫ - c b e.1 e.2) ^ 2 := by
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcon b p hp) (hlam b)
    simp only [g, sum_sub_distrib, sum_add_distrib]
    linarith
  have s8 := tot_mono (G := G) (φ := fun Z => ∑ e ∈ E, g e Z)
    (ψ := fun Z => U - ∑ b, lam b * r2 b - (∑ e ∈ E, k1 e (B.x Z e.1 e.2) + ∑ e ∈ E, k2 e (B.x Z e.1 e.2))) (Y := Y) s7
  have s9 : tot G (fun Z => U - ∑ b, lam b * r2 b - (∑ e ∈ E, k1 e (B.x Z e.1 e.2) + ∑ e ∈ E, k2 e (B.x Z e.1 e.2))) Y
      = G.card * (U - ∑ b, lam b * r2 b) - (∑ e ∈ E, tot G (fun Z => k1 e (B.x Z e.1 e.2)) Y
        + ∑ e ∈ E, tot G (fun Z => k2 e (B.x Z e.1 e.2)) Y) := by
    rw [← tot_sum, ← tot_sum, ← tot_add, ← tot_const G _ Y]
    exact sum_sub_distrib ..
  have := mul_lt_mul_of_pos_left hU hcard
  rw [s9] at s8
  nlinarith [s1, s2, s6, s8]

end T21.Quad
