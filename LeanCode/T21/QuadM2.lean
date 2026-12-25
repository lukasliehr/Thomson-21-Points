import T21.QuadA

/-! # Four-point certificates: composition with lists of unary terms -/
noncomputable section
namespace T21.Quad
open Finset
open scoped RealInnerProductSpace

theorem tot_list (G : Finset Sym) {α : Type*} (φ : α → Config → ℝ) (Y : Config) : ∀ l : List α, tot G (fun Z => (l.map fun a => φ a Z).sum) Y = (l.map fun a => tot G (φ a) Y).sum
  | [] => by simp [tot]
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [← tot_list G φ Y l]; exact tot_add G (φ a) (fun Z => (l.map fun a => φ a Z).sum) Y

/-- **Composition, second form.** `A1`, `A2`: what remains of the inequalities besides the messages. The unary terms (functions of one product) are collected in classes
`c`; a class has a representative pair `d c` and a list `W c` of terms on images of this pair. -/
theorem master2 {B : Box} {G : Finset Sym} (hne : G.Nonempty) (hmul : ∀ p ∈ G, ∀ q ∈ G, p * q ∈ G) (hinv : ∀ p ∈ G, B.Inv p)
    {κ : Type*} [Fintype κ] (M : κ → ℝ → ℝ → ℝ → ℝ) (src tgt : κ → Fin 3 → Label)
    (hinj : ∀ m, Function.Injective (tgt m)) (hw : ∀ m, ∃ p ∈ G, ∀ a, src m a = p (tgt m a))
    (A1 A2 : Config → ℝ) (ε1 ε2 : ℝ)
    (H1 : ∀ Y, B.Mem Y → 0 ≤ ε1 + ∑ m, M m (B.x Y (src m 0) (src m 1)) (B.x Y (src m 0) (src m 2)) (B.x Y (src m 1) (src m 2)) + A1 Y)
    (H2 : ∀ Y, B.Mem Y → ∑ m, M m (B.x Y (tgt m 0) (tgt m 1)) (B.x Y (tgt m 0) (tgt m 2)) (B.x Y (tgt m 1) (tgt m 2)) ≤ ε2 + A2 Y)
    {γ : Type*} (Cs : List γ) (d : γ → Label × Label) (W : γ → List ((Label × Label) × (ℝ → ℝ))) (hd : ∀ c ∈ Cs, (d c).1 ≠ (d c).2)
    (hW : ∀ c ∈ Cs, ∀ w ∈ W c, Img G (d c) w.1) (low : γ → ℝ)
    (H3 : ∀ c ∈ Cs, ∀ t : ℝ, (B.lo (d c).1 (d c).2 : ℝ) ≤ 1000000 * t → 1000000 * t ≤ (B.hi (d c).1 (d c).2 : ℝ) → low c ≤ ((W c).map fun w => w.2 t).sum)
    {β : Type*} [Fintype β] (lam r2 : β → ℝ) (hlam : ∀ b, 0 ≤ lam b) (c : β → Label → Label → ℝ)
    (H4 : ∀ Z, B.Mem Z → (Cs.map fun c => ((W c).map fun w => w.2 ⟪Z w.1.1, Z w.1.2⟫).sum).sum ≤ energy Z - ∑ b, lam b * dev (c b) Z - A1 Z - A2 Z)
    (hU : U < (Cs.map low).sum + ∑ b, lam b * r2 b - (ε1 + ε2))
    {Y : Config} (hY : B.Mem Y) (hE : energy Y ≤ U) :
    ∃ b, ∃ p ∈ G, dev (c b) (fun i => Y (p i)) < r2 b := by
  by_contra hcon
  push Not at hcon
  have hZ : ∀ p ∈ G, B.Mem fun i => Y (p i) := fun p hp => (hinv p hp).mem hY
  have hcard : (0 : ℝ) < G.card := by exact_mod_cast hne.card_pos
  have s1 := tot_mono (G := G) (φ := fun _ => 0) (ψ := fun Y => ε1 + ∑ m, M m (B.x Y (src m 0) (src m 1)) (B.x Y (src m 0) (src m 2))
      (B.x Y (src m 1) (src m 2)) + A1 Y) (Y := Y) fun p hp => H1 _ (hZ p hp)
  have s2 := tot_mono (G := G) (φ := fun Y => ∑ m, M m (B.x Y (tgt m 0) (tgt m 1)) (B.x Y (tgt m 0) (tgt m 2)) (B.x Y (tgt m 1) (tgt m 2)))
      (ψ := fun Y => ε2 + A2 Y) (Y := Y) fun p hp => H2 _ (hZ p hp)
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
  have s4 : ∀ c ∈ Cs, ∀ w ∈ W c, tot G (fun Z => w.2 ⟪Z w.1.1, Z w.1.2⟫) Y = tot G (fun Z => w.2 ⟪Z (d c).1, Z (d c).2⟫) Y := by
    intro c hc w hw
    obtain ⟨q, hq, hh⟩ := hW c hc w hw
    rw [← tot_shift hmul hq fun Z => w.2 ⟪Z (d c).1, Z (d c).2⟫]
    refine sum_congr rfl fun p _ => ?_
    rcases hh with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [a, b]
    · simp only [a, b, real_inner_comm (Y (p w.1.1))]
  have s5 := tot_mono (G := G) (φ := fun _ => (Cs.map low).sum) (ψ := fun Z => (Cs.map fun c => ((W c).map fun w => w.2 ⟪Z (d c).1, Z (d c).2⟫).sum).sum) (Y := Y) fun p hp =>
    List.sum_le_sum fun c hc => by
      have hb := (hZ p hp).2 (d c).1 (d c).2 (hd c hc)
      exact H3 c hc _ hb.1 hb.2
  have s6 : tot G (fun Z => (Cs.map fun c => ((W c).map fun w => w.2 ⟪Z (d c).1, Z (d c).2⟫).sum).sum) Y
      = tot G (fun Z => (Cs.map fun c => ((W c).map fun w => w.2 ⟪Z w.1.1, Z w.1.2⟫).sum).sum) Y := by
    rw [tot_list G (fun c Z => ((W c).map fun w => w.2 ⟪Z (d c).1, Z (d c).2⟫).sum), tot_list G (fun c Z => ((W c).map fun w => w.2 ⟪Z w.1.1, Z w.1.2⟫).sum)]
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    rw [tot_list G (fun (w : (Label × Label) × (ℝ → ℝ)) Z => w.2 ⟪Z (d c).1, Z (d c).2⟫), tot_list G (fun (w : (Label × Label) × (ℝ → ℝ)) Z => w.2 ⟪Z w.1.1, Z w.1.2⟫)]
    exact congrArg List.sum (List.map_congr_left fun w hw => (s4 c hc w hw).symm)
  have s7 := tot_mono (G := G) (φ := fun Z => (Cs.map fun c => ((W c).map fun w => w.2 ⟪Z w.1.1, Z w.1.2⟫).sum).sum) (ψ := fun Z => (U - ∑ b, lam b * r2 b) + (-1 * A1 Z + -1 * A2 Z)) (Y := Y)
    fun p hp => by
      refine (H4 _ (hZ p hp)).trans ?_
      have e1 : energy (fun i => Y (p i)) = energy Y := (energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, p, fun _ => rfl⟩ : energy (Y ∘ p) = energy Y)
      have e2 : ∑ b, lam b * r2 b ≤ ∑ b, lam b * dev (c b) (fun i => Y (p i)) := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcon b p hp) (hlam b)
      rw [e1]; linarith
  have s8 : tot G (fun Z => (U - ∑ b, lam b * r2 b) + (-1 * A1 Z + -1 * A2 Z)) Y = G.card * (U - ∑ b, lam b * r2 b) - (tot G A1 Y + tot G A2 Y) := by
    simp only [tot, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  rw [tot_const, s6] at s5
  rw [s8] at s7
  have := mul_lt_mul_of_pos_left hU hcard
  nlinarith [s1, s2, s5, s7]
end T21.Quad
#print axioms T21.Quad.master2
