import T21.GenThird

/-! # The slack of a star, and finished states -/

noncomputable section
open Finset
open scoped Classical
namespace T21.Gen
open Hull27 Hull27.Atlas

variable {T : Atlas} {s : Label → ℕ} {V V' : View} {φ : ℕ → Label} {P : ℕ → Prop}
  {a b c x y u β r h : ℕ} {hs os : List (List ℕ)} {v : Label}

/-- The degrees of `n` successive neighbours of `v` from `i` on. -/
def letters (T : Atlas) (v : Label) : ℕ → Label → List ℕ
  | 0, _ => []
  | n + 1, i => deg T i :: letters T v n (T.turn i v)

/-- The same word as far as it is known: 0 for an unknown degree. -/
def View.word (V : View) (x : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, y => V.lab y :: V.word x n (V.τ y x)

/-- `d` is a possible degree for the letter `p` while there are `q h` more vertices of degree `h`. -/
def Fits (q : ℕ → ℕ) (p d : ℕ) : Prop := 4 ≤ d ∧ d ≤ 7 ∧ (p = d ∨ p = 0 ∧ 1 ≤ q d)

/-- The neighbour of `x` after `n` steps -/
def View.walk (V : View) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | n + 1, y => V.walk x n (V.τ y x)

theorem Real.walk_zero (R : Real T s V β P hs φ) (n : ℕ) : V.walk x n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : V.τ 0 x = 0 := by by_contra k; have := (R.map.dom _ _ k).1.1; omega
    rw [View.walk, this, ih]

theorem Real.word (R : Real T s V β P hs φ) (reg : ∀ v, 4 ≤ deg T v ∧ deg T v ≤ 7) (n : ℕ) : ∀ y, V.id y →
    V.walk x n y ≠ 0 → List.Forall₂ (Fits V.q) (V.word x (n + 1) y) (letters T (φ x) (n + 1) (φ y)) := by
  have one : ∀ y, V.id y → Fits V.q (V.lab y) (deg T (φ y)) := fun y hy => by
    refine ⟨(reg _).1, (reg _).2, ?_⟩
    by_cases l : V.lab y = 0
    · exact Or.inr ⟨l, R.left (reg _).1 (reg _).2 fun z iz e => by rw [R.map.inj _ _ iz hy e]; exact l⟩
    · exact Or.inl (R.lab y hy l)
  induction n with
  | zero => intro y hy _; exact List.Forall₂.cons (one y hy) List.Forall₂.nil
  | succ n ih =>
    intro y hy hw
    have t : V.τ y x ≠ 0 := fun h => hw (by rw [View.walk, h, R.walk_zero])
    refine List.Forall₂.cons (one y hy) ?_
    rw [(R.map.edge _ _ t).2]
    exact ih _ (R.map.dom _ _ t).2.2 hw

/-- The slack of one more vertex -/
theorem Real.marked (R : Real T s V β P hs φ) (hx : V.id x) (hm : V.mark x = 0) (h : r ≤ s (φ x)) :
    Real T s { V with mark := Function.update V.mark x 1 } (β + r) P hs φ := by
  refine { R with map := { R.map with }, bank := ?_, big := ?_ }
  swap
  · intro z hz
    obtain ⟨y, iy, ey, py, off, my, ly⟩ := R.big z hz
    refine ⟨y, iy, ey, py, off, ?_, ly⟩
    by_cases yx : y = x
    · subst yx; simp only [Function.update_self]; exact one_ne_zero
    · simp only [Function.update_of_ne yx]; exact my
  have e : (Icc 1 V.n).filter (Function.update V.mark x 1 · ≠ 0) = insert x ((Icc 1 V.n).filter (V.mark · ≠ 0)) := by
    ext y; simp only [mem_filter, mem_insert]
    by_cases yx : y = x
    · subst yx; simp only [Function.update_self, true_or, iff_true]; exact ⟨mem_Icc.mpr hx, one_ne_zero⟩
    · simp only [Function.update_of_ne yx, yx, false_or]
  show β + r ≤ ∑ x ∈ (Icc 1 V.n).filter (Function.update V.mark x 1 · ≠ 0), s (φ x)
  rw [e, sum_insert (by simp [hm])]
  have := R.bank
  omega

/-- The bank never exceeds the budget. -/
theorem Real.budget (R : Real T s V β P hs φ) {B : ℕ} (hB : ∑ v, s v ≤ B) : β ≤ B := by
  refine R.bank.trans (le_trans ?_ hB)
  rw [← sum_image (f := s) (g := φ) fun x hx y hy e => R.map.inj _ _ (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) e]
  exact sum_le_sum_of_subset (subset_univ _)

/-- A state without holes is the whole triangulation. -/
theorem Real.done (R : Real T s V β P [] φ) (ht : T.Sphere) (conn : Linked (relation T) (support (relation T))) (n1 : 1 ≤ V.n) :
    V.n = 21 ∧ (∀ v, ∃ x, V.id x ∧ φ x = v) ∧ (∀ x y, V.id x → V.id y → (T.edge (φ x) (φ y) ↔ V.τ x y ≠ 0)) ∧
      ∀ x y, V.τ x y ≠ 0 → T.turn (φ x) (φ y) = φ (V.τ x y) := by
  have rv : ∀ x y, Kd V φ x y → Kd V φ y x := by
    rintro _ _ ⟨x, y, h, rfl, rfl⟩
    refine ⟨y, x, fun h0 => ?_, rfl, rfl⟩
    simpa using (R.map.bd y x).mpr ⟨h0, h⟩
  obtain ⟨y, h⟩ := R.cover 1 ⟨le_rfl, n1⟩
  have all : ∀ u v, T.edge u v → Kd V φ u v := fun u v e => all_covered ht conn R.map.cov rv ⟨_, _, h, rfl, rfl⟩ e
  have on : ∀ v, ∃ x, V.id x ∧ φ x = v := fun v => by
    obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (ht.degree v))
    obtain ⟨x, y, h, rfl, -⟩ := all _ _ (mem_nbr.mp hu)
    exact ⟨x, (R.map.dom _ _ h).1, rfl⟩
  refine ⟨?_, on, fun x y hx hy => ⟨fun e => (R.map.kd hx hy).mp (all _ _ e), fun h => (R.map.edge _ _ h).1⟩, fun x y h => (R.map.edge _ _ h).2⟩
  have e : (Icc 1 V.n).image φ = univ := by
    ext v; simp only [mem_image, mem_univ, iff_true]
    obtain ⟨x, hx, h⟩ := on v
    exact ⟨x, mem_Icc.mpr hx, h⟩
  have := congrArg card e
  rw [card_image_of_injOn fun x hx y hy e => R.map.inj _ _ (mem_Icc.mp hx) (mem_Icc.mp hy) e] at this
  simpa [Label] using this

end T21.Gen
