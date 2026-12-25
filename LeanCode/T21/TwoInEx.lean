import T21.TwoInFun

/-! Soundness of the expressions and boxes of `TwoIn.lean`. -/
noncomputable section
namespace T21.Two
open Finset Zonal

namespace Ex
/-- The value of an expression, `r` is the variable of the polynomials. -/
def val (A' B' r : ℝ) : Ex → ℝ
  | of p => ev p r
  | A => A'
  | B => B'
  | ser k c => linO (at' r) c (radT k)
  | plus x y => val A' B' r x + val A' B' r y
  | times x y => val A' B' r x * val A' B' r y
  | scal c x => c * val A' B' r x

theorem run_sem (X : ℤ) {a b : List (List PK)} {F G : (ℝ × ℝ) × ℝ → ℝ} (ha : RL (RL (Rel X)) a F) (hb : RL (RL (Rel X)) b G) (e : Ex) :
    RL (RL (Rel X)) (e.run (up (up (pk X))) (fun k c => [[linO (pk X) c (radT k)]]) a b) fun i => e.val (F i) (G i) i.1.1 := by
  have h := sem_up (sem_up (sem_pk X))
  induction e with
  | of p => exact h.of p
  | A => exact ha
  | B => exact hb
  | ser k c => exact RL.const (RL.const (Rel.lin X c (radT k)))
  | plus x y hx hy => exact h.add hx hy
  | times x y hx hy => exact h.mul hx hy
  | scal c x hx => exact h.smul c hx

variable {A' B' r : ℝ}

@[simp] theorem val_opp (x : Ex) : (opp x).val A' B' r = -x.val A' B' r := by simp only [opp, val]; push_cast; ring
@[simp] theorem val_minus (x y : Ex) : (minus x y).val A' B' r = x.val A' B' r - y.val A' B' r := by simp only [minus, val, val_opp]; ring
@[simp] theorem val_pol (x : Ex) (l : List ℤ) : (pol x l).val A' B' r = ev l (x.val A' B' r) := by
  induction l with
  | nil => simp [pol, val]
  | cons c l ih => simp only [pol, val, ih, ev_cons, ev_nil]; ring

/-- The value of a polynomial of two variables. -/
def ev2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: l, x, y => ev c y + x * ev2 l x y

@[simp] theorem val_pol2 (x y : Ex) (l : List (List ℤ)) : (pol2 x y l).val A' B' r = ev2 l (x.val A' B' r) (y.val A' B' r) := by
  induction l with
  | nil => simp [pol2, val, ev2]
  | cons c l ih => simp only [pol2, val, ih, val_pol, ev2]

theorem radT_eq : ∀ k ≤ 2, radT k = rads k := by decide

theorem val_ser {k : ℕ} (hk : k ≤ 2) {c : List ℤ} (hc : c.length ≤ 22) :
    (ser k c).val A' B' r = 4398046511104 * serD k c (1 - r^2/2) := by
  rw [val, radT_eq k hk]; exact lin_rad k (by omega) c hc r
end Ex

theorem box_sound {X H : ℤ} (hX : X = 2 * H) {n : ℕ} {x₀ : ℤ} {cuts : List ℤ} {a a' b b' : ℤ} {e : Ex}
    (h : boxOk X H n x₀ cuts a a' b b' e = true) {A B r : ℝ} (hA : (a : ℝ) ≤ A) (hA' : A < a') (hB : (b : ℝ) ≤ B) (hB' : B < b')
    (h0 : (x₀ : ℝ) ≤ 1000 * r) (h1 : 1000 * r ≤ last x₀ cuts) : 0 < e.val A B r := by
  obtain ⟨x0, x1, xe⟩ := unit_pos hA hA'
  obtain ⟨y0, y1, ye⟩ := unit_pos hB hB'
  have s := Ex.run_sem X (rep_a X a a') (rep_b X b b') e
  unfold boxOk at h
  have key : ∀ {l : List (List PK)} {G : (ℝ × ℝ) × ℝ → ℝ}, RL (RL (Rel X)) l G → posGrid X H n 1000 x₀ cuts l = true →
      0 < G ((r, (B - b) / (b' - b)), (A - a) / (a' - a)) := fun hh h =>
    posGrid_sound hX (by norm_num) h hh (by push_cast; exact h0) (by push_cast; exact h1) x0 x1 y0 y1
  have := key s h
  dsimp only at this
  rwa [xe, ye] at this

/-- No empty leaves. -/
def Tree.full : Tree → Bool
  | .leaf _ => true
  | .none => false
  | .sA _ l r => l.full && r.full
  | .sB _ l r => l.full && r.full

theorem box_tree {f : ℤ → ℤ → ℤ → ℤ → InCell → Bool} {A B : ℝ} : ∀ (T : Tree) (a a' b b' : ℤ), T.ok f a a' b b' = true →
    (T.full = true ∨ A ≤ B) → (a : ℝ) ≤ A → A < a' → (b : ℝ) ≤ B → B < b' →
    ∃ (c : InCell) (a a' b b' : ℤ), f a a' b b' c = true ∧ (a : ℝ) ≤ A ∧ A < a' ∧ (b : ℝ) ≤ B ∧ B < b' := by
  intro T
  induction T with
  | leaf c => exact fun a a' b b' h _ h1 h2 h3 h4 => ⟨c, a, a', b, b', h, h1, h2, h3, h4⟩
  | none =>
    intro a a' b b' h t h1 _ _ h4
    rcases t with t | t
    · simp [Tree.full] at t
    · simp only [Tree.ok, decide_eq_true_eq] at h
      have h : (b' : ℝ) ≤ a := by exact_mod_cast h
      linarith
  | sA m l r hl hr =>
    intro a a' b b' h t h1 h2 h3 h4
    simp only [Tree.ok, Bool.and_eq_true] at h
    simp only [Tree.full, Bool.and_eq_true] at t
    rcases lt_or_ge A m with k | k
    · exact hl a m b b' h.1 (t.imp And.left id) h1 k h3 h4
    · exact hr m a' b b' h.2 (t.imp And.right id) k h2 h3 h4
  | sB m l r hl hr =>
    intro a a' b b' h t h1 h2 h3 h4
    simp only [Tree.ok, Bool.and_eq_true] at h
    simp only [Tree.full, Bool.and_eq_true] at t
    rcases lt_or_ge B m with k | k
    · exact hl a a' b m h.1 (t.imp And.left id) h1 h2 h3 k
    · exact hr a a' m b' h.2 (t.imp And.right id) h1 h2 k h4

/-- The chord that belongs to a product. -/
theorem chord_of {x : ℝ} {x₀ x₁ : ℤ} (h0 : (0 : ℝ) ≤ x₀) (h1 : (0 : ℝ) ≤ x₁) (e0 : (x₀ : ℝ) * x₀ ≤ 2000000 - 2000000 * x)
    (e1 : 2000000 - 2000000 * x ≤ (x₁ : ℝ) * x₁) : ∃ r : ℝ, x = 1 - r^2/2 ∧ (x₀ : ℝ) ≤ 1000 * r ∧ 1000 * r ≤ x₁ := by
  have p : 0 ≤ 2 - 2 * x := by nlinarith only [e0, mul_self_nonneg (x₀ : ℝ)]
  have s := Real.sq_sqrt p
  have q := Real.sqrt_nonneg (2 - 2 * x)
  refine ⟨√(2 - 2 * x), by rw [s]; ring, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, s]; nlinarith only [e0]
  · refine le_of_sq_le_sq ?_ h1
    rw [mul_pow, s]; nlinarith only [e1]

end T21.Two
