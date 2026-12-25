import T21.TwoFourPair

/-! The pair function of `TwoFour.lean` on a box of heights. -/
noncomputable section
namespace T21.Two
open Finset Zonal

variable {D : Four}

theorem unit_pos {a b x : ℝ} (h0 : a ≤ x) (h1 : x < b) : 0 ≤ (x - a) / (b - a) ∧ (x - a) / (b - a) < 1 ∧
    a + (x - a) / (b - a) * (b - a) = x := by
  have p : 0 < b - a := by linarith
  refine ⟨div_nonneg (by linarith) p.le, by rw [div_lt_one p]; linarith, by field_simp; ring⟩

theorem rep_a (X a a' : ℤ) : RL (RL (Rel X)) [[(pk X).of [a]], [(pk X).of [a' - a]]] fun i : (ℝ × ℝ) × ℝ => a + i.2 * (a' - a) :=
  have s1 := sem_pk X
  ⟨_, _, (RL.const (s1.of [a])), RL.const (RL.const (s1.of [a' - a])), fun i x => by simp⟩

theorem rep_b (X b b' : ℤ) : RL (RL (Rel X)) [[(pk X).of [b], (pk X).of [b' - b]]] fun i : (ℝ × ℝ) × ℝ => b + i.1.2 * (b' - b) :=
  have s1 := sem_pk X
  have : RL (Rel X) [(pk X).of [b], (pk X).of [b' - b]] fun i : ℝ × ℝ => (b : ℝ) + i.2 * (b' - b) :=
    ⟨_, _, s1.of [b], RL.const (s1.of [b' - b]), fun i x => by simp⟩
  RL.const this

theorem rep_t (X : ℤ) : RL (RL (Rel X)) [[(pk X).of [2, 0, -1]]] fun i : (ℝ × ℝ) × ℝ => 2 - i.1.1^2 :=
  (RL.const (RL.const ((sem_pk X).of [2, 0, -1]))).congr fun i => by simp; ring

attribute [local irreducible] RL

theorem cell_grid (hX : D.X = 2 * D.H) {p q a a' b b' κ κ' x₀ : ℤ} {c : FCell} (h : cellOk D p q a a' b b' κ κ' x₀ c = true)
    {x y r : ℝ} (h0 : (x₀ : ℝ) ≤ 1000 * r) (h1 : 1000 * r ≤ last x₀ c.cuts) (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1)
    {A B τ U V : ℝ} (hA : a + x * (a' - a) = A) (hB : b + y * (b' - b) = B) (hτ : 2 - r^2 = τ)
    (hU : p * (2 * B - A * τ) = U) (hV : q * (2 * A - B * τ) = V) :
    0 < 4398046511104 * (D.c : ℝ) * (U + V) + 4398046511104 * (D.D₀ : ℝ) * r^2 -
        r^3 * (crossR (tabsO (at' r) D) τ U V (p * q * (200000000 - 2 * (A^2 + B^2) + A * B * τ)) (p^2 * (100000000 - A^2))
          (q^2 * (100000000 - B^2)) + 4398046511104 * lowR c.α c.β c.γ c.σ κ κ' c.m₁ c.m₂ A B τ) := by
  have s1 := sem_pk D.X
  have s2 := sem_up s1
  have s3 := sem_up s2
  have PS := pair_sem s3 (tabs_up D D.X) D.c D.D₀ p q c.α c.β c.γ c.σ κ κ' c.m₁ c.m₂ (rep_a D.X a a') (rep_b D.X b b') (rep_t D.X)
  unfold cellOk at h
  have key : ∀ {l : List (List PK)} {G : (ℝ × ℝ) × ℝ → ℝ}, RL (RL (Rel D.X)) l G → posGrid D.X D.H 34 1000 x₀ c.cuts l = true →
      0 < G ((r, y), x) := fun hh h =>
    posGrid_sound hX (by norm_num) h hh (by push_cast; exact h0) (by push_cast; exact h1) x0 x1 y0 y1
  have G := key PS h
  subst hA hB hτ hU hV
  exact G

/-- The pair function on a box of heights. -/
theorem cell_sound (hX : D.X = 2 * D.H) (r0 : D.rho.getD 0 0 = 0) (S0 : (0 : ℝ) < D.S) (R0 : (0 : ℝ) < D.R)
    {p q a a' b b' κ κ' x₀ : ℤ} {c : FCell} (h : cellOk D p q a a' b b' κ κ' x₀ c = true) {A B r t : ℝ}
    (hA : (a : ℝ) ≤ A) (hA' : A < a') (hB : (b : ℝ) ≤ B) (hB' : B < b') (r1 : 0 < r) (h0 : (x₀ : ℝ) ≤ 1000 * r)
    (h1 : 1000 * r ≤ last x₀ c.cuts) (ht : t = 1 - r^2/2) {U V S n n' : ℝ} (hU : U = 2 * p * (B - A * t)) (hV : V = 2 * q * (A - B * t))
    (hS : S = 4 * (p * q * (100000000 - A^2 - B^2 + A * B * t))) (hn : n = 4 * (p^2 * (100000000 - A^2)))
    (hn' : n' = 4 * (q^2 * (100000000 - B^2))) :
    lowR c.α c.β c.γ c.σ κ κ' c.m₁ c.m₂ A B (2 * t) / D.D₀ < r⁻¹ + (D.c : ℝ) / D.D₀ * ((U + V) * r⁻¹^3) -
      ∑ l ∈ Icc 1 15, rhoR D l * mK (bR D l) l n n' t U V S := by
  obtain ⟨x0, x1, xe⟩ := unit_pos hA hA'
  obtain ⟨y0, y1, ye⟩ := unit_pos hB hB'
  have G := cell_grid hX h h0 h1 x0 x1 y0 y1 xe ye (show 2 - r^2 = 2 * t by rw [ht]; ring) (U := U) (V := V)
    (by rw [hU]; ring) (by rw [hV]; ring)
  have D0 : (0 : ℝ) < D.D₀ := by simp only [Four.D₀]; push_cast; positivity
  have C := cross_sum D r0 S0 R0 ht U V (p * q * (200000000 - 2 * (A^2 + B^2) + A * B * (2 * t))) (p^2 * (100000000 - A^2))
    (q^2 * (100000000 - B^2))
  rw [show 2 - r^2 = 2 * t by rw [ht]; ring, ← hn, ← hn',
    show 2 * ((p : ℝ) * q * (200000000 - 2 * (A^2 + B^2) + A * B * (2 * t))) = S by rw [hS]; ring] at C
  rw [C] at G
  generalize ∑ l ∈ Icc 1 15, rhoR D l * mK (bR D l) l n n' t U V S = K at G ⊢
  generalize lowR _ _ _ _ _ _ _ _ A B (2 * t) = L at G ⊢
  have r3 : 0 < r^3 := by positivity
  have : 0 < 4398046511104 * (D.D₀ : ℝ) * r^3 * (r⁻¹ + (D.c : ℝ) / D.D₀ * ((U + V) * r⁻¹^3) - K - L / D.D₀) := by
    refine G.trans_eq ?_
    field_simp
    ring
  have := pos_of_mul_pos_right this (by positivity)
  linarith

end T21.Two
