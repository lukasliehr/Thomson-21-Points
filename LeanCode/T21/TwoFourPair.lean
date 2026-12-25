import T21.TwoLift
import T21.TwoMarkShift
import T21.TwoCap
import T21.TwoTab

/-! Soundness of the pair function of `TwoFour.lean`. -/
noncomputable section
namespace T21.Two
open Finset Zonal

/-! ### The table of the fourth derivatives -/

theorem isRad4 (l : ℕ) (hl : l < 22) : IsRad 4 l (rad4[l]'hl) := by
  have key : ∀ {X H : ℤ}, X = 2 * H → ∀ (qs rs : List Poly) (n : ℕ), (∀ i (hi : i < qs.length), IsLeg (n + i) qs[i]) →
      radAll X H 4 qs rs = true → ∀ (i : ℕ) (hi : i < rs.length), IsRad 4 (n + i) rs[i] := by
    intro X H hX qs
    induction qs with
    | nil =>
      intro rs n _ h i hi
      cases rs with
      | nil => simp at hi
      | cons r rs => simp [radAll] at h
    | cons q qs ih =>
      intro rs n hq h i hi
      cases rs with
      | nil => simp at hi
      | cons r rs =>
        simp only [radAll, Bool.and_eq_true] at h
        cases i with
        | zero =>
          intro x
          have a := radOk_sound hX h.1 x
          have b : ev (ders 4 q) (1 - x^2/2) = 2097152 * D n 4 (1 - x^2/2) := by
            have q0 : IsLeg n q := hq 0 (by simp)
            have a := ev_der (der (der (der q))) (1 - x^2/2)
            rw [show ev (der (der (der q))) = fun x => 2097152 * D n 3 x from funext q0.der3] at a
            exact a.unique ((D_deriv_all n 3 _).const_mul _)
          simp only [List.getElem_cons_zero, add_zero] at b ⊢
          rw [a, b]; ring
        | succ i =>
          have a := ih rs (n+1) (fun i hi => by
            have := hq (i+1) (by simpa using hi)
            simpa [add_assoc, add_comm 1 i] using this) h.2 i (by simpa using hi)
          simpa [add_assoc, add_comm 1 i] using a
  have := key (by norm_num) leg rad4 0 (fun i hi x => by rw [zero_add]; exact leg_eq i (by rw [leg_length] at hi; exact hi) x) rad4_ok l hl
  simpa using this

theorem lin_rad4 (c : List ℤ) (hc : c.length ≤ 22) (x : ℝ) :
    linO (at' x) c rad4 = 4398046511104 * serD 4 c (1 - x^2/2) :=
  linO_at x _ c _ (fun l => D l 4 (1 - x^2/2)) hc (fun i hi => isRad4 i hi x)

/-! ### Real forms of the formulas -/

def crossR (T : Tabs ℝ) (τ U V S n n' : ℝ) : ℝ :=
  T.c0 + (U + V) * T.c1 + ((2*U^2 - n*(4-τ^2)) + (2*V^2 - n'*(4-τ^2))) * T.c2 + U*V*T.d2 + 2*S*T.d1 +
    (8*S*(U+V) + 4*τ*(n*V + n'*U)) * T.e2 + ((2*U^2 - n*(4-τ^2))*V + (2*V^2 - n'*(4-τ^2))*U) * T.e3 +
    (2*U^2 - n*(4-τ^2)) * (2*V^2 - n'*(4-τ^2)) * T.f4 +
    (16*τ*(n*V^2 + n'*U^2) + 32*U*V*S - 8*τ*n*n'*(4-τ^2)) * T.f3 +
    (16*(n*V^2 + n'*U^2) + 32*S^2 - n*n'*(8*(4-τ^2) + 64)) * T.f2

variable {α ι : Type} {o : Ops α} {R : α → (ι → ℝ) → Prop} {ρ : ι → ℝ}

/-- Every entry of the table represents the corresponding function. -/
structure TabRel (R : α → (ι → ℝ) → Prop) (T : Tabs α) (F : ι → Tabs ℝ) : Prop where
  c0 : R T.c0 fun i => (F i).c0
  c1 : R T.c1 fun i => (F i).c1
  c2 : R T.c2 fun i => (F i).c2
  d1 : R T.d1 fun i => (F i).d1
  d2 : R T.d2 fun i => (F i).d2
  e2 : R T.e2 fun i => (F i).e2
  e3 : R T.e3 fun i => (F i).e3
  f2 : R T.f2 fun i => (F i).f2
  f3 : R T.f3 fun i => (F i).f3
  f4 : R T.f4 fun i => (F i).f4

theorem cross_sem (h : Sem o R ρ) {T : Tabs α} {T' : ι → Tabs ℝ} (t : TabRel R T T') {τ U V S n n' : α}
    {τ' U' V' S' m m' : ι → ℝ} (hτ : R τ τ') (hU : R U U') (hV : R V V') (hS : R S S') (hn : R n m) (hn' : R n' m') :
    R (crossO o T τ U V S n n') fun i => crossR (T' i) (τ' i) (U' i) (V' i) (S' i) (m i) (m' i) := by
  have T4 := h.add (h.of [4]) (h.smul (-1) (h.mul hτ hτ))
  have u := h.mul hU hU
  have v := h.mul hV hV
  have w := h.mul hU hV
  have x := h.add (h.smul 2 u) (h.smul (-1) (h.mul hn T4))
  have y := h.add (h.smul 2 v) (h.smul (-1) (h.mul hn' T4))
  have nv := h.add (h.mul hn v) (h.mul hn' u)
  refine h.congr (h.add t.c0 (h.add (h.mul (h.add hU hV) t.c1) (h.add (h.mul (h.add x y) t.c2) (h.add (h.mul w t.d2)
    (h.add (h.mul (h.smul 2 hS) t.d1)
    (h.add (h.mul (h.add (h.smul 8 (h.mul hS (h.add hU hV))) (h.smul 4 (h.mul hτ (h.add (h.mul hn hV) (h.mul hn' hU))))) t.e2)
    (h.add (h.mul (h.add (h.mul x hV) (h.mul y hU)) t.e3) (h.add (h.mul (h.mul x y) t.f4)
    (h.add (h.mul (h.add (h.smul 16 (h.mul hτ nv)) (h.add (h.smul 32 (h.mul w hS)) (h.smul (-8) (h.mul hτ (h.mul (h.mul hn hn') T4))))) t.f3)
    (h.mul (h.add (h.smul 16 nv) (h.add (h.smul 32 (h.mul hS hS)) (h.smul (-1) (h.mul (h.mul hn hn') (h.add (h.smul 8 T4) (h.of [64]))))))
      t.f2)))))))))) fun i => ?_
  simp only [ev_cons, ev_nil, crossR]; push_cast; ring

/-- The lower function. -/
def lowR (α' β' γ σ κ κ' m₁ m₂ : ℤ) (A B τ : ℝ) : ℝ :=
  α' + β' * A + γ * B + σ * (1000 * (100000000 * τ - 2 * κ * (A * B) + 200000000 * κ') + m₁ * (100000000 - A^2) + m₂ * (100000000 - B^2))

theorem pair_sem (h : Sem o R ρ) {T : Tabs α} {T' : ι → Tabs ℝ} (t : TabRel R T T') (c D₀ p q α' β' γ σ κ κ' m₁ m₂ : ℤ)
    {A B τ : α} {A' B' τ' : ι → ℝ} (hA : R A A') (hB : R B B') (hτ : R τ τ') :
    R (pairO o T c D₀ p q α' β' γ σ κ κ' m₁ m₂ A B τ) fun i =>
      4398046511104 * c * (p * (2 * B' i - A' i * τ' i) + q * (2 * A' i - B' i * τ' i)) + 4398046511104 * D₀ * ρ i^2 -
        ρ i^3 * (crossR (T' i) (τ' i) (p * (2 * B' i - A' i * τ' i)) (q * (2 * A' i - B' i * τ' i))
          (p * q * (200000000 - 2 * (A' i^2 + B' i^2) + A' i * B' i * τ' i)) (p^2 * (100000000 - A' i^2)) (q^2 * (100000000 - B' i^2)) +
          4398046511104 * lowR α' β' γ σ κ κ' m₁ m₂ (A' i) (B' i) (τ' i)) := by
  have AA := h.mul hA hA
  have BB := h.mul hB hB
  have AB := h.mul hA hB
  have U := h.smul p (h.add (h.smul 2 hB) (h.smul (-1) (h.mul hA hτ)))
  have V := h.smul q (h.add (h.smul 2 hA) (h.smul (-1) (h.mul hB hτ)))
  have n := h.add (h.of [100000000]) (h.smul (-1) AA)
  have n' := h.add (h.of [100000000]) (h.smul (-1) BB)
  have S := h.smul (p * q) (h.add (h.of [200000000]) (h.add (h.smul (-2) (h.add AA BB)) (h.mul AB hτ)))
  refine h.congr (h.add (h.add (h.smul (4398046511104 * c) (h.add U V)) (h.of [0, 0, 4398046511104 * D₀]))
    (h.mul (h.of [0, 0, 0, -1]) (h.add (cross_sem h t hτ U V S (h.smul (p * p) n) (h.smul (q * q) n'))
      (h.smul 4398046511104 (h.add (h.of [α']) (h.add (h.smul β' hA) (h.add (h.smul γ hB) (h.smul σ
        (h.add (h.smul 1000 (h.add (h.smul 100000000 hτ) (h.add (h.smul (-2 * κ) AB) (h.of [200000000 * κ']))))
          (h.add (h.smul m₁ n) (h.smul m₂ n'))))))))))) fun i => ?_
  have e1 : ((p : ℤ) : ℝ) * (((2 : ℤ) : ℝ) * B' i + ((-1 : ℤ) : ℝ) * (A' i * τ' i)) = p * (2 * B' i - A' i * τ' i) := by push_cast; ring
  have e2 : ((q : ℤ) : ℝ) * (((2 : ℤ) : ℝ) * A' i + ((-1 : ℤ) : ℝ) * (B' i * τ' i)) = q * (2 * A' i - B' i * τ' i) := by push_cast; ring
  have e3 : ((p * q : ℤ) : ℝ) * (ev [200000000] (ρ i) + (((-2 : ℤ) : ℝ) * (A' i * A' i + B' i * B' i) + A' i * B' i * τ' i)) =
      p * q * (200000000 - 2 * (A' i^2 + B' i^2) + A' i * B' i * τ' i) := by simp only [ev_cons, ev_nil]; push_cast; ring
  have e4 : ((p * p : ℤ) : ℝ) * (ev [100000000] (ρ i) + ((-1 : ℤ) : ℝ) * (A' i * A' i)) = p^2 * (100000000 - A' i^2) := by
    simp only [ev_cons, ev_nil]; push_cast; ring
  have e5 : ((q * q : ℤ) : ℝ) * (ev [100000000] (ρ i) + ((-1 : ℤ) : ℝ) * (B' i * B' i)) = q^2 * (100000000 - B' i^2) := by
    simp only [ev_cons, ev_nil]; push_cast; ring
  rw [e1, e2, e3, e4, e5]
  generalize crossR _ _ _ _ _ _ _ = K
  simp only [ev_cons, ev_nil, lowR]; push_cast; ring

/-! ### The sums over the degrees -/

variable (D : Four)

def bR (l k : ℕ) : ℝ := (match k with | 0 => D.b0.getD l 0 | 1 => D.b1.getD l 0 | 2 => D.b2.getD l 0 | _ => 0 : ℤ) / D.S
def rhoR (l : ℕ) : ℝ := (D.rho.getD l 0 : ℝ) / D.R

theorem serD_fcof (k : ℕ) (f g : List ℤ) (r0 : D.rho.getD 0 0 = 0) (t : ℝ) :
    serD k (fcof D f g) t = ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (f.getD l 0 * g.getD l 0) : ℝ) * Zonal.D l k t := by
  rw [serD, fcof, tab_length, sum_range_succ', sum_Icc_shift, tab_getD (by norm_num), r0]
  simp only [zero_mul, Int.cast_zero, add_zero]
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]; push_cast; rfl

theorem fcof_length (f g : List ℤ) : (fcof D f g).length ≤ 22 := by rw [fcof, tab_length]; norm_num

/-- The sum of the inner products of the shifts. -/
theorem cross_sum (r0 : D.rho.getD 0 0 = 0) (S0 : (0 : ℝ) < D.S) (R0 : (0 : ℝ) < D.R) {r t : ℝ} (ht : t = 1 - r^2/2) (U V S n n' : ℝ) :
    crossR (tabsO (at' r) D) (2 - r^2) U V S n n' =
      4398046511104 * D.D₀ * ∑ l ∈ Icc 1 15, rhoR D l * mK (bR D l) l (4*n) (4*n') t U V (2*S) := by
  have L := fun f g => fcof_length D f g
  have τ : 2 - r^2 = 2 * t := by rw [ht]; ring
  simp only [crossR, tabsO, τ]
  rw [show rad0 = rads 0 from rfl, show rad1 = rads 1 from rfl, show rad2 = rads 2 from rfl, show rad3 = rads 3 from rfl]
  simp only [lin_rad4 _ (L _ _), lin_rad 0 (by norm_num) _ (L _ _), lin_rad 1 (by norm_num) _ (L _ _),
    lin_rad 2 (by norm_num) _ (L _ _), lin_rad 3 (by norm_num) _ (L _ _), ← ht, serD_fcof D _ _ _ r0]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [rhoR, bR, mK, mF, mFt, mFu, mFtt, mFtu, Four.D₀]
  push_cast
  field_simp
  ring

theorem tabs_rel (X : ℤ) : TabRel (Rel X) (tabsO (pk X) D) fun r => tabsO (at' r) D where
  c0 := Rel.lin X _ _
  c1 := Rel.lin X _ _
  c2 := Rel.lin X _ _
  d1 := Rel.lin X _ _
  d2 := Rel.lin X _ _
  e2 := Rel.lin X _ _
  e3 := Rel.lin X _ _
  f2 := Rel.lin X _ _
  f3 := Rel.lin X _ _
  f4 := Rel.lin X _ _

theorem tabs_up (X : ℤ) : TabRel (RL (RL (Rel X))) ((tabsO (pk X) D).map fun x => [[x]]) fun i => tabsO (at' i.1.1) D :=
  have t := tabs_rel D X
  ⟨RL.const (RL.const t.c0), RL.const (RL.const t.c1), RL.const (RL.const t.c2), RL.const (RL.const t.d1), RL.const (RL.const t.d2),
    RL.const (RL.const t.e2), RL.const (RL.const t.e3), RL.const (RL.const t.f2), RL.const (RL.const t.f3), RL.const (RL.const t.f4)⟩

variable {D}

end T21.Two
