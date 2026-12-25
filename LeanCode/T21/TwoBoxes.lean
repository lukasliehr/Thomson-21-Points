import T21.TwoLane

/-! Soundness of `boxesOK`. -/
noncomputable section
namespace T21.Two
open Finset

theorem isLin (X : ℤ) (a b : ℤ) : Rd X 1 ((pk X).of [a, b]) fun x => a + b * x :=
  ⟨[a, b], rfl, le_rfl, by simp, fun x => by simp; ring⟩

/-- The three lanes of the multiplier of one row. -/
def BR (X : ℤ) (n T ρ : ℕ) (t : ℝ) (v : ℝ × ℝ × ℝ) (B : Ball) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ LR X n T ρ t B.g0 (θ * v.1) ∧ LR X n T ρ t B.g1 (θ * v.2.1) ∧ LR X n T ρ t B.g2 (θ * v.2.2)

/-- Every `r` between the first and the last cut point belongs to one row. -/
theorem rows_sound {X : ℤ} {m d : ℕ} (hd : 0 < d) {r : ℝ} (g : Poly × Poly × Poly)
    (g0 : g.1.length ≤ m + 1) (g1 : g.2.1.length ≤ m + 1) (g2 : g.2.2.length ≤ m + 1)
    {dp : List PK} (hdp : dp = powD X ((pk X).of [Int.ofNat d, Int.ofNat d]) m) (l : List ℕ) (a : ℕ)
    (h0 : (a : ℝ) ≤ d * r) (h1 : d * r < lastN a l) :
    ∃ ρ t D, 0 ≤ t ∧ ρ < l.length ∧ 0 < D ∧
      List.Forall₂ (LR X (m+1) l.length ρ t) (allRows X (X ^ (m+1)) (rowTab X dp a l)) (wts (D * r) D m 1) ∧
      ∀ k, ∀ B ∈ ballTab X (X ^ (m+1)) g (X ^ ((m+1) * k)) (rowTab X dp a l),
        BR X (m+1) (l.length + k) (ρ + k) t (D ^ m * ev g.1 r, D ^ m * ev g.2.1 r, D ^ m * ev g.2.2 r) B := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- one row
  have row : ∀ a b : ℕ, ∀ t : ℝ, List.Forall₂ (LR X (m+1) 1 0 t)
      (rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1])) (wts (a + b * t) (d + d * t) m 1) := by
    intro a b t
    rw [hdp]
    have := rowW_sound (isLin X a b) (isLin X d d) (n := m + 1) t m 0 (by omega)
      (p := (pk X).of [1]) (P := fun _ => 1) ⟨[1], rfl, le_rfl, by simp, by simp⟩
    simpa using this
  have rowlp : ∀ a b : ℕ, ∀ w ∈ rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1]), LP X (m+1) w :=
    fun a b w h => (forall_lp (row a b 0) w h).mono (by omega)
  have rowlen : ∀ a b : ℕ, (rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1])).length = m + 1 :=
    fun a b => by rw [(row a b 0).length_eq, wts_length]
  have dot : ∀ a b : ℕ, ∀ q : Poly, q.length ≤ m + 1 →
      LP X (m+1) (dotP X q (rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1]))) := fun a b q hq =>
    ((dotP_sound (D := d + d * 0) (r := (a + b * 0) / d) (by field_simp; ring) q (row a b 0) hq).lp).mono (by omega)
  -- all rows
  have lps : ∀ (l : List ℕ) (a : ℕ), ∀ w ∈ allRows X (X ^ (m+1)) (rowTab X dp a l), LP X ((m+1) * l.length) w := by
    intro l
    induction l with
    | nil => simp [rowTab, allRows]
    | cons b l ih => intro a w hw; exact zip_lp (rowlp a b) (ih b) w (by simpa [rowTab, allRows] using hw)
  have lens : ∀ (l : List ℕ) (a : ℕ), l ≠ [] → (allRows X (X ^ (m+1)) (rowTab X dp a l)).length = m + 1 := by
    intro l
    have z : ∀ ws ss : List PK, (ss = [] ∨ ss.length = ws.length) → (zipShift X (X^(m+1)) ws ss).length = ws.length := by
      intro ws
      induction ws with
      | nil => intro ss _; cases ss <;> rfl
      | cons w ws ih =>
        intro ss h
        cases ss with
        | nil => rfl
        | cons s ss => simp only [zipShift, List.length_cons]; rw [ih ss (by right; simpa using h)]
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a _
      simp only [rowTab, allRows]
      rw [z, rowlen]
      by_cases h : l = []
      · subst h; left; rfl
      · right; rw [ih b h, rowlen]
  induction l generalizing a with
  | nil => exact absurd h1 (not_lt.mpr h0)
  | cons b l ih =>
    rcases lt_or_ge (d * r) (b : ℝ) with h | h
    · have bp : 0 < b - d * r := by linarith
      set t := (d * r - a) / (b - d * r) with ht
      have t0 : 0 ≤ t := div_nonneg (by linarith) bp.le
      have e : (a : ℝ) + b * t = (d + d * t) * r := by rw [ht]; field_simp; ring
      have R := row a b t
      rw [e] at R
      refine ⟨0, t, d + d * t, t0, by simp, by positivity, ?_, fun k B hB => ?_⟩
      · exact zip_zero R (lps l b)
      · simp only [rowTab, ballTab, List.mem_cons] at hB
        rcases hB with rfl | hB
        · have f : ∀ q : Poly, q.length ≤ m + 1 → LR X (m+1) ((b :: l).length + k) (0 + k) t
              (shf (X ^ ((m+1) * k)) (dotP X q (rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1]))))
              (1 * ((d + d * t) ^ m * ev q r)) := fun q hq =>
            (((dotP_sound rfl q R hq).shift k).mono (by rw [List.length_cons]; omega)).congr (by ring)
          exact ⟨1, zero_le_one, f _ g0, f _ g1, f _ g2⟩
        · have q : ∀ (l : List ℕ) (b k ρ : ℕ), ρ < k → ∀ B ∈ ballTab X (X ^ (m+1)) g (X ^ ((m+1) * k)) (rowTab X dp b l),
              LR X (m+1) (l.length + k) ρ t B.g0 0 ∧ LR X (m+1) (l.length + k) ρ t B.g1 0 ∧ LR X (m+1) (l.length + k) ρ t B.g2 0 := by
            intro l
            induction l with
            | nil => simp [rowTab, ballTab]
            | cons c l ih =>
              intro b k ρ hk B hB
              simp only [rowTab, ballTab, List.mem_cons] at hB
              rcases hB with rfl | hB
              · have f : ∀ q : Poly, q.length ≤ m + 1 → LR X (m+1) ((c :: l).length + k) ρ t
                    (shf (X ^ ((m+1) * k)) (dotP X q (rowW X ((pk X).of [Int.ofNat b, Int.ofNat c]) dp ((pk X).of [1])))) 0 :=
                  fun q hq => (LP.shift_lt (T := 1) (by rw [mul_one]; exact dot _ _ _ hq) hk).mono (by rw [List.length_cons]; omega)
                exact ⟨f _ g0, f _ g1, f _ g2⟩
              · rw [← pow_add, show (m+1) * k + (m+1) = (m+1) * (k+1) by ring] at hB
                have := ih c (k+1) ρ (by omega) B hB
                rwa [show l.length + (k+1) = (c :: l).length + k by rw [List.length_cons]; ring] at this
          rw [← pow_add, show (m+1) * k + (m+1) = (m+1) * (k+1) by ring] at hB
          have := q l b (k+1) (0 + k) (by omega) B hB
          rw [show l.length + (k+1) = (b :: l).length + k by rw [List.length_cons]; ring] at this
          exact ⟨0, le_rfl, this.1.congr (by ring), this.2.1.congr (by ring), this.2.2.congr (by ring)⟩
    · obtain
 ⟨ρ, t, D, t0, hρ, D0, H1, H2⟩ := ih b h (by simpa [lastN] using h1)
      refine ⟨ρ + 1, t, D, t0, by simpa using hρ, D0, ?_, fun k B hB => ?_⟩
      · refine zip_succ (rowlp a b) ?_ H1
        rw [rowlen, lens l b (by rintro rfl; simp at hρ)]
      · simp only [rowTab, ballTab, List.mem_cons] at hB
        rcases hB with rfl | hB
        · have f : ∀ q : Poly, q.length ≤ m + 1 → LR X (m+1) ((b :: l).length + k) (ρ + 1 + k) t
              (shf (X ^ ((m+1) * k)) (dotP X q (rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1])))) 0 := by
            intro q hq
            obtain ⟨p, p1, p2, p3⟩ := dot a b q hq
            have : LR X (m+1) 1 (ρ+1) t (dotP X q (rowW X ((pk X).of [Int.ofNat a, Int.ofNat b]) dp ((pk X).of [1]))) 0 :=
              ⟨p, p1, p2, by rwa [mul_one], lane_long t (p3.trans (by rw [Nat.mul_add]; omega))⟩
            exact (this.shift k).mono (by rw [List.length_cons]; omega)
          exact ⟨0, le_rfl, (f _ g0).congr (by ring), (f _ g1).congr (by ring), (f _ g2).congr (by ring)⟩
        · rw [← pow_add, show (m+1) * k + (m+1) = (m+1) * (k+1) by ring] at hB
          have := H2 (k+1) B hB
          rwa [show l.length + (k+1) = (b :: l).length + k by rw [List.length_cons]; ring,
            show ρ + (k+1) = ρ + 1 + k by ring] at this

/-! ### Lists of numbers as polynomials in `x` -/

def evR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | v :: l, x => v + x * evR l x

def addL : List ℝ → List ℝ → List ℝ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

theorem evR_addL (p q : List ℝ) (x : ℝ) : evR (addL p q) x = evR p x + evR q x := by
  induction p generalizing q with
  | nil => simp [addL, evR]
  | cons a p ih => cases q with
    | nil => simp [addL, evR]
    | cons b q => simp only [addL, evR, ih]; ring

theorem addL_length (p q : List ℝ) : (addL p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addL]
  | cons a p ih => cases q with
    | nil => simp [addL]
    | cons b q => simp only [addL, List.length_cons, ih]; omega

section
variable {X : ℤ} {n T ρ : ℕ} {t : ℝ}

theorem yadd_lr {p q : List PK} {u v : List ℝ} (hp : List.Forall₂ (LR X n T ρ t) p u)
    (hq : List.Forall₂ (LR X n T ρ t) q v) : List.Forall₂ (LR X n T ρ t) (yadd X p q) (addL u v) := by
  induction hp generalizing q v with
  | nil => simpa [yadd, addL] using hq
  | @cons a u p us h h' ih =>
    cases hq with
    | nil => simpa [yadd, addL] using List.Forall₂.cons h h'
    | cons g g' => exact .cons (h.add g) (ih g')

theorem cellM_sound {v : ℝ × ℝ × ℝ} {x : ℝ} {a b e : ℕ} (h0 : (a : ℝ) ≤ e * x) (h1 : e * x ≤ b)
    (hg : 0 ≤ v.1 + v.2.1 * x + v.2.2 * x ^ 2) (mu : List (ℕ × ℕ × ℕ)) (S : List Ball)
    (hS : ∀ B ∈ S, BR X n T ρ t v B) :
    ∃ vs, List.Forall₂ (LR X n T ρ t) (cellM X a b e S mu) vs ∧ vs.length ≤ 4 ∧ evR vs x ≤ 0 := by
  induction mu generalizing S with
  | nil => exact ⟨[0, 0, 0, 0], by simp [cellM, LR.nil], le_rfl, by simp [evR]⟩
  | cons m mu ih =>
    obtain ⟨s, u, w⟩ := m
    have hS' : ∀ B ∈ S.drop s, BR X n T ρ t v B := fun B hB => hS B (List.mem_of_mem_drop hB)
    simp only [cellM]
    generalize S.drop s = S' at hS'
    cases S' with
    | nil => exact ⟨[], .nil, by simp, by simp [evR]⟩
    | cons g S' =>
      obtain ⟨vs, i1, i2, i3⟩ := ih S' fun B hB => hS' B (by simp [hB])
      obtain ⟨θ, θ0, k0, k1, k2⟩ := hS' g (by simp)
      refine ⟨_, yadd_lr (.cons (k0.smul _) (.cons ((k1.smul _).add (k0.smul _)) (.cons ((k2.smul _).add (k1.smul _))
        (.cons (k2.smul _) .nil)))) i1, by rw [addL_length]; simpa using i2, ?_⟩
      rw [evR_addL]
      simp only [evR, Int.subNatNat_eq_coe]
      push_cast
      have k : 0 ≤ θ * ((u : ℝ) * (b - e * x) + w * (e * x - a)) * (v.1 + v.2.1 * x + v.2.2 * x ^ 2) := by
        have : (0 : ℝ) ≤ b - e * x := by linarith
        have : (0 : ℝ) ≤ e * x - a := by linarith
        positivity
      nlinarith

end

end T21.Two

