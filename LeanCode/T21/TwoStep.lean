import T21.TwoSideSound

/-! Three marks in a supporting plane between two certified nodes. -/
noncomputable section
namespace T21.Two
open Finset
open scoped RealInnerProductSpace

/-- `s0` is the separation. The numerical conditions for the interval between the lower node `Db` and the upper node `Da`: the angle step
is at most `d`, the loss `q` is covered, and the bounds `E` of the pairs are large enough. -/
def stepOK (Da Db : Node) (s0 c d q : ℚ) (Ea da aa Eb db ab : ℤ) : Bool :=
  decide (Da.lam = Db.lam ∧ Da.lam ≤ 0 ∧ -Da.lam * 10 ≤ 2^60 ∧ Da.rc = Db.rc ∧ Da.d = Db.d ∧ Da.N ≤ 2 * Da.σ ∧
    Db.N ≤ 2 * Db.σ ∧ 25 * Db.σ ≤ 16 * Db.N ∧ 0 < da ∧ 0 < aa ∧ 0 < db ∧ 0 < ab) &&
  (decide ((Db.h : ℚ) / Db.N < Da.h / Da.N ∧ (Da.h : ℚ) / Da.N ≤ Db.ζ / Db.N ∧ 0 ≤ c ∧ 72/125 ≤ s0) &&
  (decide ((Db.σ : ℚ) / Db.N * (Da.h / Da.N) - Db.h / Db.N * (Da.σ / Da.N) ≤ 1/2 ∧
    (Db.σ : ℚ) / Db.N * (Da.h / Da.N) - Db.h / Db.N * (Da.σ / Da.N) ≤
      d * (1 - ((Db.σ : ℚ) / Db.N * (Da.h / Da.N) - Db.h / Db.N * (Da.σ / Da.N))^2) ∧ (Da.rc : ℚ) / Da.d + d ≤ s0) &&
  (decide (((aa : ℚ) / da)^2 * (Db.σ / Db.N)^2 ≤ c^2 ∧ ((ab : ℚ) / db)^2 * (Db.σ / Db.N)^2 ≤ c^2) &&
  decide ((1 + 2*d/((Da.rc : ℚ) / Da.d))^3 * (2 + -Da.lam / 2^60 * (264/25 + 384/25/((Da.rc : ℚ) / Da.d))) * d^2 ≤ 8 * q ∧
    q ≤ Da.q / 2^60 ∧ q ≤ Db.q / 2^60 ∧ 15/2 * d^2 < 3 * (Ea / 2^20) ∧ 15/2 * d^2 < 3 * (Eb / 2^20)))))

theorem FreeOk.q_mono {N : ℕ} {g : ℕ → ℕ → ℝ} {lam H s m q q' Z ρ : ℝ} (f : FreeOk N g lam H s m q Z ρ) (h : q' ≤ q) (r0 : 0 < ρ) :
    FreeOk N g lam H s m q' Z ρ := fun z X r a b c e => by
  have := f z X r a b c e
  have k : 0 ≤ r⁻¹^3 := by have := r0.trans_le c; positivity
  have := mul_le_mul_of_nonneg_right h k
  linarith

theorem colsOK_of {S P0 P1 : ℤ} {D : Node} {t : List ℕ} {E d a : ℤ} {l : List ℤ} (h : sideOK S P0 P1 D t E d a l = true) :
    colsOK D = true := by
  simp only [sideOK, Bool.and_eq_true] at h; exact h.1

theorem step {Y : Config} (hY : minimizes Y) (hU : energy Y ≤ U) {s0 : ℚ} (sep : ∀ i j, i ≠ j → (s0 : ℝ) ≤ ‖Y i - Y j‖)
    {n : V} (hn : ‖n‖ = 1) (a : Fin 3 → Label) (inj : Function.Injective a) {H : ℝ} (top : ∀ l, ⟪n, Y l⟫ ≤ H)
    (ha : ∀ j, ⟪n, Y (a j)⟫ = H) {c d q : ℚ} (side : ∀ j, (c : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖) {Da Db : Node}
    (na : NodeOK Da) (nb : NodeOK Db) {ta tb : List ℕ} {Ea da aa Eb db ab : ℤ} {la lb : List ℤ}
    (sa : sideOK serS (serP.headD 0) (sumI serP) Da ta Ea da aa la = true)
    (sb : sideOK serS (serP.headD 0) (sumI serP) Db tb Eb db ab lb = true)
    (st : stepOK Da Db s0 c d q Ea da aa Eb db ab = true) (h0 : (Db.h : ℝ) / Db.N ≤ H) (h1 : H ≤ Da.h / Da.N) : False := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at st
  obtain ⟨⟨l1, l2, l3, r1, r2, s1, s2, s3, da0, aa0, db0, ab0⟩, ⟨g1, g2, c0, s72⟩, ⟨g3, g4, g5⟩, ⟨x1, x2⟩, q1, q2, q3, f1, f2⟩ := st
  have ga := geo_sound na.1
  have gb := geo_sound nb.1
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, -, -, -, -, a13⟩ := ga
  obtain ⟨b1, b2, b3, b4, b5, b6, -, b8, -, -, -, -, b13⟩ := gb
  have Na : (0 : ℝ) < Da.N := by exact_mod_cast a3
  have Nb : (0 : ℝ) < Db.N := by exact_mod_cast b3
  have σb : (0 : ℝ) < Db.σ := by exact_mod_cast b2
  have a1' : (Da.h : ℝ)^2 + (Da.σ:ℝ)^2 = (Da.N:ℝ)^2 := by exact_mod_cast a1
  have b1' : (Db.h : ℝ)^2 + (Db.σ:ℝ)^2 = (Db.N:ℝ)^2 := by exact_mod_cast b1
  have ρ0 : (0 : ℝ) < (Da.rc : ℝ) / Da.d := by
    have : (0 : ℝ) < Da.rc := by exact_mod_cast a8
    have : (0 : ℝ) < Da.d := by exact_mod_cast a6
    positivity
  have fa := ((node_sound na).mono (N := 15) (by have := colsOK_of sa; simp only [colsOK, Bool.and_eq_true, Nat.blt_eq] at this; omega)
    (fun l h k => gN_zero (colsOK_of sa) (.inl h) k)).q_mono (q' := q) (by exact_mod_cast q2) ρ0
  have fb := ((node_sound nb).mono (N := 15) (by have := colsOK_of sb; simp only [colsOK, Bool.and_eq_true, Nat.blt_eq] at this; omega)
    (fun l h k => gN_zero (colsOK_of sb) (.inl h) k)).q_mono (q' := q) (by exact_mod_cast q3) (by rw [← r1, ← r2]; exact ρ0)
  have pa := side_sound a13 sa aa0 (Xm := 1 - ((aa : ℝ) / da)^2 / 2) (by linarith)
  have pb := side_sound b13 sb ab0 (Xm := 1 - ((ab : ℝ) / db)^2 / 2) (by linarith)
  rw [← l1, ← r1, ← r2] at fb
  rw [← l1] at pb
  have lam0 : (Da.lam : ℝ) ≤ 0 := by exact_mod_cast l2
  have lam1 : -(Da.lam : ℝ) * 10 ≤ 2^60 := by exact_mod_cast l3
  have sb2 : (0 : ℝ) < 2 * ((Db.σ : ℝ) / Db.N)^2 := by positivity
  have xx : ∀ y : ℝ, y^2 * ((Db.σ : ℝ) / Db.N)^2 ≤ (c : ℝ)^2 → 1 - (c : ℝ)^2 / (2 * ((Db.σ : ℝ) / Db.N)^2) ≤ 1 - y^2 / 2 := by
    intro y hy
    have : y^2 / 2 ≤ (c : ℝ)^2 / (2 * ((Db.σ : ℝ) / Db.N)^2) := by rw [le_div_iff₀ sb2]; linarith
    linarith
  have g3' := (Rat.cast_le (K := ℝ)).mpr g3
  have g4' := (Rat.cast_le (K := ℝ)).mpr g4
  have g5' := (Rat.cast_le (K := ℝ)).mpr g5
  have q1' := (Rat.cast_le (K := ℝ)).mpr q1
  have f1' := (Rat.cast_lt (K := ℝ)).mpr f1
  have f2' := (Rat.cast_lt (K := ℝ)).mpr f2
  push_cast at g3' g4' g5' q1' f1' f2'
  have s72' := (Rat.cast_le (K := ℝ)).mpr s72
  push_cast at s72'
  refine no_three hY hU hn a inj top ha sep s72' side (by exact_mod_cast c0) (ser_le hY.1)
    (tv_nonneg ta) (tv_nonneg tb) (wv_ok (colsOK_of sa) (colsOK_of sb)) (L := -Da.lam / 2^60) (d := d) (ρ := (Da.rc : ℝ) / Da.d) (q := q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0 h1 ?_ ?_ ?_ ?_ ρ0 ?_ (xx _ ?_) (xx _ ?_) fa fb pa pb ?_ ?_ ?_
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg lam0 (by positivity)), neg_div]
  · rw [div_le_iff₀ (by positivity)]; linarith
  · have : (0 : ℝ) ≤ Db.h := by exact_mod_cast b4
    positivity
  · exact_mod_cast g1
  · rw [le_div_iff₀ Na]; have : (Da.N : ℝ) ≤ 2 * Da.σ := by exact_mod_cast s1
    linarith
  · field_simp; linarith
  · rw [le_div_iff₀ Nb]; have : (Db.N : ℝ) ≤ 2 * Db.σ := by exact_mod_cast s2
    linarith
  · field_simp; linarith
  · rw [div_le_iff₀ Nb]; have : 25 * (Db.σ : ℝ) ≤ 16 * Db.N := by exact_mod_cast s3
    linarith
  · refine h1.trans (div_le_div_of_nonneg_right ?_ Na.le); exact_mod_cast a5
  · refine h1.trans ?_; exact_mod_cast g2
  · exact g3'
  · exact g4'
  · exact g5'
  · exact_mod_cast x1
  · exact_mod_cast x2
  · exact q1'
  · exact f1'
  · exact f2'

end T21.Two
