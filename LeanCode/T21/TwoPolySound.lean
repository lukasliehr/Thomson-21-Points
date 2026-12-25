import T21.TwoPoly
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-! Soundness of the operations of `TwoPoly.lean`. -/
noncomputable section
namespace T21.Two

def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * ev p x

@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (a : ℤ) (p : Poly) (x : ℝ) : ev (a :: p) x = a + x * ev p x := rfl

theorem ev_add (p q : Poly) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih, Int.cast_add]; ring

theorem ev_smul (c : ℤ) (p : Poly) (x : ℝ) : ev (smul c p) x = c * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp only [smul, ev_cons, ih, Int.cast_mul]; ring

theorem ev_mul (p q : Poly) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih, Int.cast_zero]; ring

theorem ev_sub (p q : Poly) (x : ℝ) : ev (sub p q) x = ev p x - ev q x := by
  simp only [sub, ev_add, ev_smul]; push_cast; ring

theorem der_cons (a : ℤ) (p : Poly) (x : ℝ) : ev (der (a :: p)) x = ev p x + x * ev (der p) x := by
  cases p with
  | nil => simp [der]
  | cons b p => rw [der, ev_add, ev_cons 0, Int.cast_zero, zero_add]

theorem ev_der (p : Poly) (x : ℝ) : HasDerivAt (ev p) (ev (der p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x 0
  | cons a p ih =>
    have h := ((hasDerivAt_id' x).mul ih).const_add (a : ℝ)
    exact HasDerivAt.congr_deriv (f := ev (a :: p)) h (by rw [der_cons]; ring)

theorem ev_zero {p : Poly} (h : isZero p = true) (x : ℝ) : ev p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev_cons, h.1, ih h.2]; simp

theorem hom_snd (A B p : Poly) (x : ℝ) : ev (hom A B p).2 x = ev B x ^ p.length := by
  induction p with
  | nil => simp [hom]
  | cons c l ih => simp only [hom, ev_mul, ih, List.length_cons]; ring

theorem hom_fst (A B p : Poly) (x : ℝ) {y : ℝ} (h : ev A x = ev B x * y) :
    ev (hom A B p).1 x = ev B x ^ p.length * ev p y := by
  induction p with
  | nil => simp [hom]
  | cons c l ih =>
    simp only [hom, ev_add, ev_smul, ev_mul, ih, hom_snd, List.length_cons, ev_cons, h]; ring

theorem ev_nonneg {p : Poly} (h : (p.all fun c => decide (0 ≤ c)) = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ev p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg h.1) (mul_nonneg hx (ih h.2))

theorem ev_pos {p : Poly} (h : posList p = true) {x : ℝ} (hx : 0 ≤ x) : 0 < ev p x := by
  cases p with
  | nil => simp [posList] at h
  | cons a p =>
    simp only [posList, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1) (mul_nonneg hx (ev_nonneg h.2 hx))

theorem posCuts_sound (p : Poly) {d : ℤ} (hd : 0 < d) (a : ℤ) (l : List ℤ)
    (h : posCuts p d a l = true) {x : ℝ} (h0 : (a : ℝ) ≤ d * x) (h1 : d * x ≤ last a l) :
    0 < ev p x := by
  have d0 : (0 : ℝ) < d := Int.cast_pos.mpr hd
  induction l generalizing a with
  | nil =>
    have e : (a : ℝ) = d * x := le_antisymm h0 h1
    have k := ev_pos h le_rfl
    rw [hom_fst [a] [d] p 0 (y := x) (by simp [e])] at k
    simp only [ev_cons, ev_nil, mul_zero, add_zero] at k
    exact pos_of_mul_pos_right k (by positivity)
  | cons b l ih =>
    simp only [posCuts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hp, hl⟩ := h
    rcases lt_or_ge (d * x) (b : ℝ) with g | g
    · have hy : 0 ≤ (d * x - a) / (b - d * x) := div_nonneg (by linarith) (by linarith)
      have k := ev_pos hp hy
      rw [hom_fst [a, b] [d, d] p _ (y := x) (by
        have : (b : ℝ) - d * x ≠ 0 := by linarith
        simp only [ev_cons, ev_nil]; field_simp; ring)] at k
      have q : 0 < ev [d, d] ((d * x - a) / (b - d * x)) := by
        simp only [ev_cons, ev_nil]; positivity
      exact pos_of_mul_pos_right k (by positivity)
    · exact ih b hl g h1

end T21.Two
