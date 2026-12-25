import T21.TwoGramTable
import T21.TwoMarks

/-! The Gram table contains the products of the shifts. -/
noncomputable section
namespace T21.Two
open Finset Zonal

theorem ev_tpow (n : ℕ) (p : Poly) (x : ℝ) : ev (tpow n p) x = (1 - x ^ 2) ^ n * ev p x := by
  induction n with
  | zero => simp [tpow]
  | succ n ih => rw [tpow, ev_mul, ih]; simp only [ev_cons, ev_nil]; push_cast; ring

theorem gramChk_sound {l : ℤ} {q : Poly} {k j : ℕ} {g : Poly} (h : gramChk l q k j g = true) {t θ : ℝ}
    (hc : Real.cos θ = t) :
    ev g t = 2 * Real.sin θ ^ (k + j) * (ev (sameP l q k j).1 1 + cv (crossP l q k j) θ) := by
  have s2 : 1 - t ^ 2 = Real.sin θ ^ 2 := by have := Real.sin_sq_add_cos_sq θ; rw [hc] at this; linarith
  have c1 : (((hom [1] [1] (sameP l q k j).1).1.headD 0 : ℤ) : ℝ) = ev (sameP l q k j).1 1 := by
    have a := hom_fst [1] [1] (sameP l q k j).1 0 (y := 1) (by simp)
    simp only [ev_cons, ev_nil, mul_zero, add_zero, Int.cast_one, one_pow, one_mul] at a
    rw [← a]
    cases (hom [1] [1] (sameP l q k j).1).1 <;> simp
  simp only [gramChk] at h
  split_ifs at h with e
  · simp only [Bool.and_eq_true] at h
    have z := ev_zero h.1 t
    have g0 := ev_zero h.2 t
    rw [ev_sub, ev_smul, ev_tpow, ev_add, ev_cons, ev_nil, mul_zero, add_zero, c1, s2, ← pow_mul] at g0
    rw [show 2 * ((k + j) / 2) = k + j by omega] at g0
    rw [cv, hc, z]; push_cast at g0; linarith
  · simp only [Bool.and_eq_true] at h
    have z := ev_zero h.1 t
    have g0 := ev_zero h.2 t
    rw [ev_add, ev_cons, ev_nil, mul_zero, add_zero, c1] at z
    rw [ev_sub, ev_smul, ev_tpow, s2, ← pow_mul] at g0
    rw [show 2 * ((k + j + 1) / 2) = k + j + 1 by omega, pow_succ] at g0
    rw [cv, hc, ← add_assoc, z]; push_cast at g0; linarith

theorem gramAll_sound (l : ℕ) (qs : List Poly) (gs : List GramRow) (h : gramAll l qs gs = true)
    (i : ℕ) (hi : i < gs.length) (d : GramRow) (k j : ℕ) (hk : k < 4) (hj : j < 4) :
    gramChk ((l + i : ℕ) : ℤ) (qs.getD i []) k j ((gs.getD i d).get k j) = true := by
  induction gs generalizing l qs i with
  | nil => simp at hi
  | cons g gs ih =>
    cases qs with
    | nil => simp [gramAll] at h
    | cons q qs =>
      simp only [gramAll, Bool.and_eq_true] at h
      cases i with
      | zero =>
        have a := h.1
        simp only [gramRowChk, List.all_eq_true] at a
        have b := a k (by simp; omega) j (by simp; omega)
        simpa using b
      | succ i =>
        have a := ih (l + 1) qs (by push_cast; exact h.2) i (by simpa using hi)
        rw [List.getD_cons_succ, List.getD_cons_succ, show l + (i + 1) = l + 1 + i by omega]
        exact a

theorem gramTab_length : gramTab.length = 15 := rfl

theorem gramTab_sound (i : ℕ) (hi : i < 15) (d : GramRow) (k j : ℕ) (hk : k < 4) (hj : j < 4) {t θ : ℝ}
    (hc : Real.cos θ = t) :
    ev ((gramTab.getD i d).get k j) t = 2097152 * gram (i + 1) (leg.getD (i + 1) []) θ k j := by
  have a := gramAll_sound 1 leg.tail gramTab gram_ok i (by rw [gramTab_length]; exact hi) d k j hk hj
  rw [gramChk_sound a hc, gram, show leg.tail.getD i [] = leg.getD (i + 1) [] by cases leg <;> simp,
    add_comm 1 i]
  ring

end T21.Two
