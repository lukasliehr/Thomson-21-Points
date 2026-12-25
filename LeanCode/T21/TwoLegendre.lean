import T21.TwoLegendreTable
import T21.TwoPolySound
import T21.Harmonic

/-! The table of `TwoLegendreTable.lean` contains the polynomials `Zonal.P`. -/
noncomputable section
namespace T21.Two
open Zonal

theorem D_deriv_all (n k : ℕ) (x : ℝ) : HasDerivAt (D n k) (D n (k+1) x) x := by
  rcases Nat.lt_or_ge n k with h | h
  · have e : D n k = fun _ => 0 := funext (D_hi h)
    rw [e, D_hi (by omega)]; exact hasDerivAt_const x 0
  · exact D_deriv h x

/-- The derivatives in the table are proportional to those of `P n`. -/
theorem legSteps_sound (n m k : ℕ) (hk : m + k = n) (q0 : Poly)
    (h : legSteps n m k q0 (der q0) = true) :
    ∃ c : ℝ, ∀ x, D n k x = c * ev q0 x ∧ D n (k+1) x = c * ev (der q0) x := by
  induction m generalizing k q0 with
  | zero =>
    obtain rfl : k = n := by omega
    simp only [legSteps, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, h1, h2⟩ := h
    cases q0 with
    | nil => simp at h0
    | cons a t =>
      obtain rfl : t = [] := by simpa using h1
      have a0 : (a : ℝ) ≠ 0 := by
        have : (0 : ℤ) < a := by simpa using h0
        exact_mod_cast this.ne'
      refine ⟨top k k / a, fun x => ⟨?_, ?_⟩⟩
      · rw [D_eq_top]; simp [a0]
      · rw [D_hi (Nat.lt_succ_self k), ev_zero h2, mul_zero]
  | succ m ih =>
    simp only [legSteps, Bool.and_eq_true] at h
    obtain ⟨c, hc⟩ := ih (k+1) (by omega) (der q0) (by exact_mod_cast h.2)
    refine ⟨c, fun x => ⟨?_, (hc x).1⟩⟩
    have z := ev_zero h.1 x
    simp only [ev_sub, ev_smul, ev_mul, ev_cons, ev_nil] at z
    push_cast at z
    have kn : k < n := by omega
    rw [D_step kn, (hc x).1, (hc x).2, div_eq_iff (μ_pos kn).ne', μ]
    linear_combination (-c) * z

theorem legAll_sound (n : ℕ) (l : List Poly) (h : legAll n l = true) (i : ℕ) (hi : i < l.length)
    (x : ℝ) : ev l[i] x = 2097152 * P (n + i) x := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons q l ih =>
    simp only [legAll, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      obtain ⟨c, hc⟩ := legSteps_sound n n 0 (by omega) q (by exact_mod_cast h.2.1)
      have one : ev q 1 = 2097152 := by
        have e := hom_fst [1] [1] q 0 (y := 1) (by simp)
        have b : ev (hom [1] [1] q).1 0 = ((hom [1] [1] q).1.headD 0 : ℤ) := by
          cases (hom [1] [1] q).1 <;> simp
        rw [b, h.1] at e; simpa using e.symm
      have p := (hc 1).1
      rw [D_one (Nat.zero_le n), one] at p
      have t : top n 0 = 1 := by simp [top]
      have c1 : c = 1 / 2097152 := by rw [t] at p; linarith
      have g := (hc x).1
      simp only [List.getElem_cons_zero, add_zero]
      rw [P, g, c1]; ring
    | succ i =>
      have g := ih (n + 1) h.2.2 i (by simpa using hi)
      simpa [add_assoc, add_comm 1 i] using g

theorem leg_length : leg.length = 22 := rfl

theorem leg_eq (i : ℕ) (hi : i < 22) (x : ℝ) :
    ev (leg[i]'(by rw [leg_length]; exact hi)) x = 2097152 * P i x := by
  have h := legAll_sound 0 leg legAll_ok i (by rw [leg_length]; exact hi) x
  simpa using h

/-- `∑ c_l P_l`. -/
def ser (c : List ℤ) (x : ℝ) : ℝ := ∑ l ∈ Finset.range c.length, (c.getD l 0 : ℝ) * P l x

private theorem lin_aux (c : List ℤ) (ps : List Poly) (n : ℕ) (x : ℝ) (h : c.length ≤ ps.length)
    (hp : ∀ i (hi : i < ps.length), ev ps[i] x = 2097152 * P (n + i) x) :
    ev (lin c ps) x = 2097152 * ∑ l ∈ Finset.range c.length, (c.getD l 0 : ℝ) * P (n + l) x := by
  induction c generalizing ps n with
  | nil => simp [lin]
  | cons a c ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      have h0 := hp 0 (by simp)
      have t := ih ps (n + 1) (by simpa using h) (fun i hi => by
        have := hp (i + 1) (by simpa using hi)
        simpa [add_assoc, add_comm 1 i] using this)
      simp only [List.getElem_cons_zero, add_zero] at h0
      rw [lin, ev_add, ev_smul, h0, t, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, add_assoc, add_comm 1]
      ring

theorem ev_lin (c : List ℤ) (h : c.length ≤ 22) (x : ℝ) : ev (lin c leg) x = 2097152 * ser c x := by
  have e := lin_aux c leg 0 x (by rw [leg_length]; exact h) (fun i hi => by
    simpa using leg_eq i (by rw [leg_length] at hi; exact hi) x)
  simpa [ser] using e

end T21.Two
