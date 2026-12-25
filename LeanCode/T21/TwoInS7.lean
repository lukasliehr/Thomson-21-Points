import T21.TwoInS4
import T21.TwoInS5
import T21.TwoInS6
import T21.TwoInCd
import T21.TwoInCn0
import T21.TwoInCn1
import T21.TwoInCn2
import T21.TwoInCn3

/-! The fields `two` and `one` of `Inn.Sound` for the certificate. The trees of `two` have empty leaves for `s' < s`. -/
noncomputable section
namespace T21.Two
open Finset Zonal

def highOk (a _ b _ : ℤ) (_ : InCell) : Bool := decide (780 ≤ a ∧ 780 ≤ b)
def leftOk (_ _ _ _ : ℤ) (c : InCell) : Bool := decide (0 ≤ c.x₀)

theorem two_tree (g : inn.D.Good) (o : inn.Ok) {T : Tree} {a a' b b' : ℤ} (h : T.ok inn.nOk a a' b b' = true) (h2 : T.ok highOk a a' b b' = true)
    {s s' t k : ℝ} (le : s ≤ s') (s0 : (a : ℝ) ≤ 1000 * s) (s1 : 1000 * s < a') (t0 : (b : ℝ) ≤ 1000 * s') (t1 : 1000 * s' < b')
    (h0 : 0.5 ≤ t) (h1 : t < 0.82) (e1 : 2 * s^2 ≤ 1 + t) (e2 : 2 * s'^2 ≤ 1 + t) (k1 : k ≤ 0.92) (g0 : 0 ≤ s * s' - (1 + t) / 2 * k)
    (g1 : (s * s' - (1 + t) / 2 * k)^2 = ((1 + t) / 2 - s^2) * ((1 + t) / 2 - s'^2)) :
    inn.chiR s t + inn.chiR s' t ≤ -∑ n ∈ Icc 1 15, rhoR inn.D n * (inn.u n s * inn.u n s' * P n k) := by
  obtain ⟨c, a, a', b, b', h, s0, s1, t0, t1⟩ := box_tree T a a' b b' (T.ok_and _ _ _ _ h h2) (Or.inr (by linarith)) s0 s1 t0 t1
  simp only [Bool.and_eq_true, highOk, decide_eq_true_eq] at h
  obtain ⟨h, a0, b0⟩ := h
  exact two_ok g o h a0 b0 s0 s1 t0 t1 h0 h1 e1 e2 k1 g0 g1

theorem two_high : (((innN0.ok highOk 780 797 780 916 && innN1.ok highOk 797 814 780 916) &&
    (innN2.ok highOk 814 848 780 916 && innN3.ok highOk 848 916 780 916))) = true := by decide +kernel

theorem two_le (g : inn.D.Good) (o : inn.Ok) {s s' t k : ℝ} (le : s ≤ s') (s0 : 0.78 ≤ s) (s1 : s' < 0.916)
    (h0 : 0.5 ≤ t) (h1 : t < 0.82) (e1 : 2 * s^2 ≤ 1 + t) (e2 : 2 * s'^2 ≤ 1 + t) (k1 : k ≤ 0.92) (g0 : 0 ≤ s * s' - (1 + t) / 2 * k)
    (g1 : (s * s' - (1 + t) / 2 * k)^2 = ((1 + t) / 2 - s^2) * ((1 + t) / 2 - s'^2)) :
    inn.chiR s t + inn.chiR s' t ≤ -∑ n ∈ Icc 1 15, rhoR inn.D n * (inn.u n s * inn.u n s' * P n k) := by
  have q := two_high
  simp only [Bool.and_eq_true] at q
  obtain ⟨⟨q0, q1⟩, q2, q3⟩ := q
  rcases lt_or_ge s 0.797 with c | c
  · exact two_tree g o inn_n0 q0 le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h0 h1 e1 e2 k1 g0 g1
  rcases lt_or_ge s 0.814 with c | c
  · exact two_tree g o inn_n1 q1 le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h0 h1 e1 e2 k1 g0 g1
  rcases lt_or_ge s 0.848 with c | c
  · exact two_tree g o inn_n2 q2 le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h0 h1 e1 e2 k1 g0 g1
  · exact two_tree g o inn_n3 q3 le (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h0 h1 e1 e2 k1 g0 g1

theorem inn_two (g : inn.D.Good) (o : inn.Ok) (s s' t k : ℝ) (s0 : 0.78 ≤ s) (s1 : s < 0.916) (s0' : 0.78 ≤ s') (s1' : s' < 0.916)
    (h0 : 0.5 ≤ t) (h1 : t < 0.82) (e1 : 2 * s^2 ≤ 1 + t) (e2 : 2 * s'^2 ≤ 1 + t) (k1 : k ≤ 0.92) (g0 : 0 ≤ s * s' - (1 + t) / 2 * k)
    (g1 : (s * s' - (1 + t) / 2 * k)^2 = ((1 + t) / 2 - s^2) * ((1 + t) / 2 - s'^2)) :
    inn.chiR s t + inn.chiR s' t ≤ -∑ n ∈ Icc 1 15, rhoR inn.D n * (inn.u n s * inn.u n s' * P n k) := by
  rcases le_total s s' with c | c
  · exact two_le g o c s0 s1' h0 h1 e1 e2 k1 g0 g1
  · have := two_le g o c s0' s1 h0 h1 e2 e1 k1 (by linarith) (by rw [mul_comm s' s, g1]; ring)
    rw [add_comm]
    refine this.trans_eq (congrArg _ (sum_congr rfl fun n _ => by ring))

theorem one_left : (innG.ok leftOk 500 820 0 1 && (innG.full && decide (0 < inn.c))) = true := by decide +kernel

theorem inn_one (g : inn.D.Good) (o : inn.Ok) (s t : ℝ) (s0 : 0.78 ≤ s) (s1 : s < 0.916) (h0 : 0.5 ≤ t) (h1 : t < 0.82) (e1 : 2 * s^2 ≤ 1 + t) :
    0 ≤ inn.baseR / 6 + inn.phiR + inn.chiR s t + inn.psiR s / 2 + inn.oppR t / 2 + inn.tauR t + inn.cR * (2 * xinc s t - 1) -
      ∑ n ∈ Icc 1 15, rhoR inn.D n * (inn.u n s * inn.cp n t s s) - 17 / 2 * inn.u 0 s - (∑ n ∈ Icc 1 15, rhoR inn.D n * inn.u n s^2) / 4 -
      (∑ n ∈ Icc 1 15, rhoR inn.D n * (inn.el n * inn.u n s * P n s)) / 2 := by
  have q := one_left
  simp only [Bool.and_eq_true, decide_eq_true_eq] at q
  obtain ⟨q0, q1, q2⟩ := q
  obtain ⟨c, a, a', b, b', h, t0, t1, _, _⟩ := box_tree (A := 1000 * t) (B := 0) innG 500 820 0 1 (innG.ok_and _ _ _ _ inn_g q0) (Or.inl q1)
    (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by norm_num)
  simp only [Bool.and_eq_true, leftOk, decide_eq_true_eq] at h
  exact one_ok g o q2 h.1 h.2 s0 s1 t0 t1 h0 h1 e1

end T21.Two
#print axioms T21.Two.inn_two
#print axioms T21.Two.inn_one
