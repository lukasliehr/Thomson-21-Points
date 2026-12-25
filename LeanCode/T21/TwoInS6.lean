import T21.TwoInS3
import T21.TwoInCp0
import T21.TwoInCp1
import T21.TwoInCp2
import T21.TwoInCp3

/-! The field `opp` of `Inn.Sound` for the certificate: the cells of the four trees. -/
noncomputable section
namespace T21.Two
open Finset Zonal

/-- Two conditions on the leaves of a subdivision. -/
theorem Tree.ok_and {f g : ℤ → ℤ → ℤ → ℤ → InCell → Bool} : ∀ (T : Tree) (a a' b b' : ℤ), T.ok f a a' b b' = true → T.ok g a a' b b' = true →
    T.ok (fun a a' b b' c => f a a' b b' c && g a a' b b' c) a a' b b' = true
  | .leaf c, a, a', b, b', h, k => by simp only [Tree.ok] at h k ⊢; rw [h, k]; rfl
  | .none, _, _, _, _, h, _ => h
  | .sA m l r, a, a', b, b', h, k => by
    simp only [Tree.ok, Bool.and_eq_true] at h k ⊢
    exact ⟨l.ok_and _ _ _ _ h.1 k.1, r.ok_and _ _ _ _ h.2 k.2⟩
  | .sB m l r, a, a', b, b', h, k => by
    simp only [Tree.ok, Bool.and_eq_true] at h k ⊢
    exact ⟨l.ok_and _ _ _ _ h.1 k.1, r.ok_and _ _ _ _ h.2 k.2⟩

/-- The cell lies in the unit square. -/
def unitOk (a a' b b' : ℤ) (_ : InCell) : Bool := decide (0 ≤ a ∧ 0 ≤ b ∧ a' ≤ 1000 ∧ b' ≤ 1000)

theorem opp_tree (g : inn.D.Good) (o : inn.Ok) {T : Tree} {a a' b b' : ℤ} (h : T.ok inn.pOk a a' b b' = true) (k : T.ok unitOk a a' b b' = true)
    (fu : T.full = true) {s t h' : ℝ} (s0 : (a : ℝ) ≤ 1000 * s) (s1 : 1000 * s < a') (t0 : (b : ℝ) ≤ 1000 * t) (t1 : 1000 * t < b')
    (g1 : (s * t - h')^2 ≤ (1 - s^2) * (1 - t^2)) (g0 : 0 ≤ s * t - h') (g2 : 0.8649 * ((1 - s^2) * (1 - t^2)) ≤ (s * t - h')^2) :
    inn.psiR s + inn.oppR t ≤ -∑ n ∈ Icc 1 15, rhoR inn.D n * (inn.u n s * inn.cp n t h' s) := by
  obtain ⟨c, a, a', b, b', h, s0, s1, t0, t1⟩ := box_tree T a a' b b' (T.ok_and _ _ _ _ h k) (Or.inl fu) s0 s1 t0 t1
  simp only [Bool.and_eq_true, unitOk, decide_eq_true_eq] at h
  obtain ⟨h, a0, b0, a1, b1⟩ := h
  have a2 : (a' : ℝ) ≤ 1000 := by exact_mod_cast a1
  have b2 : (b' : ℝ) ≤ 1000 := by exact_mod_cast b1
  exact opp_ok g o h a0 b0 s0 s1 t0 t1 (by linarith) (by linarith) g1 g0 g2 a1 b1

theorem opp_unit : (((innP0.ok unitOk 780 814 500 820 && innP0.full) && (innP1.ok unitOk 814 848 500 820 && innP1.full)) &&
    ((innP2.ok unitOk 848 882 500 820 && innP2.full) && (innP3.ok unitOk 882 916 500 820 && innP3.full))) = true := by decide +kernel

theorem inn_opp (g : inn.D.Good) (o : inn.Ok) (s t h : ℝ) (s0 : 0.78 ≤ s) (s1 : s < 0.916) (t0 : 0.5 ≤ t) (t1 : t < 0.82)
    (g1 : (s * t - h)^2 ≤ (1 - s^2) * (1 - t^2)) (g0 : 0 ≤ s * t - h) (g2 : 0.8649 * ((1 - s^2) * (1 - t^2)) ≤ (s * t - h)^2) :
    inn.psiR s + inn.oppR t ≤ -∑ n ∈ Icc 1 15, rhoR inn.D n * (inn.u n s * inn.cp n t h s) := by
  have k := opp_unit
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨k0, f0⟩, k1, f1⟩, ⟨k2, f2⟩, k3, f3⟩ := k
  rcases lt_or_ge s 0.814 with c | c
  · exact opp_tree g o inn_p0 k0 f0 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) g1 g0 g2
  rcases lt_or_ge s 0.848 with c | c
  · exact opp_tree g o inn_p1 k1 f1 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) g1 g0 g2
  rcases lt_or_ge s 0.882 with c | c
  · exact opp_tree g o inn_p2 k2 f2 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) g1 g0 g2
  · exact opp_tree g o inn_p3 k3 f3 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) g1 g0 g2

end T21.Two
#print axioms T21.Two.inn_opp
