import T21.RefCertP2

/-! Positivity of the sum of the pair polynomials from the kernel checks: the sum of all identities. -/

namespace T21.Ref.Cert
open Finset
open scoped RealInnerProductSpace

/-- The terms of a pair and of a point, for given points `u`. -/
structure Sums (u : Fin 21 → V3 ℝ) where
  /-- the multipliers -/
  N : Fin 21 → ℝ
  /-- the relations -/
  R : Fin 21 → ℝ
  /-- the gauge terms -/
  C : Fin 21 → V3 ℝ

theorem pairSum_one (W : Fin 21 → ℝ) : pairSum (fun i j => W i + W j) = 20 * ∑ i, W i := by
  have := full_split fun i _ => W i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← mul_sum] at this
  push_cast at this
  linarith

theorem pairSum_prod (f g : Fin 21 → ℝ) : pairSum (fun i j => f i * g j + f j * g i) = (∑ i, f i) * (∑ i, g i) - ∑ i, f i * g i := by
  have := full_split fun i j => f i * g j
  rw [← sum_mul_sum] at this
  linarith

def dt (u v : V3 ℝ) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

theorem pairSum_dt (C : Fin 21 → V3 ℝ) : 2 * pairSum (fun i j => dt (C i) (C j)) =
    ((∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2) - ∑ i, nn (C i) := by
  have a := pairSum_prod (fun i => (C i).x) fun i => (C i).x
  have b := pairSum_prod (fun i => (C i).y) fun i => (C i).y
  have c := pairSum_prod (fun i => (C i).z) fun i => (C i).z
  have e : 2 * pairSum (fun i j => dt (C i) (C j)) = pairSum (fun i j => (C i).x * (C j).x + (C j).x * (C i).x) +
      pairSum (fun i j => (C i).y * (C j).y + (C j).y * (C i).y) + pairSum (fun i j => (C i).z * (C j).z + (C j).z * (C i).z) := by
    rw [← pairSum_add, ← pairSum_add, ← pairSum_mul]
    refine pairSum_congr fun i j _ => ?_
    unfold dt
    ring
  have f : ∑ i, nn (C i) = ∑ i, (C i).x * (C i).x + ∑ i, (C i).y * (C i).y + ∑ i, (C i).z * (C i).z := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold nn
    ring
  rw [e, a, b, c, f]
  ring

/-- The sum of the two parts with one point. -/
theorem one_split (P : Fin 21 → ℝ) (H : Fin 21 → ℝ) (Zl Zr : Fin 21 → Fin 21 → ℝ)
    (h : ∀ i, H i = P i + ∑ j : Fin 21, if i < j then Zl i j else if j < i then Zr j i else 0) :
    ∑ i, H i = ∑ i, P i + (pairSum Zl + pairSum Zr) := by
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, full_split, ← pairSum_add]
  have z : ∑ i : Fin 21, (if i < i then Zl i i else if i < i then Zr i i else 0) = 0 :=
    sum_eq_zero fun i _ => by rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
  rw [z, zero_add]
  refine congrArg _ (pairSum_congr fun i j hij => ?_)
  rw [if_pos hij, if_neg hij.not_gt, if_pos hij]

/-- The identity: everything except the pair polynomials. -/
theorem identity (D : Dat) (u : Fin 21 → V3 ℝ) :
    let N := fun i : Fin 21 => nuP (ringAr ℝ) (ptD D i).u (u i)
    let R := fun i : Fin 21 => relP (ringAr ℝ) (ptD D i).x (u i)
    let C := fun i : Fin 21 => cross3 (ringAr ℝ) (cst3 (ringAr ℝ) (ptD D i).x) (u i)
    let T := fun i : Fin 21 => so3 (ringAr ℝ) (ptD D i) (u i)
    pairSum (fun i j => polP (ringAr ℝ) (prD D i j).b (ptD D i).x (ptD D j).x (u i) (u j)) =
      pairSum (fun i j => hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (u i) (u j)) + ∑ i : Fin 21, onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i (u i)
        - 2 ^ 123 * ((∑ i, N i) * ∑ i, nn (u i)) - 2 ^ 122 * ((∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2)
        - D.W.kap * 2 ^ 83 * ((∑ i, (T i).x) ^ 2 + (∑ i, (T i).y) ^ 2 + (∑ i, (T i).z) ^ 2)
        + 2 ^ 99 * pairSum (fun i j => sqs (ringAr ℝ) 44 (prD D i j).y 27 9 (m9 (u i) ++ (m9 (u j) ++ p9 (u i) (u j))))
        + 2 ^ 103 * pairSum (fun i j => R i * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (u i) (u j)) 243
            + R j * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (u i) (u j)) 252)
        + 2 ^ 137 * (pairSum (fun i j => quad (ringAr ℝ) D.W (prD D i j).k (m9 (u j)) (m9 (u i)) 0) + ∑ i : Fin 21, tri (ringAr ℝ) D.W (diD D i) (m9 (u i)) 0)
        + pairSum (fun i j => winP (ringAr ℝ) (prD D i j).c (ptD D i).x (ptD D j).x (u i) (u j) * sigP (ringAr ℝ) (prD D i j).y (u i) (u j))
        - 2 ^ 122 * ∑ i, R i ^ 2 + D.R2 * 2 ^ 107 * ∑ i, N i + D.la * 2 ^ 151 * ∑ i, nn (u i) := by
  intro N R C T
  have z : ∀ i j : Fin 21, polP (ringAr ℝ) (prD D i j).b (ptD D i).x (ptD D j).x (u i) (u j) =
      hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (u i) (u j) + zP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (u i) (zero3 (ringAr ℝ))
        + zP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (zero3 (ringAr ℝ)) (u j)
        + (-2 ^ 123) * (N i * nn (u j) + N j * nn (u i)) + (-2 ^ 123) * dt (C i) (C j) + (-(D.W.kap * 2 ^ 84)) * dt (T i) (T j)
        + 2 ^ 99 * sqs (ringAr ℝ) 44 (prD D i j).y 27 9 (m9 (u i) ++ (m9 (u j) ++ p9 (u i) (u j)))
        + 2 ^ 103 * (R i * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (u i) (u j)) 243 + R j * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (u i) (u j)) 252)
        + 2 ^ 137 * quad (ringAr ℝ) D.W (prD D i j).k (m9 (u j)) (m9 (u i)) 0
        + winP (ringAr ℝ) (prD D i j).c (ptD D i).x (ptD D j).x (u i) (u j) * sigP (ringAr ℝ) (prD D i j).y (u i) (u j) := by
    intro i j
    rw [hP_eq, zP_eq _ _ _ _ (u i) (u j)]
    simp only [pw_cast, sq3_nn, N, R, C, T, dt, dot3, ar_add, ar_mul]
    push_cast
    ring
  have o := one_split (fun i : Fin 21 => ptP (ringAr ℝ) D.W D.R2 D.la (ptD D i) (diD D i) (u i)) (fun i : Fin 21 => onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i (u i))
    (fun i j => zP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (u i) (zero3 (ringAr ℝ))) (fun i j => zP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (zero3 (ringAr ℝ)) (u j))
    (fun i => by
      rw [onP_eq, sum_range]
      rfl)
  have p : ∑ i : Fin 21, ptP (ringAr ℝ) D.W D.R2 D.la (ptD D i) (diD D i) (u i) = 2 ^ 122 * ∑ i, R i ^ 2 + 2 ^ 122 * ∑ i, nn (C i) + D.W.kap * 2 ^ 83 * ∑ i, nn (T i) + 2 ^ 123 * ∑ i, N i * nn (u i)
      - D.R2 * 2 ^ 107 * ∑ i, N i - D.la * 2 ^ 151 * ∑ i, nn (u i) - 2 ^ 137 * ∑ i : Fin 21, tri (ringAr ℝ) D.W (diD D i) (m9 (u i)) 0 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ptP_eq]
    simp only [pw_cast, sq3_nn, N, R, C, T]
    push_cast
    ring
  rw [show pairSum (fun i j => polP (ringAr ℝ) (prD D i j).b (ptD D i).x (ptD D j).x (u i) (u j)) = _ from pairSum_congr fun i j _ => z i j]
  simp only [pairSum_add, pairSum_mul]
  have a := pairSum_prod N fun i => nn (u i)
  rw [pairSum_add] at a
  have b := pairSum_dt C
  have b' := pairSum_dt T
  simp only [mul_add] at *
  linear_combination -o - p + (-2 ^ 123) * a + (-2 ^ 122) * b + (-(D.W.kap * 2 ^ 83)) * b'

end T21.Ref.Cert
