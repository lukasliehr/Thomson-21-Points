import T21.RefCertG
import T21.RefSlot

/-! The pair polynomial of the kernel is the pair polynomial of `T21/RefDuel.lean` at a rounded reference point. -/

namespace T21.Ref.Cert
open Finset

theorem dots_nil (w a z i : ℕ) : dots (ringAr ℝ) w a z [] i = 0 := Int.cast_zero
theorem quad_nil (W : Wd) (r : ℕ → ℕ) (g : List ℝ) (i : ℕ) : quad (ringAr ℝ) W r g [] i = 0 := Int.cast_zero
theorem tri_nil (W : Wd) (r : ℕ → ℕ) (i : ℕ) : tri (ringAr ℝ) W r [] i = 0 := Int.cast_zero

/-- The nine functions of a point, by their number. -/
def fn (u : V3 ℝ) (k : ℕ) : ℝ := (m9 u).getD k 0

theorem quad_sum (W : Wd) (r : ℕ → ℕ) (u v : V3 ℝ) : quad (ringAr ℝ) W r (m9 v) (m9 u) 0 =
    ∑ a ∈ range 9, ∑ b ∈ range 9, fn u a * (dec W.w W.a (r a) b : ℝ) * fn v b := by
  unfold fn m9
  generalize u.x * u.x = u4
  generalize u.x * u.y = u5
  generalize u.x * u.z = u6
  generalize u.y * u.y = u7
  generalize u.y * u.z = u8
  generalize u.z * u.z = u9
  generalize v.x * v.x = v4
  generalize v.x * v.y = v5
  generalize v.x * v.z = v6
  generalize v.y * v.y = v7
  generalize v.y * v.z = v8
  generalize v.z * v.z = v9
  generalize (fun a b => (dec W.w W.a (r a) b : ℝ)) = E
  simp only [quad_cons, quad_nil, dots_cons, dots_nil, ar_add, ar_mul, ar_int, sum_range_succ, range_zero, sum_empty, List.getD_cons_zero,
    List.getD_cons_succ, zero_add, Nat.reduceAdd]
  ring

theorem tri_sum (W : Wd) (r : ℕ → ℕ) (u : V3 ℝ) : tri (ringAr ℝ) W r (m9 u) 0 =
    ∑ a ∈ range 9, ∑ b ∈ range (9 - a), fn u a * (dec W.w W.a (r a) b : ℝ) * fn u (a + b) := by
  unfold fn m9
  generalize u.x * u.x = u4
  generalize u.x * u.y = u5
  generalize u.x * u.z = u6
  generalize u.y * u.y = u7
  generalize u.y * u.z = u8
  generalize u.z * u.z = u9
  simp only [tri_cons, tri_nil, dots_cons, dots_nil, ar_add, ar_mul, ar_int, sum_range_succ, range_zero, sum_empty, List.getD_cons_zero,
    List.getD_cons_succ, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, add_zero]
  ring

/-- `2 ^ 34 p` for the rounded points. -/
def pHat (xi xj : V3 ℤ) (u v : V3 ℝ) : ℝ := ((xi.x - xj.x : ℤ) : ℝ) * (u.x - v.x) + ((xi.y - xj.y : ℤ) : ℝ) * (u.y - v.y) + ((xi.z - xj.z : ℤ) : ℝ) * (u.z - v.z)

theorem polP_eq (b : ℕ) (xi xj : V3 ℤ) (u v : V3 ℝ) : polP (ringAr ℝ) b xi xj u v =
    2 ^ 171 * pol (fun k => wt b k) (pHat xi xj u v / 2 ^ 34) ((u.x - v.x) ^ 2 + (u.y - v.y) ^ 2 + (u.z - v.z) ^ 2)
      (((u.x + v.x) ^ 2 + (u.y + v.y) ^ 2 + (u.z + v.z) ^ 2) / 2) := by
  have c : ∀ (k : ℕ) (a : ℤ), ((Int.mul a (pw k) : ℤ) : ℝ) = a * 2 ^ k := fun k a => by
    rw [pw_cast, show Int.mul a (2 ^ k) = a * 2 ^ k from rfl]; push_cast; rfl
  have s : ∀ a b : ℤ, intAr.sub a b = a - b := fun _ _ => rfl
  simp only [polP, ar_add, ar_mul, ar_sub, ar_int, ar_bind, c, dot3, cst3, sub3, sq3, add3, s, pol, wt, fv]
  rw [show ((xi.x - xj.x : ℤ) : ℝ) * (u.x - v.x) + ((xi.y - xj.y : ℤ) : ℝ) * (u.y - v.y) + ((xi.z - xj.z : ℤ) : ℝ) * (u.z - v.z)
    = pHat xi xj u v from rfl]
  generalize pHat xi xj u v = p
  generalize (dec 44 44 b 0 : ℝ) = b0
  generalize (dec 44 44 b 1 : ℝ) = b1
  generalize (dec 44 44 b 2 : ℝ) = b2
  generalize (dec 44 44 b 3 : ℝ) = b3
  generalize (dec 44 44 b 4 : ℝ) = b4
  generalize (dec 44 44 b 5 : ℝ) = b5
  generalize (dec 44 44 b 6 : ℝ) = b6
  generalize (dec 44 44 b 7 : ℝ) = b7
  generalize (dec 44 44 b 8 : ℝ) = b8
  generalize (dec 44 44 b 9 : ℝ) = b9
  generalize (dec 44 44 b 10 : ℝ) = b10
  ring

/-- The pair polynomial changes little with `p`. -/
theorem pol_near {b : Fin 11 → ℝ} (hb : ∀ k, |b k| ≤ 512) {p p' D L W : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hp : |p| ≤ 2 * D)
    (hpp : |p - p'| ≤ D / 2 ^ 32) (hL0 : 0 ≤ L) (hL : L + D ^ 2 / 2 ≤ W) :
    pol b p' (D ^ 2) L - W / 2 ^ 15 ≤ pol b p (D ^ 2) L := by
  have hp' : |p'| ≤ 3 * D := by
    have : |p'| ≤ |p| + |p - p'| := by
      have := abs_sub p (p - p'); rwa [show p - (p - p') = p' by ring] at this
    have : D / 2 ^ 32 ≤ D := div_le_self hD0 (by norm_num)
    linarith
  have D2 : D ^ 2 ≤ 1 := pow_le_one₀ hD0 hD1
  set η : ℝ := 1 / 2 ^ 32 with hη
  have η0 : 0 < η := by positivity
  have hpp : |p - p'| ≤ η * D := by rw [hη]; linarith
  have s2 : |p ^ 2 - p' ^ 2| ≤ 5 * η * D ^ 2 := by
    rw [show p ^ 2 - p' ^ 2 = (p - p') * (p + p') by ring, abs_mul]
    calc _ ≤ (η * D) * (5 * D) := mul_le_mul hpp ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have q1 : p ^ 2 ≤ 4 * D ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg p]
  have q2 : p' ^ 2 ≤ 9 * D ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg p']
  have s3 : |p ^ 3 - p' ^ 3| ≤ 20 * η * D ^ 2 := by
    rw [show p ^ 3 - p' ^ 3 = (p - p') * (p ^ 2 + p * p' + p' ^ 2) by ring, abs_mul]
    have a : |p ^ 2 + p * p' + p' ^ 2| ≤ 20 * D ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p + p'), sq_nonneg (p - p'), sq_nonneg D]
    calc _ ≤ (η * D) * (20 * D ^ 2) := mul_le_mul hpp a (abs_nonneg _) (by positivity)
      _ = 20 * η * D ^ 2 * D := by ring
      _ ≤ 20 * η * D ^ 2 * 1 := mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = _ := by ring
  have s4 : |p ^ 4 - p' ^ 4| ≤ 65 * η * D ^ 2 := by
    rw [show p ^ 4 - p' ^ 4 = (p ^ 2 - p' ^ 2) * (p ^ 2 + p' ^ 2) by ring, abs_mul]
    have a : |p ^ 2 + p' ^ 2| ≤ 13 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    calc _ ≤ (5 * η * D ^ 2) * 13 := mul_le_mul s2 a (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have mb : ∀ (k : Fin 11) {x y : ℝ}, |x| ≤ y → |b k * x| ≤ 512 * y := fun k x y h => by
    rw [abs_mul]; exact mul_le_mul (hb k) h (abs_nonneg _) (by norm_num)
  have t0 : |D ^ 2 * (b 2 * (p - p'))| ≤ 512 * (η * D ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
    have := mb 2 (hpp.trans (mul_le_mul_of_nonneg_left hD1 η0.le))
    nlinarith [sq_nonneg D]
  have t1 : |D ^ 2 * (b 5 * (p ^ 2 - p' ^ 2))| ≤ 512 * (5 * η * D ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
    have := mb 5 s2
    calc _ ≤ 1 * (512 * (5 * η * D ^ 2)) := mul_le_mul D2 this (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have t2 := mb 1 s2
  have t3 := mb 3 s3
  have t4 := mb 6 s4
  have t5 : |L * (b 8 * (p - p'))| ≤ 512 * (η * L) := by
    rw [abs_mul, abs_of_nonneg hL0]
    have := mb 8 (hpp.trans (mul_le_mul_of_nonneg_left hD1 η0.le))
    nlinarith
  have t6 : |L * (b 10 * (p ^ 2 - p' ^ 2))| ≤ 512 * (5 * η * L) := by
    rw [abs_mul, abs_of_nonneg hL0]
    have := mb 10 (s2.trans (mul_le_mul_of_nonneg_left D2 (by positivity)))
    nlinarith
  have e : pol b p (D ^ 2) L - pol b p' (D ^ 2) L = D ^ 2 * (b 2 * (p - p')) + D ^ 2 * (b 5 * (p ^ 2 - p' ^ 2)) + b 1 * (p ^ 2 - p' ^ 2)
      + b 3 * (p ^ 3 - p' ^ 3) + b 6 * (p ^ 4 - p' ^ 4) + L * (b 8 * (p - p')) + L * (b 10 * (p ^ 2 - p' ^ 2)) := by
    unfold pol; ring
  have f : 512 * (96 * (η * D ^ 2) + 6 * (η * L)) ≤ W / 2 ^ 15 := by
    rw [hη]
    have : 0 ≤ D ^ 2 := sq_nonneg D
    linarith
  have t0 := (abs_le.mp t0).1
  have t1 := (abs_le.mp t1).1
  have t2 := (abs_le.mp t2).1
  have t3 := (abs_le.mp t3).1
  have t4 := (abs_le.mp t4).1
  have t5 := (abs_le.mp t5).1
  have t6 := (abs_le.mp t6).1
  have g : pol b p (D ^ 2) L - pol b p' (D ^ 2) L ≥ -(W / 2 ^ 15) := by
    rw [e]
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t0 t1) t2) t3) t4) t5) t6)
    refine le_trans (neg_le_neg f) (le_of_eq ?_)
    ring
  linarith

theorem wt_le (b : ℕ) (k : ℕ) : |wt b k| ≤ 512 := by
  have h := dec_le (w := 44) (a := 44) (z := b) (i := k) (by norm_num)
  have h : |(dec 44 44 b k : ℝ)| ≤ 2 ^ 43 := by
    rw [← Int.cast_abs]; exact_mod_cast h
  rw [wt, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34), div_le_iff₀ (by positivity)]
  norm_num at h ⊢
  linarith

end T21.Ref.Cert
