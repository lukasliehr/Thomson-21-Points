import T21.LiftTrace
import T21.RefCertP4

/-! The quadratic form of the lift certificate: the stored form is the sum over the pairs and the points. -/

namespace T21.Ref.Lift
open Finset CAP CAP.PSD T21.Ref.Cert

variable (D : Dat) (L : Lft)

/-- The product of a rounded point with a displacement. -/
def dz (x : V3 ℤ) (u : V3 ℝ) : ℝ := x.x * u.x + x.y * u.y + x.z * u.z
noncomputable def Bk (c k : ℕ) : ℝ := (bk D c k : ℤ)
/-- The product with the difference of two points. -/
noncomputable def dx (i j : ℕ) (u : V3 ℝ) : ℝ := dz (xP D i) u - dz (xP D j) u
/-- The vector product of a rounded point with a displacement. -/
noncomputable def Cv (i : ℕ) (u : V3 ℝ) : V3 ℝ := cross3 (ringAr ℝ) (cst3 (ringAr ℝ) (ptD D i).x) u
/-- The products with the soft vectors. -/
noncomputable def Tv (i : ℕ) (u : V3 ℝ) : V3 ℝ := so3 (ringAr ℝ) (ptD D i) u

/-- The quadratic part of a pair. -/
noncomputable def pairQ (i j : ℕ) (u v : V3 ℝ) : ℝ :=
  2 ^ 68 * Bk D (cls D i j) 0 * (Cert.nn u + Cert.nn v - 2 * dt u v) + Bk D (cls D i j) 1 * (dx D i j u - dx D i j v) ^ 2 +
    2 ^ 68 * Bk D (cls D i j) 7 * (Cert.nn u + Cert.nn v - (Cert.nn u + Cert.nn v - 2 * dt u v) / 2) -
    2 * Bk D (cls D i j) 8 * (dx D i j u - dx D i j v) * (dz (xP D i) u + dz (xP D j) v)
/-- Its part with one displacement. -/
noncomputable def part (i j : ℕ) (u : V3 ℝ) : ℝ :=
  2 ^ 67 * (2 * Bk D (cl2 D i j) 0 + Bk D (cl2 D i j) 7) * Cert.nn u + Bk D (cl2 D i j) 1 * dx D i j u ^ 2 - 2 * Bk D (cl2 D i j) 8 * dx D i j u * dz (xP D i) u
/-- The part with both displacements, with the gauge and the penalty. -/
noncomputable def cross (i j : ℕ) (u v : V3 ℝ) : ℝ :=
  2 ^ 68 * (Bk D (cls D i j) 7 - 2 * Bk D (cls D i j) 0) * dt u v - 2 * Bk D (cls D i j) 1 * dx D i j u * dx D i j v -
    2 * Bk D (cls D i j) 8 * (dx D i j u * dz (xP D j) v - dz (xP D i) u * dx D i j v) + 2 * L.om * dt (Cv D i u) (Cv D j v) +
    D.W.kap * 2 ^ 15 * dt (Tv D i u) (Tv D j v)
/-- The form of one point. -/
noncomputable def own (i : ℕ) (u : V3 ℝ) : ℝ :=
  (∑ j ∈ range 21, if j = i then 0 else part D i j u) + 4 * L.mu * dz (xP D i) u ^ 2 + L.om * Cert.nn (Cv D i u) + D.W.kap * 2 ^ 14 * Cert.nn (Tv D i u) -
    D.la * 2 ^ 82 * Cert.nn u

variable {D L}

theorem cl2_lt {i j : ℕ} (h : i < j) : cl2 D i j = cls D i j := by unfold cl2; rw [show Nat.blt i j = true from Nat.blt_eq.mpr h]; rfl
theorem cl2_gt {i j : ℕ} (h : i < j) : cl2 D j i = cls D i j := by
  unfold cl2; rw [show Nat.blt j i = false from by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h.not_gt]; rfl

theorem pairQ_split {i j : ℕ} (h : i < j) (u v : V3 ℝ) :
    pairQ D i j u v + 2 * L.om * dt (Cv D i u) (Cv D j v) + D.W.kap * 2 ^ 15 * dt (Tv D i u) (Tv D j v) = part D i j u + part D j i v + cross D L i j u v := by
  unfold pairQ part cross
  rw [cl2_lt h, cl2_gt h]
  rw [show dx D j i v = -dx D i j v by unfold dx; ring]
  unfold dx
  ring

/-- **The total form** is the sum of the parts. -/
theorem total_form (u : Fin 21 → V3 ℝ) :
    pairSum (fun i j => pairQ D i j (u i) (u j)) + 4 * L.mu * ∑ i : Fin 21, dz (xP D i) (u i) ^ 2 +
        L.om * ((∑ i : Fin 21, (Cv D i (u i)).x) ^ 2 + (∑ i : Fin 21, (Cv D i (u i)).y) ^ 2 + (∑ i : Fin 21, (Cv D i (u i)).z) ^ 2) +
        D.W.kap * 2 ^ 14 * ((∑ i : Fin 21, (Tv D i (u i)).x) ^ 2 + (∑ i : Fin 21, (Tv D i (u i)).y) ^ 2 + (∑ i : Fin 21, (Tv D i (u i)).z) ^ 2) -
        D.la * 2 ^ 82 * ∑ i, Cert.nn (u i) =
      pairSum (fun i j => cross D L i j (u i) (u j)) + ∑ i : Fin 21, own D L i (u i) := by
  have a := pairSum_dt fun i : Fin 21 => Cv D i (u i)
  have b := pairSum_dt fun i : Fin 21 => Tv D i (u i)
  have c : pairSum (fun i j => pairQ D i j (u i) (u j)) = pairSum (fun i j => part D i j (u i) + part D j i (u j)) + pairSum (fun i j => cross D L i j (u i) (u j)) -
      2 * L.om * pairSum (fun i j => dt (Cv D i (u i)) (Cv D j (u j))) - D.W.kap * 2 ^ 15 * pairSum (fun i j => dt (Tv D i (u i)) (Tv D j (u j))) := by
    rw [← pairSum_mul, ← pairSum_mul, ← pairSum_add, ← sub_eq_zero]
    have : ∀ f g h k : Fin 21 → Fin 21 → ℝ, pairSum f - (pairSum g - pairSum h - pairSum k) = pairSum fun i j => f i j + h i j + k i j - g i j := by
      intro f g h k
      have : pairSum (fun i j => f i j + h i j + k i j - g i j) + pairSum g = pairSum f + pairSum h + pairSum k := by
        rw [← pairSum_add, ← pairSum_add, ← pairSum_add]; exact pairSum_congr fun i j _ => by ring
      linarith
    rw [this]
    refine (pairSum_congr (g := fun _ _ => 0) fun i j hij => ?_).trans ?_
    · have := pairQ_split (D := D) (L := L) (Fin.lt_def.mp hij) (u i) (u j)
      linarith
    · simp [pairSum]
  have p : pairSum (fun i j => part D i j (u i) + part D j i (u j)) = ∑ i : Fin 21, ∑ j ∈ range 21, if j = (i : ℕ) then 0 else part D i j (u i) := by
    have f := full_split fun i j : Fin 21 => if j = i then 0 else part D i j (u i)
    have z : ∑ i : Fin 21, (if i = i then (0 : ℝ) else part D i i (u i)) = 0 := sum_eq_zero fun i _ => if_pos rfl
    rw [z, zero_add] at f
    have g : pairSum (fun i j => (if j = i then 0 else part D i j (u i)) + if i = j then 0 else part D j i (u j)) = pairSum fun i j => part D i j (u i) + part D j i (u j) :=
      pairSum_congr fun i j hij => by rw [if_neg hij.ne', if_neg hij.ne]
    rw [← g, ← f]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) then 0 else part D i j (u i)) 21]
    exact sum_congr rfl fun j _ => by simp only [Fin.ext_iff]
  have o : ∑ i : Fin 21, own D L i (u i) = (∑ i : Fin 21, ∑ j ∈ range 21, if j = (i : ℕ) then 0 else part D i j (u i)) + 4 * L.mu * ∑ i : Fin 21, dz (xP D i) (u i) ^ 2 +
      L.om * ∑ i : Fin 21, Cert.nn (Cv D i (u i)) + D.W.kap * 2 ^ 14 * ∑ i : Fin 21, Cert.nn (Tv D i (u i)) - D.la * 2 ^ 82 * ∑ i, Cert.nn (u i) := by
    simp only [own, sum_add_distrib, sum_sub_distrib, mul_sum]
  rw [c, p, o]
  linear_combination -L.om * a - D.W.kap * 2 ^ 14 * b

/-! ### The entries of the kernel -/

/-- A form of two displacements, by its entries. -/
def bi (E : ℕ → ℕ → ℝ) (u v : V3 ℝ) : ℝ :=
  u.x * (E 0 0 * v.x + E 0 1 * v.y + E 0 2 * v.z) + u.y * (E 1 0 * v.x + E 1 1 * v.y + E 1 2 * v.z) + u.z * (E 2 0 * v.x + E 2 1 * v.y + E 2 2 * v.z)
/-- A form of one displacement, by its entries `(a, a + c)`. -/
def qu (E : ℕ → ℕ → ℝ) (u : V3 ℝ) : ℝ :=
  u.x * (E 0 0 * u.x + E 0 1 * u.y + E 0 2 * u.z) + u.y * (E 1 0 * u.y + E 1 1 * u.z) + u.z * (E 2 0 * u.z)

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl

theorem dl_if (a b : ℕ) : dl a b = if a = b then 1 else 0 := by
  unfold dl; split_ifs with q
  · rw [q, Nat.beq_refl]; rfl
  · rw [nbeq q]; rfl
theorem cd_if (a b : ℕ) : (cond (Nat.beq a b) 1 2 : ℤ) = if a = b then 1 else 2 := by
  split_ifs with q
  · rw [q, Nat.beq_refl]; rfl
  · rw [nbeq q]; rfl

theorem cross_entries (i j : ℕ) (u v : V3 ℝ) : bi (fun a c => (crossE D L i j a c : ℤ)) u v = cross D L i j u v := by
  simp only [bi, crossE, cross, dl_if, sS, dx, dz, dt, Cv, Tv, Bk, cross3, so3, cst3, dot3, sub3, ptD, ar_add, ar_mul, ar_sub, ar_int, amul, aadd, asub, imul, iadd, isub, ineg, comp0,
    comp1, comp2, pw_cast]
  generalize xP D i = p
  generalize xP D j = q
  generalize sP D i 0 = s0
  generalize sP D i 1 = s1
  generalize sP D i 2 = s2
  generalize sP D j 0 = t0
  generalize sP D j 1 = t1
  generalize sP D j 2 = t2
  norm_num
  ring

theorem part_entries (i j : ℕ) (u : V3 ℝ) : qu (fun a c => (partE D i j a (a + c) (cond (Nat.beq a (a + c)) 1 2) : ℤ)) u = part D i j u := by
  simp only [qu, partE, part, dl_if, cd_if, dx, dz, Cert.nn, Bk, sub3, asub, imul, iadd, isub, comp0, comp1, comp2, pw_cast, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false]
  generalize xP D i = p
  generalize xP D j = q
  norm_num
  ring

theorem own_entries (i : ℕ) (u : V3 ℝ) : qu (fun a c => (ownE D L i a (a + c) : ℤ)) u = own D L i u := by
  have s : ∀ a c, ((sumN intAr (fun j => cond (Nat.beq j i) 0 (partE D i j a (a + c) (cond (Nat.beq a (a + c)) 1 2))) 21 : ℤ) : ℝ) =
      ∑ j ∈ range 21, if j = i then 0 else (partE D i j a (a + c) (cond (Nat.beq a (a + c)) 1 2) : ℝ) := by
    intro a c
    rw [intAr_eq, sumN_eq]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    split_ifs with q
    · rw [q, Nat.beq_refl]; exact Int.cast_zero
    · rw [nbeq q]; rfl
  have p : ∑ j ∈ range 21, (if j = i then 0 else part D i j u) =
      qu (fun a c => ∑ j ∈ range 21, if j = i then 0 else (partE D i j a (a + c) (cond (Nat.beq a (a + c)) 1 2) : ℝ)) u := by
    simp only [qu, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · rw [← part_entries]; simp only [qu]
  rw [own, p]
  have e : ∀ a c, (ownE D L i a (a + c) : ℝ) = (∑ j ∈ range 21, if j = i then 0 else (partE D i j a (a + c) (cond (Nat.beq a (a + c)) 1 2) : ℝ)) +
      ((Int.sub (Int.add (Int.add (Int.mul (cond (Nat.beq a (a + c)) 1 2) (Int.mul (Int.sub (Int.mul 4 L.mu) L.om) (Int.mul (comp (xP D i) a) (comp (xP D i) (a + c)))))
        (Int.mul (dl a (a + c)) (Int.mul L.om (sq3 intAr (xP D i))))) (Int.mul (Int.mul D.W.kap (pw 14)) (Int.mul (cond (Nat.beq a (a + c)) 1 2) (sS D i i a (a + c)))))
        (Int.mul (dl a (a + c)) (Int.mul D.la (pw 82))) : ℤ) : ℝ) := by
    intro a c
    rw [← s, ← Int.cast_add]; rfl
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → ℝ, ∀ a c, (∑ j ∈ range 21, if j = i then 0 else (partE D i j a (a + c) (cond (Nat.beq a (a + c)) 1 2) : ℝ)) = G a c := ⟨_, fun _ _ => rfl⟩
  simp only [e, hG]
  simp only [qu, dl_if, cd_if, sS, dz, Cert.nn, Cv, Tv, cross3, so3, cst3, dot3, sub3, sq3, ptD, ar_add, ar_mul, ar_sub, ar_int, amul, aadd, asub, imul, iadd, isub, ineg, comp0, comp1, comp2,
    pw_cast, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false]
  generalize xP D i = p
  generalize sP D i 0 = s0
  generalize sP D i 1 = s1
  generalize sP D i 2 = s2
  norm_num
  ring

/-! ### The stored form -/

/-- The displacements as a function of the coordinates. -/
def flat (d : Config) (r : Fin 21 × Fin 3) : ℝ := d r.1 r.2

theorem formK_split (d : Config) : formK L (flat d) =
    2 * (pairSum (fun i j => bi (fun a c => (dataEntry L.P L.rows (63 + (3 * i + a)) (63 + 3 * j + c) : ℝ)) (v3 (d i)) (v3 (d j))) +
      ∑ i : Fin 21, qu (fun a c => (dataEntry L.P L.rows (63 + (3 * i + a)) (63 + (3 * i + a) + c) : ℝ)) (v3 (d i))) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℝ, ∀ s t, (dataEntry L.P L.rows s t : ℝ) = E s t := ⟨_, fun _ _ => rfl⟩
  unfold formK
  simp only [hE]
  set B : Fin 21 → Fin 21 → ℝ := fun i j => ∑ a : Fin 3, ∑ c : Fin 3, d i a * Cert.sg E (63 + ix (i, a)) (63 + ix (j, c)) * d j c with hB
  have s : ∑ r, ∑ c, flat d r * Cert.sg (fun s t => E s t) (63 + ix r) (63 + ix c) * flat d c = ∑ i, ∑ j, B i j := by
    simp only [Fintype.sum_prod_type, flat, hB]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  have y : ∀ i j, B i j = B j i := by
    intro i j
    simp only [hB]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [sg_symm]; ring
  have k : ∀ a : Fin 3, ((0 : Fin 3) : ℕ) = 0 ∧ ((1 : Fin 3) : ℕ) = 1 ∧ ((2 : Fin 3) : ℕ) = 2 := fun _ => ⟨rfl, rfl, rfl⟩
  obtain ⟨k0, k1, k2⟩ := k 0
  rw [s, full_split, show pairSum (fun i j => B i j + B j i) = 2 * pairSum B by
    rw [← pairSum_mul]; exact pairSum_congr fun i j _ => by rw [y j i]; ring, mul_add, add_comm, mul_sum]
  refine congrArg₂ _ (congrArg _ (pairSum_congr fun i j hij => ?_)) (sum_congr rfl fun i _ => ?_)
  · have hij := Fin.lt_def.mp hij
    have g : ∀ a c : Fin 3, Cert.sg E (63 + ix (i, a)) (63 + ix (j, c)) = E (63 + (3 * i + a)) (63 + 3 * j + c) := fun a c => by
      have := a.isLt; have := c.isLt
      rw [Cert.sg, ix, ix, if_neg (by simp only; omega), if_pos (by simp only; omega), add_assoc 63 (3 * (j : ℕ))]
    simp only [hB, g, Fin.sum_univ_three, k0, k1, k2, bi, v3]
    ring
  · simp only [hB, Fin.sum_univ_three, ix, k0, k1, k2, qu, v3, Cert.sg]
    simp only [add_right_inj, add_lt_add_iff_left, Nat.lt_irrefl, if_true, if_false, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.not_lt_zero, zero_lt_one, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.not_ofNat_lt_one, add_zero, ← add_assoc]
    norm_num
    ring

theorem bi_le {E F : ℕ → ℕ → ℝ} {m : ℝ} (h : ∀ a < 3, ∀ c < 3, |E a c - F a c| ≤ m) (u v : V3 ℝ) : bi E u v ≤ bi F u v + m * (l1 u * l1 v) := by
  have t : ∀ {a c : ℕ} (x y : ℝ), a < 3 → c < 3 → x * (E a c - F a c) * y ≤ m * (|x| * |y|) := fun {a c} x y ha hc => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (h a ha c hc) (mul_nonneg (abs_nonneg x) (abs_nonneg y))
    nlinarith
  have := t u.x v.x (a := 0) (c := 0) (by norm_num) (by norm_num)
  have := t u.x v.y (a := 0) (c := 1) (by norm_num) (by norm_num)
  have := t u.x v.z (a := 0) (c := 2) (by norm_num) (by norm_num)
  have := t u.y v.x (a := 1) (c := 0) (by norm_num) (by norm_num)
  have := t u.y v.y (a := 1) (c := 1) (by norm_num) (by norm_num)
  have := t u.y v.z (a := 1) (c := 2) (by norm_num) (by norm_num)
  have := t u.z v.x (a := 2) (c := 0) (by norm_num) (by norm_num)
  have := t u.z v.y (a := 2) (c := 1) (by norm_num) (by norm_num)
  have := t u.z v.z (a := 2) (c := 2) (by norm_num) (by norm_num)
  unfold bi l1
  linarith

theorem qu_le {E F : ℕ → ℕ → ℝ} {m : ℝ} (h : ∀ a < 3, ∀ c < 3 - a, |E a c - F a c| ≤ m) (u : V3 ℝ) : qu E u ≤ qu F u + m * (l1 u * l1 u) := by
  have m0 : 0 ≤ m := (abs_nonneg _).trans (h 0 (by norm_num) 0 (by norm_num))
  have t : ∀ {a c : ℕ} (x y : ℝ), a < 3 → c < 3 - a → x * (E a c - F a c) * y ≤ m * (|x| * |y|) := fun {a c} x y ha hc => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (h a ha c hc) (mul_nonneg (abs_nonneg x) (abs_nonneg y))
    nlinarith
  have := t u.x u.x (a := 0) (c := 0) (by norm_num) (by norm_num)
  have := t u.x u.y (a := 0) (c := 1) (by norm_num) (by norm_num)
  have := t u.x u.z (a := 0) (c := 2) (by norm_num) (by norm_num)
  have := t u.y u.y (a := 1) (c := 0) (by norm_num) (by norm_num)
  have := t u.y u.z (a := 1) (c := 1) (by norm_num) (by norm_num)
  have := t u.z u.z (a := 2) (c := 0) (by norm_num) (by norm_num)
  have := mul_nonneg m0 (mul_nonneg (abs_nonneg u.x) (abs_nonneg u.y))
  have := mul_nonneg m0 (mul_nonneg (abs_nonneg u.x) (abs_nonneg u.z))
  have := mul_nonneg m0 (mul_nonneg (abs_nonneg u.y) (abs_nonneg u.z))
  unfold qu l1
  linarith

/-- The stored form is at most the form of the parts. -/
theorem formK_le {cols : ℕ} (hn : L.P.n = 126) (h : check L.P L.rows cols = true) (hx : ∀ i j : Fin 21, i < j → crossOk D L i j = true)
    (ho : ∀ i : Fin 21, ownOk D L i = true) (d : Config) :
    2 ^ 61 * formK L (flat d) ≤ pairSum (fun i j => cross D L i j (v3 (d i)) (v3 (d j))) + ∑ i : Fin 21, own D L i (v3 (d i)) + 2 ^ 68 * mass d := by
  have p62 : ((pw 62 : ℤ) : ℝ) = 2 ^ 62 := by rw [pw_cast]; norm_num
  have a : ∀ i j : Fin 21, i < j → 2 ^ 62 * bi (fun a c => (dataEntry L.P L.rows (63 + (3 * i + a)) (63 + 3 * j + c) : ℝ)) (v3 (d i)) (v3 (d j)) ≤
      cross D L i j (v3 (d i)) (v3 (d j)) + 2 ^ 62 * (l1 (v3 (d i)) * l1 (v3 (d j))) := by
    intro i j hij
    rw [← cross_entries]
    refine le_trans (le_of_eq ?_) (bi_le (E := fun a c => 2 ^ 62 * (dataEntry L.P L.rows (63 + (3 * i + a)) (63 + 3 * j + c) : ℝ)) (m := 2 ^ 62) (fun a ha c hc => ?_) _ _)
    · unfold bi; ring
    · have b := allN_sound (hx i j hij) ha
      rw [frcN_eq] at b
      have b := nea_real (allN_sound b hc)
      have := i.isLt; have := j.isLt; have := Fin.lt_def.mp hij
      simp only [nadd, nmul, nsub] at b
      rw [cutP_eq, dec_cut (b := 63 + 3 * (j : ℕ)) (a := 63 + (3 * (i : ℕ) + a)) h hc (by omega) (by rw [hn]; omega), isub, imul] at b
      push_cast at b
      rwa [p62] at b
  have b : ∀ i : Fin 21, 2 ^ 62 * qu (fun a c => (dataEntry L.P L.rows (63 + (3 * i + a)) (63 + (3 * i + a) + c) : ℝ)) (v3 (d i)) ≤
      own D L i (v3 (d i)) + 2 ^ 62 * (l1 (v3 (d i)) * l1 (v3 (d i))) := by
    intro i
    rw [← own_entries]
    refine le_trans (le_of_eq ?_) (qu_le (E := fun a c => 2 ^ 62 * (dataEntry L.P L.rows (63 + (3 * i + a)) (63 + (3 * i + a) + c) : ℝ)) (m := 2 ^ 62) (fun a ha c hc => ?_) _)
    · unfold qu; ring
    · have b := allN_sound (ho i) ha
      rw [frcN_eq] at b
      have b := nea_real (allN_sound b hc)
      have := i.isLt
      simp only [nadd, nmul, nsub] at b
      rw [cutP_eq, dec_cut (b := 63 + (3 * (i : ℕ) + a)) (a := 63 + (3 * (i : ℕ) + a)) h hc le_rfl (by rw [hn]; omega), isub, imul] at b
      push_cast at b
      rwa [p62] at b
  have pa := pairSum_le a
  have pb := sum_le_sum fun i (_ : i ∈ univ) => b i
  rw [pairSum_add, pairSum_mul, pairSum_mul] at pa
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at pb
  have sq : (∑ i, l1 (v3 (d i))) ^ 2 ≤ 63 * mass d := by
    have a := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => l1 (v3 (d i)))
    rw [card_univ, Fintype.card_fin] at a
    have b : ∑ i, l1 (v3 (d i)) ^ 2 ≤ 3 * mass d := by
      rw [mass, mul_sum]
      exact sum_le_sum fun i _ => by rw [← nn_v3]; exact l1_sq _
    push_cast at a
    linarith
  have sp := pairSum_prod (fun i => l1 (v3 (d i))) fun i => l1 (v3 (d i))
  have sp : 2 * pairSum (fun i j => l1 (v3 (d i)) * l1 (v3 (d j))) = (∑ i, l1 (v3 (d i))) ^ 2 - ∑ i, l1 (v3 (d i)) * l1 (v3 (d i)) := by
    rw [pow_two, ← sp, ← pairSum_mul]; exact pairSum_congr fun i j _ => by ring
  have mm : ∑ i, l1 (v3 (d i)) * l1 (v3 (d i)) ≤ 3 * mass d := by
    rw [mass, mul_sum]
    exact sum_le_sum fun i _ => by rw [← nn_v3, ← pow_two]; exact l1_sq _
  have m0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  rw [formK_split]
  linarith

end T21.Ref.Lift
