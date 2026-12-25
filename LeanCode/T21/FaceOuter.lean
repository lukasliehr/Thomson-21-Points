import T21.FaceEdge
import T21.FaceKernel8
import T21.TwoRadial

/-! # The inequality of the pairs that are not edges, from the check -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K Finset T21.Two

/-! ### Taylor polynomial at `1` -/
theorem taylor_one {n : ℕ} : ∀ {k : ℕ}, k ≤ n → ∀ x, Zonal.D n k x = ∑ j ∈ range (n - k + 1), Zonal.top n (k + j) * (x - 1) ^ j / j.factorial := by
  intro k hk
  refine Nat.decreasingInduction (motive := fun k _ => ∀ x, Zonal.D n k x = ∑ j ∈ range (n - k + 1), Zonal.top n (k + j) * (x - 1) ^ j / j.factorial) ?_ ?_ hk
  · intro k hk ih x
    have d1 : ∀ x, HasDerivAt (Zonal.D n k) (Zonal.D n (k+1) x) x := fun x => Zonal.D_deriv (le_of_lt hk) x
    have d2 : ∀ x, HasDerivAt (fun x => ∑ j ∈ range (n - k + 1), Zonal.top n (k + j) * (x - 1) ^ j / j.factorial) (Zonal.D n (k+1) x) x := fun x => by
      have : ∀ j ∈ range (n - k + 1), HasDerivAt (fun x : ℝ => Zonal.top n (k + j) * (x - 1) ^ j / j.factorial)
          (Zonal.top n (k + j) * (j * (x - 1) ^ (j - 1)) / j.factorial) x := fun j _ => by
        have := (((hasDerivAt_id x).sub_const 1).pow j).const_mul (Zonal.top n (k + j))
        simpa using this.div_const (j.factorial : ℝ)
      refine (HasDerivAt.fun_sum this).congr_deriv ?_
      rw [ih x, sum_range_succ', show n - k = n - (k + 1) + 1 by omega]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.factorial_succ, show k + (j + 1) = k + 1 + j by ring, Nat.add_sub_cancel]
      push_cast; field_simp
    have c : ∀ x y, (Zonal.D n k x - ∑ j ∈ range (n - k + 1), Zonal.top n (k + j) * (x - 1) ^ j / j.factorial) =
        Zonal.D n k y - ∑ j ∈ range (n - k + 1), Zonal.top n (k + j) * (y - 1) ^ j / j.factorial := by
      refine is_const_of_deriv_eq_zero (fun x => ((d1 x).sub (d2 x)).differentiableAt) fun x => ?_
      have := ((d1 x).sub (d2 x)).deriv
      rw [sub_self] at this; exact this
    have := c x 1
    have s : ∑ j ∈ range (n - k + 1), Zonal.top n (k + j) * ((1:ℝ) - 1) ^ j / j.factorial = Zonal.top n k := by
      rw [sum_range_succ']; simp
    rw [Zonal.D_one hk.le, s, sub_self] at this
    linarith
  · intro x; simp [Zonal.D_eq_top]

/-- The coefficient of `r^(2j)`. -/
def kap (l j : ℕ) : ℝ := 295147905179352825856 * (Zonal.top l j * (-1 / 2) ^ j / j.factorial)
theorem kap_succ (l j : ℕ) : kap l (j+1) * (4 * ((j+1) * (j+1))) = -(kap l j * Zonal.μ l j) := by
  unfold kap
  rw [Zonal.top, prod_range_succ, ← Zonal.top, Nat.factorial_succ]; push_cast; field_simp; ring
theorem radial (l : ℕ) (x : ℝ) : 295147905179352825856 * Zonal.P l (1 - x ^ 2 / 2) = ∑ j ∈ Ico 0 (l+1), kap l j * x ^ (2 * j) := by
  rw [Zonal.P, taylor_one (Nat.zero_le l), mul_sum, Nat.sub_zero, ← range_eq_Ico]
  refine sum_congr rfl fun j _ => ?_
  rw [zero_add, show 1 - x ^ 2 / 2 - 1 = (-1 / 2) * x ^ 2 by ring, mul_pow, ← pow_mul, kap]; ring

theorem radOne_sound {l : ℕ} (x : ℝ) : ∀ (n : ℕ) (p : Poly), p.length ≤ n → ∀ (j : ℕ) (c : ℤ), j ≤ l → (c : ℝ) = kap l j → radOne l j c p = true →
    ev (c :: p) x * x ^ (2 * j) = ∑ i ∈ Ico j (l+1), kap l i * x ^ (2 * i) := by
  intro n
  induction n with
  | zero =>
    intro p hp j c hj hc h
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    have : j = l := Nat.eq_of_beq_eq_true h
    subst this
    rw [Nat.Ico_succ_singleton, sum_singleton, ← hc]; simp
  | succ n ih =>
    intro p hp j c hj hc h
    match p with
    | [] =>
      have : j = l := Nat.eq_of_beq_eq_true h
      subst this
      rw [Nat.Ico_succ_singleton, sum_singleton, ← hc]; simp
    | [a] => simp [radOne] at h
    | a :: b :: p =>
      simp only [radOne, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hb' : (b : ℝ) * (4 * ((j+1) * (j+1))) = -(c * Zonal.μ l j) := by
        have := congrArg (Int.cast (R := ℝ)) h2
        push_cast [Nat.cast_sub hj] at this
        rw [Zonal.μ]; linear_combination this
      have hb : (b : ℝ) = kap l (j+1) := by
        have k := kap_succ l j
        rw [← hc, ← hb'] at k
        exact (mul_right_cancel₀ (by positivity) k).symm
      rcases Nat.lt_or_ge j l with jl | jl
      · have r := ih p (by simp at hp; omega) (j+1) b jl hb h3
        rw [sum_eq_sum_Ico_succ_bot (by omega), ← r, ← hc, ev_cons, ev_cons, h1]; push_cast; ring
      · have : j = l := le_antisymm hj jl
        subst this
        exfalso
        have : ∀ (m : ℕ) (p : Poly), p.length ≤ m → ∀ i b, j < i → radOne j i b p = false := by
          intro m
          induction m with
          | zero =>
            intro p hp i b hi
            have : p = [] := List.length_eq_zero_iff.mp (by omega)
            subst this
            exact Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
          | succ m ih =>
            intro p hp i b hi
            match p with
            | [] => exact Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
            | [_] => simp [radOne]
            | a :: b' :: p =>
              simp only [radOne, ih p (by simp at hp; omega) (i+1) b' (by omega), Bool.and_false]
        rw [this _ p le_rfl (j+1) b (by omega)] at h3; simp at h3

theorem radTab_ok : radTab 0 rad35 = true := by decide +kernel
theorem rad_len : rad35.length = 35 := by decide +kernel
theorem radTab_get {R : List Poly} : ∀ {n : ℕ}, radTab n R = true → ∀ i (hi : i < R.length), radRow (n + i) R[i] = true := by
  induction R with
  | nil => intro n _ i hi; simp at hi
  | cons r R ih =>
    intro n h i hi
    simp only [radTab, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => have := ih h.2 i (by simpa using hi); rwa [Nat.add_right_comm] at this
theorem rad_at (i : ℕ) (hi : i < rad35.length) (x : ℝ) : ev rad35[i] x = 295147905179352825856 * Zonal.P i (1 - x ^ 2 / 2) := by
  have h := radTab_get radTab_ok i hi
  rw [zero_add] at h
  generalize rad35[i] = r at h ⊢
  cases r with
  | nil => simp [radRow] at h
  | cons c p =>
    simp only [radRow, Bool.and_eq_true, beq_iff_eq] at h
    have := radOne_sound x _ p le_rfl 0 c (Nat.zero_le _) (by rw [h.1, kap, Zonal.top]; simp) h.2
    rw [radial, ← this]; simp

/-! ### The check -/
theorem outP_at (r : ℝ) (H : List ℕ) (e f : ℤ) (hH : H.length ≤ 35) : outP (at' r) (H.map Int.ofNat) e f =
    19807040628566084398385987584 * (1 - r * (ser leg2 H (1 - r ^ 2 / 2) + (e - f * r ^ 2) / 2 ^ 33)) := by
  have l := linO_at r 295147905179352825856 (H.map Int.ofNat) rad35 (fun l => Zonal.P l (1 - r ^ 2 / 2)) (by rw [rad_len]; simpa using hH)
    (fun i hi => rad_at i hi r)
  have s : ∑ l ∈ range (H.map Int.ofNat).length, (((H.map Int.ofNat).getD l 0 : ℤ) : ℝ) * Zonal.P l (1 - r ^ 2 / 2) = 2 ^ 26 * ser leg2 H (1 - r ^ 2 / 2) := by
    rw [ser, mul_sum, List.length_map]
    refine sum_congr rfl fun l hl => ?_
    have hl := mem_range.mp hl
    rw [leg2, if_pos (by omega)]
    have : (H.map Int.ofNat).getD l 0 = (H.getD l 0 : ℕ) := by simp [List.getD, hl]
    rw [this]; push_cast; ring
  have e : outP (at' r) (H.map Int.ofNat) e f = ev [19807040628566084398385987584, -(2305843009213693952 * e), 0, 2305843009213693952 * f] r +
      ((-1 : ℤ) : ℝ) * (ev [0, 1] r * linO (at' r) (H.map Int.ofNat) rad35) := rfl
  rw [e, l, s]
  simp only [ev_cons, ev_nil]; push_cast; ring

theorem oneOut_sound {X Y : ℤ} (hX : X = 2 * Y) {H : List ℕ} (hH : H.length ≤ 35) {e f : ℤ} (hf : 0 ≤ f) {cuts : List ℤ}
    (h : oneOut X Y (H.map Int.ofNat) e f cuts = true) {r : ℝ} (h0 : con% ≤ r) (h1 : r ≤ 2) :
    ser leg2 H (1 - r ^ 2 / 2) + (e - f * r ^ 2) / 2 ^ 33 ≤ r⁻¹ ∨ (e : ℝ) - f * r ^ 2 ≤ 0 ∧ ¬2048 ≤ last 1044 cuts := by
  simp only [oneOut, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h, g⟩ := h
  have rp : 0 < r := by linarith
  by_cases c : (1024 : ℝ) * r ≤ last 1044 cuts
  · left
    have R : Rel X (outP (pk X) (H.map Int.ofNat) e f) fun r => outP (at' r) (H.map Int.ofNat) e f :=
      (Rel.of X _).add (((Rel.of X _).mul (Rel.lin X (H.map Int.ofNat) rad35)).smul (-1))
    have a := R.posOn hX (by norm_num) h (x := r) (by push_cast; linarith) (by push_cast; exact c)
    rw [outP_at r H e f hH] at a
    have := pos_of_mul_pos_right a (by norm_num)
    rw [← one_div, le_div_iff₀ rp]; linarith
  · right
    have c := not_le.mp c
    rcases g with g | g
    · have : (2048 : ℝ) ≤ last 1044 cuts := by exact_mod_cast g
      linarith
    · have n : ¬2048 ≤ last 1044 cuts := fun g => by
        have : (2048 : ℝ) ≤ last 1044 cuts := by exact_mod_cast g
        linarith
      refine ⟨?_, n⟩
      have g2 : (e : ℝ) * 1048576 ≤ f * (last 1044 cuts * last 1044 cuts) := by exact_mod_cast g.2
      have g1 : (0 : ℝ) ≤ last 1044 cuts := by exact_mod_cast g.1
      have f0 : (0 : ℝ) ≤ f := by exact_mod_cast hf
      have : (last 1044 cuts : ℝ) * last 1044 cuts ≤ 1048576 * r ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this f0]

/-- **The outer inequality** from the check. -/
theorem outer_of {X Y : ℤ} {p : Pr} {H : List ℕ} {c0 c1 c2 c3 : List ℤ} (h : outOK X Y p H c0 c1 c2 c3 = true) : Outer leg2 p H := by
  simp only [outOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hH, hX, l0, h0, h1, h2, h3⟩ := h
  have hH := Nat.le_of_ble_eq_true hH
  intro r hr
  have a0 : ser leg2 H (1 - r ^ 2 / 2) ≤ r⁻¹ := by
    rcases oneOut_sound hX hH le_rfl h0 hr.1 hr.2 with g | g
    · simpa using g
    · exact absurd l0 g.2
  have key : ∀ (e f : ℕ) (E : ℝ) (cuts : List ℤ), oneOut X Y (H.map Int.ofNat) (e : ℕ) (f : ℕ) cuts = true →
      E = ((e : ℕ) - (f : ℕ) * r ^ 2) / 2 ^ 33 → E ≤ r⁻¹ - ser leg2 H (1 - r ^ 2 / 2) := fun e f E cuts h he => by
    rcases oneOut_sound hX hH (Int.natCast_nonneg f) h hr.1 hr.2 with g | g
    · push_cast at g; rw [he]; linarith
    · have := g.1
      push_cast at this
      have : E ≤ 0 := by rw [he]; exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
      linarith
  have k1 := key _ _ (p.k / 2 ^ 20 * (11796 / 8192 - r ^ 2)) _ h1 (by push_cast; ring)
  have k2 := key _ _ (p.a0 / 2 ^ 20 - p.b0 / 2 ^ 20 * r ^ 2) _ h2 (by push_cast; ring)
  have k3 := key _ _ (p.a1 / 2 ^ 20 - p.b1 / 2 ^ 20 * r ^ 2) _ h3 (by push_cast; ring)
  have := max_le (by linarith : (0 : ℝ) ≤ r⁻¹ - ser leg2 H (1 - r ^ 2 / 2)) (max_le k1 (max_le k2 k3))
  linarith
end T21.Face
#print axioms T21.Face.outer_of
