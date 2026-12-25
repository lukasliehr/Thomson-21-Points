import T21.CellStep2

/-! **The inequality of the table, seen from a later centre.** -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd
open scoped RealInnerProductSpace

/-- An inequality with a right side. -/
def Fbc (v : ℕ → ℝ) (P N B : ℕ) (x : ℝ) : Prop := ∃ M : ℕ → ℕ → ℤ, (P : ℤ) - N = ev M ∧ (∀ r < 64, ∀ s < 64, |M r s| ≤ B) ∧ U M v ≤ x

variable {v : ℕ → ℝ} {P N B P' N' B' : ℕ} {x y : ℝ}
theorem Fbc.of : Fac v P N B → Fbc v P N B 0 := id
theorem Fbc.fac : Fbc v P N B x → x ≤ 0 → Fac v P N B := fun ⟨M, a, b, c⟩ h => ⟨M, a, b, c.trans h⟩
theorem Fbc.congr (h : Fbc v P N B x) (e : x = y) : Fbc v P N B y := e ▸ h
theorem Fbc.add : Fbc v P N B x → Fbc v P' N' B' y → Fbc v (P + P') (N + N') (B + B') (x + y) := by
  rintro ⟨M, a, b, c⟩ ⟨M', a', b', c'⟩
  refine ⟨fun r s => M r s + M' r s, ?_, fun r hr s hs => ?_, by rw [U_add]; linarith⟩
  · rw [ev_add, ← a, ← a']; push_cast; ring
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (b r hr s hs) (b' r hr s hs))

theorem fdiv (n k : ℕ) : ((n / k : ℕ) : ℝ) ≤ n / k := Nat.cast_div_le
theorem cdiv (n k j : ℕ) (hk : k = j + 1) : (n : ℝ) / k ≤ ((n + j) / k : ℕ) := by
  have k0 : 0 < k := by omega
  rw [div_le_iff₀ (by exact_mod_cast k0)]
  have : n ≤ (n + j) / k * k := by
    have := Nat.lt_div_mul_add (a := n + j) k0
    omega
  exact_mod_cast this

variable {Y : Config}

/-- One functional. -/
theorem oldS_one {T : Tbl} {c s : ℕ} (p : ℕ) {u w b e : ℕ} (eu : u = dotN s c + 2097152 * sumN T.c) (ew : w = dotN s T.c + 2097152 * sumN c)
    (eb : b = u - w + (w - u)) (ee : e = (p * (b * b) + 8191) / 8192) (hb : b ≤ 2199023255552) :
    Fbc (vv c Y) (p * (8192 * (slOf s).n + (w * (slOf s).c + u * 2097152 * cN1))) (p * (8192 * (slOf s).p + (u * (slOf s).c + w * 2097152 * cN1)) + e * pB 4095)
      (p * 1180591620717411303424) (-(p * 2 ^ 13 * (∑ r ∈ range 63, (kz s r : ℝ) * (yc Y r - kz T.c r / 2 ^ 20)) ^ 2)) := by
  set β : ℤ := (u : ℤ) - w with hβ
  have ab : |β| = b := by
    rcases le_total u w with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have ab' : |β| ≤ 2199023255552 := by rw [ab]; exact_mod_cast hb
  have b2 : ((b * b : ℕ) : ℝ) = (β : ℝ) ^ 2 := by
    have : ((b * b : ℕ) : ℤ) = β ^ 2 := by rw [← sq_abs, ab]; push_cast; ring
    exact_mod_cast this
  have eβ : ∑ r ∈ range 63, kz s r * kz c r - ∑ r ∈ range 63, kz s r * kz T.c r = β := by rw [dot_k, dot_k, hβ, eu, ew]; push_cast; ring
  have cz : ∑ r ∈ range 63, (p : ℤ) * β * kz s r * (pB (64 * r) : ℤ) = p * β * (colN s - 2097152 * colN (ones 22 63)) := by
    rw [← col_k, mul_sum]; exact sum_congr rfl fun r _ => by ring
  have e0 : (e : ℤ) ≤ p * 590295810358705651712 := by
    have h1 : b * b ≤ 2199023255552 * 2199023255552 := Nat.mul_le_mul hb hb
    have h2 : p * (b * b) ≤ p * (2199023255552 * 2199023255552) := Nat.mul_le_mul_left _ h1
    have h3 : e ≤ p * 590295810358705651712 := by rw [ee]; omega
    exact_mod_cast h3
  refine ⟨fun r t => (-1 : ℤ) * (((p * 8192 : ℕ) : ℤ) * opr (kz s) r t + (brd (fun r => (p : ℤ) * β * kz s r) r t + cor e r t)), ?_, fun r _ t _ => ?_, ?_⟩
  · rw [ev_smul, ev_add, ev_add, ev_smul, sl_opr, ev_brd, ev_cor', cz, hβ, cN1]
    simp only [slOf]; push_cast; ring
  · have p0 : (0 : ℤ) ≤ p := Int.natCast_nonneg _
    have x := opr_le (a := kz s) (b := 2097152) (by norm_num) (kz_le s) r t
    have y := brd_le (l := fun r => (p : ℤ) * β * kz s r) (b := p * 2199023255552 * 2097152) (mul_nonneg (mul_nonneg p0 (by norm_num)) (by norm_num)) (fun r => by
      rw [abs_mul, abs_mul, abs_of_nonneg p0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ab' p0) (kz_le s r) (abs_nonneg _) (mul_nonneg p0 (by norm_num))) r t
    have w := cor_abs (e : ℤ) r t
    rw [Nat.abs_cast] at w
    have x' : |((p * 8192 : ℕ) : ℤ) * opr (kz s) r t| ≤ p * 8192 * (2097152 * 2097152) := by
      rw [abs_mul, Nat.abs_cast]; push_cast; exact mul_le_mul_of_nonneg_left x (mul_nonneg p0 (by norm_num))
    rw [abs_mul, abs_neg, abs_one, one_mul]
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    push_cast at x' ⊢; linarith
  · rw [U_smul, U_add, U_add, U_smul, U_opr, U_brd, U_cor2, vv63]
    set z := ∑ r ∈ range 63, (kz s r : ℝ) * vv c Y r with hz
    have e1 : ∑ r ∈ range 63, (((p : ℤ) * β * kz s r : ℤ) : ℝ) * vv c Y r = p * β * z := by
      rw [hz, mul_sum]; exact sum_congr rfl fun r _ => by push_cast; ring
    have e2 : ∑ r ∈ range 63, (kz s r : ℝ) * (yc Y r - kz T.c r / 2 ^ 20) = z + β / 2 ^ 20 := by
      rw [hz, sum_vv fun r x => (kz s r : ℝ) * x, ← eβ]
      push_cast
      rw [← sum_sub_distrib, sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    have h := cdiv (p * (b * b)) 8192 8191 rfl
    rw [← ee, Nat.cast_mul, b2] at h
    rw [e1, e2]
    push_cast at h ⊢
    have h' := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (1 / 2 ^ 7) ^ 2)
    ring_nf at h' ⊢
    linarith

/-- The table seen from `c`, without the functionals. -/
theorem oldT_one {T : Tbl} {c W a u v w k : ℕ} (t : ℕ) (eW : (W : ℤ) = ∑ r ∈ range 63, (kz c r - kz T.c r) ^ 2)
    (eu : u = dotN T.f c + 2097152 * sumN T.c) (ev' : v = dotN T.f T.c + 2097152 * sumN c)
    (ew : w = a * W / 8192 + t * (u + T.k) / 64) (ek : k = (t * (v + T.K) + 63) / 64) :
    Fbc (vv c Y) (a * (8192 * gN + colN c * pB 63) + 64 * t * (colN T.f * pB 63) + w * pB 4095)
      (a * (colN T.c * pB 63) + 64 * t * (2097152 * cN1) + k * pB 4095) (a * 8388608 + 64 * t * 2097152 + (w - k + (k - w)))
      (a * 2 ^ 13 * ∑ r ∈ range 63, (yc Y r - kz T.c r / 2 ^ 20) ^ 2 + t * 2 ^ 20 * ∑ r ∈ range 63, kz T.f r / 2 ^ 20 * (yc Y r - kz T.c r / 2 ^ 20) -
        t * ((T.K : ℝ) - T.k) / 2 ^ 20) := by
  have cz : ∑ r ∈ range 63, (a : ℤ) * (kz c r - kz T.c r) * (pB (64 * r) : ℤ) = a * (colN c - colN T.c) := by
    have : ∑ r ∈ range 63, (a : ℤ) * (kz c r - kz T.c r) * (pB (64 * r) : ℤ) = a * (∑ r ∈ range 63, kz c r * (pB (64 * r) : ℤ) - ∑ r ∈ range 63, kz T.c r * (pB (64 * r) : ℤ)) := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun r _ => by ring
    rw [this, col_k, col_k]; ring
  have eβ : ∑ r ∈ range 63, kz T.f r * kz c r - ∑ r ∈ range 63, kz T.f r * kz T.c r = (u : ℤ) - v := by rw [dot_k, dot_k, eu, ev']; push_cast; ring
  have a0 : (0 : ℤ) ≤ a := Int.natCast_nonneg _
  have t0 : (0 : ℤ) ≤ t := Int.natCast_nonneg _
  refine ⟨fun r s => dgm (a * 8192 : ℕ) r s + (brd (fun r => (a : ℤ) * (kz c r - kz T.c r)) r s + (brd (fun r => 64 * (t : ℤ) * kz T.f r) r s +
    cor ((w : ℤ) - k) r s)), ?_, fun r _ s _ => ?_, ?_⟩
  · rw [ev_add, ev_add, ev_add, ev_dgm, ev_brd, ev_brd, ev_cor', ← gN_z, cz, col_smul, cN1]; push_cast; ring
  · have x := cor_abs ((w : ℤ) - k) r s
    have x' : |(w : ℤ) - k| = ((w - k + (k - w) : ℕ) : ℤ) := by
      rcases le_total w k with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    rw [x'] at x
    have b := dgm_le (a * 8192 : ℕ) r s
    rw [Nat.abs_cast] at b
    have d := brd_le (l := fun r => (a : ℤ) * (kz c r - kz T.c r)) (b := a * 4194304) (mul_nonneg a0 (by norm_num)) (fun r => by
      have x := abs_le.mp (kz_le c r); have y := abs_le.mp (kz_le T.c r)
      rw [abs_mul, abs_of_nonneg a0]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) a0) r s
    have f := brd_le (l := fun r => 64 * (t : ℤ) * kz T.f r) (b := 64 * t * 2097152) (mul_nonneg (mul_nonneg (by norm_num) t0) (by norm_num)) (fun r => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) t0)]
      exact mul_le_mul_of_nonneg_left (kz_le T.f r) (mul_nonneg (by norm_num) t0)) r s
    refine (abs_add_le _ _).trans ((add_le_add_right ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _).trans ?_)
    rw [Nat.cast_add _ (w - k + (k - w))]
    generalize ((w - k + (k - w) : ℕ) : ℤ) = q at *
    push_cast at b ⊢; linarith
  · rw [U_add, U_add, U_add, U_dgm, U_brd, U_brd, U_cor2, vv63, sum_vv fun _ x => x ^ 2, sum_vv fun r x => (((a : ℤ) * (kz c r - kz T.c r) : ℤ) : ℝ) * x]
    have eW : (W : ℝ) = ∑ r ∈ range 63, ((kz c r : ℝ) - kz T.c r) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) eW; push_cast at this; exact this
    have eβ : ∑ r ∈ range 63, (kz T.f r : ℝ) * kz c r - ∑ r ∈ range 63, (kz T.f r : ℝ) * kz T.c r = (u : ℝ) - v := by
      have := congrArg (fun z : ℤ => (z : ℝ)) eβ; push_cast at this; exact this
    have key : ∑ r ∈ range 63, (yc Y r - kz T.c r / 2 ^ 20) ^ 2 = ∑ r ∈ range 63, (yc Y r - kz c r / 2 ^ 20) ^ 2 +
        2 / 2 ^ 20 * ∑ r ∈ range 63, ((kz c r : ℝ) - kz T.c r) * (yc Y r - kz c r / 2 ^ 20) + 1 / 2 ^ 40 * (W : ℝ) := by
      rw [eW, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    have m : ∑ r ∈ range 63, (((a : ℤ) * (kz c r - kz T.c r) : ℤ) : ℝ) * (yc Y r - kz c r / 2 ^ 20) = (a : ℝ) * ∑ r ∈ range 63, ((kz c r : ℝ) - kz T.c r) * (yc Y r - kz c r / 2 ^ 20) := by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by push_cast; ring
    have m2 : ∑ r ∈ range 63, ((64 * (t : ℤ) * kz T.f r : ℤ) : ℝ) * vv c Y r =
        64 * t * (2 ^ 20 * ∑ r ∈ range 63, kz T.f r / 2 ^ 20 * (yc Y r - kz T.c r / 2 ^ 20) - ((u : ℝ) - v) / 2 ^ 20) := by
      rw [sum_vv fun r x => ((64 * (t : ℤ) * kz T.f r : ℤ) : ℝ) * x, ← eβ, ← sum_sub_distrib, sum_div, mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun r _ => by push_cast; ring
    have h1 := fdiv (a * W) 8192
    have h2 := fdiv (t * (u + T.k)) 64
    have h3 := cdiv (t * (v + T.K)) 64 63 rfl
    rw [← ek] at h3
    have h4 : (w : ℝ) = ((a * W / 8192 : ℕ) : ℝ) + ((t * (u + T.k) / 64 : ℕ) : ℝ) := by rw [ew]; push_cast; ring
    have h5 : ((w : ℝ) - k) / 2 ^ 14 ≤ (a * W / 8192 + t * (u + T.k) / 64 - t * (v + T.K) / 64) / 2 ^ 14 := by
      rw [h4]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      push_cast at h1 h2 h3 ⊢
      linarith
    rw [key, m, m2]
    push_cast
    ring_nf at h5 ⊢
    linarith

/-- The multiplied inequality of the table. -/
theorem oldT_neg {T : Tbl} {l : List ℕ} (h : TabIn T l Y) (t : ℕ) {a p : ℕ} (ea : a = t * T.lam / 8192) (ep : p = (t * T.pen + 9007199254740991) / 9007199254740992) :
    a * 2 ^ 13 * ∑ r ∈ range 63, (yc Y r - kz T.c r / 2 ^ 20) ^ 2 + t * 2 ^ 20 * ∑ r ∈ range 63, kz T.f r / 2 ^ 20 * (yc Y r - kz T.c r / 2 ^ 20) -
        t * ((T.K : ℝ) - T.k) / 2 ^ 20 - p * 2 ^ 13 * sqR (l.take 3) (fun r => yc Y r - kz T.c r / 2 ^ 20) ≤ 0 := by
  unfold TabIn at h
  have s0 : 0 ≤ sqR (l.take 3) (fun r => yc Y r - kz T.c r / 2 ^ 20) := List.sum_nonneg fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; positivity
  have m0 : 0 ≤ ∑ r ∈ range 63, (yc Y r - (kz T.c r : ℝ) / 2 ^ 20) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := fdiv (t * T.lam) 8192
  have h2 := cdiv (t * T.pen) 9007199254740992 9007199254740991 rfl
  rw [← ea] at h1
  rw [← ep] at h2
  push_cast at h1 h2
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  generalize ∑ r ∈ range 63, (yc Y r - (kz T.c r : ℝ) / 2 ^ 20) ^ 2 = A at *
  generalize ∑ r ∈ range 63, (kz T.f r : ℝ) / 2 ^ 20 * (yc Y r - kz T.c r / 2 ^ 20) = L at *
  generalize sqR (l.take 3) (fun r => yc Y r - (kz T.c r : ℝ) / 2 ^ 20) = S at *
  have g1 := mul_le_mul_of_nonneg_right h1 m0
  have g2 := mul_le_mul_of_nonneg_right h2 s0
  have g := mul_le_mul_of_nonneg_left h t0
  ring_nf at g g1 g2 ⊢
  linarith
end T21.Ref.Cell
