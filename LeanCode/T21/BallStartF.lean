import T21.BallStartK
import T21.RefKind
import T21.CellStep

/-! **The aligned start of a table**: sums over the 63 coordinates, the force and the energy of a table from the kernel numbers. -/

namespace T21.Start
open Finset CAP T21.Ref T21.Ref.Cert
open scoped RealInnerProductSpace

/-! ### The kernel functions -/

theorem sm_eq (f : ℕ → ℕ) (n : ℕ) : sm f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem smZ_eq (f : ℕ → ℤ) (n : ℕ) : smZ f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem al_sound {f : ℕ → Bool} {n : ℕ} (h : al f n = true) {k : ℕ} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : (f n && al f n) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with c | c
    · exact ih h.2 c
    · rw [c]; exact h.1
theorem frc {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := by
  cases v <;> rfl
theorem sqA_eq (z : ℤ) : ((sqA z : ℕ) : ℝ) = (z : ℝ) ^ 2 := by
  have : sqA z = z.natAbs * z.natAbs := by rw [sqA, frc]; rfl
  have h : (((z.natAbs * z.natAbs : ℕ) : ℤ) : ℝ) = ((z * z : ℤ) : ℝ) := by rw [Int.natAbs_mul_self]
  rw [Int.cast_natCast] at h
  rw [this, h]; push_cast; ring
theorem ssq_eq (t : ℕ → ℤ) (n : ℕ) : ((ssq t n : ℕ) : ℝ) = ∑ r ∈ range n, (t r : ℝ) ^ 2 := by
  rw [ssq, sm_eq]; push_cast; exact sum_congr rfl fun r _ => sqA_eq _
theorem lz_eq (C r : ℕ) : lz C r = Cell.kz C r := rfl

/-! ### The 63 coordinates -/

theorem sum63 (F : ℕ → ℝ) : ∑ r ∈ range 63, F r = ∑ i : Fin 21, ∑ k : Fin 3, F (3 * i + k) := by
  rw [sum_range, ← Fintype.sum_prod_type' (f := fun (i : Fin 21) (k : Fin 3) => F (3 * i + k))]
  refine (Fintype.sum_equiv (finProdFinEquiv (m := 21) (n := 3)) _ _ fun p => ?_).symm
  simp [finProdFinEquiv, add_comm]

theorem yc_at (d : Config) (i : Fin 21) (k : Fin 3) : Cell.yc d (3 * i + k) = d i k := by
  have a : Fin.ofNat 21 ((3 * (i : ℕ) + k) / 3) = i := by ext; simp; omega
  have b : Fin.ofNat 3 ((3 * (i : ℕ) + k) % 3) = k := by ext; simp
  unfold Cell.yc Cell.co
  rw [a, b]

theorem sum_inner_yc (d e : Config) : ∑ r ∈ range 63, Cell.yc d r * Cell.yc e r = ∑ i, ⟪d i, e i⟫ := by
  rw [sum63]
  refine sum_congr rfl fun i _ => ?_
  simp only [yc_at]
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun k _ => by simp [mul_comm]
theorem sum_sq_yc (d : Config) : ∑ r ∈ range 63, Cell.yc d r ^ 2 = mass d := by
  have := sum_inner_yc d d
  simp only [real_inner_self_eq_norm_sq, ← sq] at this
  exact this
theorem yc_sub (d e : Config) (r : ℕ) : Cell.yc (d - e) r = Cell.yc d r - Cell.yc e r := rfl

/-! ### Cauchy and Schwarz -/

theorem cs {a b : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ r ∈ range 63, a r ^ 2 ≤ A ^ 2) (hb : ∑ r ∈ range 63, b r ^ 2 ≤ B ^ 2) :
    |∑ r ∈ range 63, a r * b r| ≤ A * B := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hA hB)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_pow]
  exact mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem tri {a b : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ r ∈ range 63, a r ^ 2 ≤ A ^ 2) (hb : ∑ r ∈ range 63, b r ^ 2 ≤ B ^ 2) :
    ∑ r ∈ range 63, (a r + b r) ^ 2 ≤ (A + B) ^ 2 := by
  have c := (abs_le.mp (cs hA hB ha hb)).2
  have e : ∑ r ∈ range 63, (a r + b r) ^ 2 = ∑ r ∈ range 63, a r ^ 2 + 2 * ∑ r ∈ range 63, a r * b r + ∑ r ∈ range 63, b r ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  rw [e]; nlinarith

/-- **The inequality of the table, moved to the rounded centre.** -/
theorem flat_tab {d δ F G S0 S1 S2 : ℕ → ℝ} {lam pen E ρ ε N0 N1 N2 b0 b1 b2 ψ γ κ : ℝ} (hl : 0 ≤ lam) (hp : 0 ≤ pen) (h0 : 0 ≤ ρ) (hε : 0 ≤ ε) (hψ : 0 ≤ ψ)
    (n0 : 0 ≤ N0) (n1 : 0 ≤ N1) (n2 : 0 ≤ N2)
    (hd : ∑ r ∈ range 63, d r ^ 2 ≤ ρ ^ 2) (hδ : ∑ r ∈ range 63, δ r ^ 2 ≤ ε ^ 2)
    (s0 : ∑ r ∈ range 63, S0 r ^ 2 ≤ N0 ^ 2) (s1 : ∑ r ∈ range 63, S1 r ^ 2 ≤ N1 ^ 2) (s2 : ∑ r ∈ range 63, S2 r ^ 2 ≤ N2 ^ 2)
    (t0 : |∑ r ∈ range 63, S0 r * δ r| ≤ b0) (t1 : |∑ r ∈ range 63, S1 r * δ r| ≤ b1) (t2 : |∑ r ∈ range 63, S2 r * δ r| ≤ b2)
    (hF : ∑ r ∈ range 63, (F r - G r) ^ 2 ≤ ψ ^ 2) (hG : ∑ r ∈ range 63, G r * δ r ≤ γ)
    (near : lam * ∑ r ∈ range 63, d r ^ 2 ≤ E + pen * ((∑ r ∈ range 63, S0 r * d r) ^ 2 + (∑ r ∈ range 63, S1 r * d r) ^ 2 + (∑ r ∈ range 63, S2 r * d r) ^ 2) -
      ∑ r ∈ range 63, F r * d r)
    (fin : lam * (2 * ρ * ε + ε ^ 2) + E + pen * (2 * ρ * (N0 * b0 + N1 * b1 + N2 * b2)) + ψ * ρ + γ ≤ κ) :
    lam * ∑ r ∈ range 63, (d r + δ r) ^ 2 + ∑ r ∈ range 63, G r * (d r + δ r) ≤
      pen * ((∑ r ∈ range 63, S0 r * (d r + δ r)) ^ 2 + (∑ r ∈ range 63, S1 r * (d r + δ r)) ^ 2 + (∑ r ∈ range 63, S2 r * (d r + δ r)) ^ 2) + κ := by
  have lin : ∀ S : ℕ → ℝ, ∑ r ∈ range 63, S r * (d r + δ r) = ∑ r ∈ range 63, S r * d r + ∑ r ∈ range 63, S r * δ r := fun S => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  have a : ∑ r ∈ range 63, (d r + δ r) ^ 2 ≤ ∑ r ∈ range 63, d r ^ 2 + (2 * ρ * ε + ε ^ 2) := by
    have c := (abs_le.mp (cs h0 hε hd hδ)).2
    have e : ∑ r ∈ range 63, (d r + δ r) ^ 2 = ∑ r ∈ range 63, d r ^ 2 + 2 * ∑ r ∈ range 63, d r * δ r + ∑ r ∈ range 63, δ r ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e]; linarith
  have sf : ∀ {S : ℕ → ℝ} {N b : ℝ}, 0 ≤ N → ∑ r ∈ range 63, S r ^ 2 ≤ N ^ 2 → |∑ r ∈ range 63, S r * δ r| ≤ b →
      (∑ r ∈ range 63, S r * d r) ^ 2 ≤ (∑ r ∈ range 63, S r * (d r + δ r)) ^ 2 + 2 * ρ * (N * b) := fun {S N b} hN hS hb => by
    have u := cs hN h0 hS hd
    rw [lin]
    generalize ∑ r ∈ range 63, S r * d r = x at *
    generalize ∑ r ∈ range 63, S r * δ r = y at *
    have m := mul_le_mul u hb (abs_nonneg _) (mul_nonneg hN h0)
    rw [← abs_mul] at m
    have m := (abs_le.mp m).1
    nlinarith [sq_nonneg y]
  have f0 := sf n0 s0 t0
  have f1 := sf n1 s1 t1
  have f2 := sf n2 s2 t2
  have g : ∑ r ∈ range 63, G r * d r - ψ * ρ ≤ ∑ r ∈ range 63, F r * d r := by
    have c := (abs_le.mp (cs hψ h0 hF hd)).1
    have e : ∑ r ∈ range 63, (F r - G r) * d r = ∑ r ∈ range 63, F r * d r - ∑ r ∈ range 63, G r * d r := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e] at c; linarith
  have a := mul_le_mul_of_nonneg_left a hl
  have p := mul_le_mul_of_nonneg_left (add_le_add (add_le_add f0 f1) f2) hp
  rw [lin G]
  nlinarith

/-! ### The table -/

variable {D : Dat}

/-- The vectors of the table without the normalization. -/
noncomputable def raw (D : Dat) : Config := fun i => (1 / 2 ^ 34 : ℝ) • rawV D i

theorem raw_near (hu : ∀ i : Fin 21, unitOk D i = true) (i : Fin 21) : ‖tabC D i - raw D i‖ ≤ 1 / 2 ^ 34 := by
  have n := rawV_near (hu i)
  have p := rawV_pos (hu i)
  have e : tabC D i - raw D i = (‖rawV D i‖⁻¹ - 1 / 2 ^ 34) • rawV D i := by rw [sub_smul]; rfl
  rw [e, norm_smul, Real.norm_eq_abs]
  have : |‖rawV D i‖⁻¹ - 1 / 2 ^ 34| * ‖rawV D i‖ = |2 ^ 34 - ‖rawV D i‖| / 2 ^ 34 := by
    nth_rewrite 2 [← abs_of_pos p]
    rw [← abs_mul, ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34), ← abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34)]
    congr 1; field_simp
  rw [this]
  exact div_le_div_of_nonneg_right n (by positivity)

theorem raw_yc (D : Dat) (r : ℕ) (hr : r < 63) : Cell.yc (raw D) r = (xr D.x r : ℝ) / 2 ^ 34 := by
  obtain ⟨i, k, rfl⟩ : ∃ (i : Fin 21) (k : Fin 3), r = 3 * i + k := ⟨⟨r / 3, by omega⟩, ⟨r % 3, by omega⟩, by simp; omega⟩
  rw [yc_at]
  have e : raw D i k = 1 / 2 ^ 34 * rawV D i k := rfl
  rw [e]
  have : rawV D i k = (xr D.x (3 * i + k) : ℝ) := by
    fin_cases k <;> rfl
  rw [this]; ring

theorem raw_sum (hu : ∀ i : Fin 21, unitOk D i = true) : ∑ r ∈ range 63, (Cell.yc (tabC D) r - (xr D.x r : ℝ) / 2 ^ 34) ^ 2 ≤ (5 / 2 ^ 34) ^ 2 := by
  have e : ∑ r ∈ range 63, (Cell.yc (tabC D) r - (xr D.x r : ℝ) / 2 ^ 34) ^ 2 = mass (tabC D - raw D) := by
    rw [← sum_sq_yc]
    exact sum_congr rfl fun r hr => by rw [yc_sub, raw_yc D r (mem_range.mp hr)]
  rw [e]
  calc mass (tabC D - raw D) ≤ ∑ _i : Fin 21, ((1 : ℝ) / 2 ^ 34) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (raw_near hu i) 2
    _ ≤ (5 / 2 ^ 34) ^ 2 := by simp; norm_num

/-! ### One pair -/

section pair
variable {m : ℕ} (hu : ∀ i : Fin 21, unitOk D i = true) {i j : Fin 21} (ne : i ≠ j) (hp : pairOk D.x m i j = true)
include hu ne hp

theorem pair_len : 4 ≤ lM m i j ∧ (lM m i j : ℝ) - 3 ≤ 2 ^ 34 * ‖tabC D i - tabC D j‖ ∧ 2 ^ 34 * ‖tabC D i - tabC D j‖ ≤ lM m i j + 2 := by
  have b : Nat.beq i j = false := by
    rcases h : Nat.beq i j with _ | _
    · rfl
    · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) ne
  unfold pairOk at hp
  rw [b, cond_false, frc, frc] at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 : (lM m i j - 1) * (lM m i j - 1) ≤ dsq D.x i j := Nat.le_of_ble_eq_true h2
  have h3 : dsq D.x i j ≤ lM m i j * lM m i j := Nat.le_of_ble_eq_true h3
  have eD : ((dsq D.x i j : ℕ) : ℝ) = ‖rawV D i - rawV D j‖ ^ 2 := by
    rw [dsq, sm_eq, norm_xyz, sum_range_succ, sum_range_succ, sum_range_one]
    push_cast
    simp only [sqA_eq]
    have e : ∀ k : ℕ, ((Int.sub (xr D.x (Nat.add (Nat.mul 3 i) k)) (xr D.x (Nat.add (Nat.mul 3 j) k)) : ℤ) : ℝ) =
      (xr D.x (3 * i + k) : ℝ) - xr D.x (3 * j + k) := fun k => by
        change (((xr D.x (3 * i + k)) - xr D.x (3 * j + k) : ℤ) : ℝ) = _; push_cast; ring
    rw [e, e, e]; rfl
  have h2' : ((lM m i j : ℝ) - 1) ^ 2 ≤ ‖rawV D i - rawV D j‖ ^ 2 := by
    rw [← eD, sq]
    have : ((lM m i j - 1 : ℕ) : ℝ) = (lM m i j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast h2
  have h3' : ‖rawV D i - rawV D j‖ ^ 2 ≤ (lM m i j : ℝ) ^ 2 := by rw [← eD, sq]; exact_mod_cast h3
  have M4 : (4 : ℝ) ≤ lM m i j := by exact_mod_cast h1
  have l1 := le_of_sq_le_sq h2' (norm_nonneg _)
  have l2 := le_of_sq_le_sq h3' (by linarith)
  have q : |‖rawV D i - rawV D j‖ - 2 ^ 34 * ‖tabC D i - tabC D j‖| ≤ 2 := by
    have s : ∀ v : V, 2 ^ 34 * ‖v‖ = ‖(2 ^ 34 : ℝ) • v‖ := fun v => by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [s]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : rawV D i - rawV D j - (2 ^ 34 : ℝ) • (tabC D i - tabC D j) = (2 ^ 34 : ℝ) • (-(tabC D i - raw D i) + (tabC D j - raw D j)) := by
      simp only [raw, smul_add, smul_neg, smul_sub, smul_smul]; norm_num; abel
    rw [e, ← s]
    have t := (norm_add_le (-(tabC D i - raw D i)) (tabC D j - raw D j)).trans (add_le_add ((norm_neg _).trans_le (raw_near hu i)) (raw_near hu j))
    calc _ ≤ (2 : ℝ) ^ 34 * (1 / 2 ^ 34 + 1 / 2 ^ 34) := mul_le_mul_of_nonneg_left t (by positivity)
      _ = 2 := by norm_num
  have q := abs_le.mp q
  exact ⟨h1, by linarith, by linarith⟩

/-- `1 / c` and `1 / c ^ 3` between the kernel numbers. -/
theorem pair_inv : (w1 (lM m i j) : ℝ) / 2 ^ 40 ≤ ‖tabC D i - tabC D j‖⁻¹ ∧ ‖tabC D i - tabC D j‖⁻¹ ≤ (v1 (lM m i j) : ℝ) / 2 ^ 40 ∧
    (w3 (lM m i j) : ℝ) / 2 ^ 40 ≤ ‖tabC D i - tabC D j‖⁻¹ ^ 3 ∧ ‖tabC D i - tabC D j‖⁻¹ ^ 3 ≤ (v3 (lM m i j) : ℝ) / 2 ^ 40 := by
  obtain ⟨h1, h2, h3⟩ := pair_len hu ne hp
  generalize lM m i j = M at *
  generalize ‖tabC D i - tabC D j‖ = c at *
  have M4 : (4 : ℝ) ≤ M := by exact_mod_cast h1
  have c0 : 0 < c := by nlinarith
  have a0 : (0 : ℝ) < M + 2 := by linarith
  have b0 : (0 : ℝ) < M - 3 := by linarith
  have eb : ((M - 3 : ℕ) : ℝ) = (M : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have up : 2 ^ 34 / ((M : ℝ) + 2) ≤ c⁻¹ := by rw [div_le_iff₀ a0, inv_mul_eq_div, le_div_iff₀ c0]; linarith
  have dn : c⁻¹ ≤ 2 ^ 34 / ((M : ℝ) - 3) := by rw [le_div_iff₀ b0, inv_mul_eq_div, div_le_iff₀ c0]; linarith
  have p34 : (0 : ℝ) < 2 ^ 34 := by positivity
  refine ⟨le_trans ?_ up, dn.trans ?_, le_trans ?_ (pow_le_pow_left₀ (by positivity) up 3), (pow_le_pow_left₀ (by positivity) dn 3).trans ?_⟩
  · have h : w1 M * (M + 2) ≤ 18889465931478580854784 := Nat.div_mul_le_self _ _
    have h : (w1 M : ℝ) * (M + 2) ≤ 18889465931478580854784 := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) a0]; norm_num at h ⊢; exact h
  · have h : 18889465931478580854784 < (M - 3) * v1 M := Nat.lt_mul_div_succ _ (by omega)
    have h : (18889465931478580854784 : ℝ) < ((M - 3 : ℕ) : ℝ) * v1 M := by exact_mod_cast h
    rw [eb] at h
    rw [div_le_div_iff₀ b0 (by positivity)]; norm_num at h ⊢; linarith
  · have h : w3 M * ((M + 2) * ((M + 2) * (M + 2))) ≤ 5575186299632655785383929568162090376495104 := by
      have := Nat.div_mul_le_self 5575186299632655785383929568162090376495104 ((M + 2) * ((M + 2) * (M + 2)))
      unfold w3; rw [frc]; exact this
    have h : (w3 M : ℝ) * ((M + 2) * ((M + 2) * (M + 2))) ≤ 5575186299632655785383929568162090376495104 := by exact_mod_cast h
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at h ⊢; linarith
  · have h : 5575186299632655785383929568162090376495104 < ((M - 3) * ((M - 3) * (M - 3))) * v3 M := by
      have : 0 < (M - 3) * ((M - 3) * (M - 3)) := by have : 0 < M - 3 := by omega
                                                     positivity
      have := Nat.lt_mul_div_succ 5575186299632655785383929568162090376495104 this
      unfold v3; rw [frc]; exact this
    have h : (5575186299632655785383929568162090376495104 : ℝ) < (((M - 3 : ℕ) : ℝ) * (((M - 3 : ℕ) : ℝ) * ((M - 3 : ℕ) : ℝ))) * v3 M := by exact_mod_cast h
    rw [eb] at h
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at h ⊢; linarith
end pair
end T21.Start
