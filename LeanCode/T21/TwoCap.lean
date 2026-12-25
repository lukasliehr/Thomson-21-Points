import T21.TwoChecks
import T21.TwoRadial
import T21.TwoBound
import T21.Interface

/-! A10 from the certificate C06: the bound with one mark. -/
noncomputable section
namespace T21.Two
open Finset Zonal
open scoped RealInnerProductSpace

/-- The certificates use the threshold rounded up to six decimals. -/
theorem U_le6 : U ≤ 167641623 / 1000000 := by norm_num [U]

theorem residO_at (r : ℝ) (S : ℤ) (h : List ℤ) (hh : h.length ≤ 22) :
    residO (at' r) S h = 4398046511104 * (S - r * serD 0 h (1 - r^2/2)) := by
  have e : residO (at' r) S h =
      ev [4398046511104 * S] r + ((-1 : ℤ) : ℝ) * (ev [0, 1] r * linO (at' r) h rad0) := rfl
  rw [e, show rad0 = rads 0 from rfl, lin_rad 0 (by norm_num) h hh]
  simp only [ev_cons, ev_nil]; push_cast; ring

theorem resid_rel (X S : ℤ) (h : List ℤ) :
    Rel X (residO (pk X) S h) fun r => residO (at' r) S h :=
  (Rel.of X _).add (((Rel.of X _).mul (Rel.lin X h rad0)).smul (-1))

/-- The minorant of `1/r` on an interval. -/
theorem resid_sound {X H S : ℤ} (hX : X = 2 * H) (hS : 0 < S) {h : List ℤ} (hh : h.length ≤ 22)
    {n : ℕ} {d c : ℤ} {l : List ℤ} (hd : 0 < d) (hs : posOn X H n (residO (pk X) S h) d c l = true)
    {r : ℝ} (r0 : 0 < r) (h0 : (c : ℝ) ≤ d * r) (h1 : d * r ≤ last c l) :
    serD 0 h (1 - r^2/2) / S < r⁻¹ := by
  have a := (resid_rel X S h).posOn hX hd hs h0 h1
  rw [residO_at r S h hh] at a
  have S0 : (0 : ℝ) < S := Int.cast_pos.mpr hS
  have b : r * serD 0 h (1 - r^2/2) < S := by linarith
  rw [div_lt_iff₀ S0, inv_mul_eq_div, lt_div_iff₀ r0]
  linarith

def coefs (S : ℤ) (h : List ℤ) (l : ℕ) : ℝ := (h.getD l 0 : ℝ) / S

theorem hs_serD (S : ℤ) (h : List ℤ) (N : ℕ) (hN : h.length = N + 1) (t : ℝ) :
    hs N (coefs S h) t = serD 0 h t / S := by
  rw [hs, serD, hN, sum_div]
  exact sum_congr rfl fun l _ => by rw [coefs, P]; ring

theorem sumI_eq (l : List ℤ) : (sumI l : ℝ) = ∑ i ∈ range l.length, (l.getD i 0 : ℝ) := by
  induction l with
  | nil => simp [sumI]
  | cons a l ih =>
    rw [sumI, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; push_cast; rw [ih]; ring

theorem costI_eq (r q : List ℤ) (h : r.length = q.length) :
    (costI r q : ℝ) = ∑ i ∈ range q.length, (r.getD i 0 : ℝ) * (q.getD i 0 : ℝ)^2 := by
  induction r generalizing q with
  | nil => cases q with
    | nil => simp [costI]
    | cons b q => simp at h
  | cons a r ih => cases q with
    | nil => simp at h
    | cons b q =>
      rw [costI, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]; push_cast
      rw [ih q (by simpa using h)]; ring

theorem payOk_sound {T : ℤ} {h q r : List ℤ} (k : payOk T h q r = true) :
    h.length = q.length ∧ r.length = q.length ∧ ∀ i < q.length, 0 ≤ h.getD i 0 ∧
      (T ≤ h.getD i 0 * r.getD i 0 ∨ q.getD i 0 = 0) := by
  induction h generalizing q r with
  | nil => cases q <;> cases r <;> simp_all [payOk]
  | cons a h ih =>
    cases q with
    | nil => simp [payOk] at k
    | cons b q => cases r with
      | nil => simp [payOk] at k
      | cons c r =>
        simp only [payOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at k
        obtain ⟨i1, i2, i3⟩ := ih k.2.2
        refine ⟨by simp [i1], by simp [i2], fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨k.1, k.2.1⟩
        | succ i => simpa using i3 i (by simpa using hi)

theorem sum_Icc_shift (N : ℕ) (f : ℕ → ℝ) : ∑ l ∈ Icc 1 N, f l = ∑ i ∈ range N, f (i+1) := by
  have : Icc 1 N = (range N).image (· + 1) := by
    ext x; simp only [mem_Icc, mem_image, mem_range]
    exact ⟨fun h => ⟨x - 1, by omega, by omega⟩, by rintro ⟨a, h, rfl⟩; omega⟩
  rw [this, sum_image (by intro a _ b _ h; simpa using h)]

theorem feat_norm (n : ℕ) {x : V} (hx : ‖x‖ = 1) : ‖feat n x‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_feat n hx hx, real_inner_self_eq_norm_sq, hx, one_pow, P_one]

theorem chord_pos {Y : Config} (hy : admissible Y) {i j : Label} (h : i ≠ j) : 0 < ‖Y i - Y j‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne h))

theorem chord_le {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) : ‖Y i - Y j‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [hy, hy]; norm_num)

/-- The cap inequality at the height `t / 1000`; no stationarity is needed. -/
theorem cap_of_check {D : CapData} (h : capCheck D = true) {Y : Config} (hY : admissible Y) (hU : energy Y ≤ U) :
    Cap Y (D.t / 1000) := by
  simp only [capCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hX, hS, hR, hl, hq, hp, hc, hc', hm, hm', hE⟩ := h
  intro n hn
  by_contra no
  push Not at no
  have hy := hY.2
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have R0 : (0 : ℝ) < D.R := Int.cast_pos.mpr hR
  obtain ⟨-, l2, pay⟩ := payOk_sound hp
  rw [hq] at pay
  have tl : ∀ i, D.h.tail.getD i 0 = D.h.getD (i+1) 0 := by intro i; cases D.h <;> simp
  let q : ℕ → ℝ := fun l => (D.q.getD (l-1) 0 : ℝ) / D.S
  let ρ : ℕ → ℝ := fun l => (D.rho.getD (l-1) 0 : ℝ) / D.R
  have E := free_energy hy univ 15 (coefs D.S D.h) (fun l => q l • feat l n)
    (fun l => ρ l * (q l)^2)
    (by
      intro l hl
      obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by have := (mem_Icc.mp hl).1; omega⟩
      have hi : i < 15 := by have := (mem_Icc.mp hl).2; omega
      obtain ⟨p0, p1⟩ := pay i hi
      rw [tl] at p0 p1
      have c0 : 0 ≤ coefs D.S D.h (i+1) := div_nonneg (Int.cast_nonneg p0) S0.le
      rcases p1 with p1 | p1
      · have a := pays_of c0 (ρ := ρ (i+1)) (by
          simp only [coefs, ρ, Nat.add_sub_cancel]
          rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
          exact_mod_cast p1) (q (i+1) • feat (i+1) n)
        rwa [norm_smul, mul_pow, feat_norm _ hn, mul_one, Real.norm_eq_abs, sq_abs] at a
      · have z : q (i+1) = 0 := by
          show ((D.q.getD i 0 : ℤ) : ℝ) / D.S = 0
          rw [p1]; simp
        simp only [z, zero_smul]
        simpa using pays_zero (n := i+1) c0)
    (fun _ _ => 0) (fun i j hij => by
      rw [add_zero, hs_serD _ _ 15 hl, inner_eq_chord hy]
      have r2 := chord_le hy i j
      have r0 := chord_pos hY hij
      refine (resid_sound hX hS (by omega) (by norm_num) hc r0 ?_ ?_).le
      · push_cast; positivity
      · rw [hc']; push_cast; linarith)
  rw [← energy_double] at E
  have inner : ∀ i, (D.m : ℝ) / D.S ≤ ∑ l ∈ Icc 1 15, ⟪q l • feat l n, feat l (Y i)⟫ := by
    intro i
    have a := (Rel.lin D.X (-D.m :: D.q) leg).posOn hX (by norm_num) hm (x := ⟪n, Y i⟫)
      (by
        have := abs_le.mp (abs_real_inner_le_norm n (Y i))
        rw [hn, hy] at this; push_cast; linarith)
      (by rw [hm']; have := no i; push_cast; linarith)
    rw [lin_leg _ (by simp [hq])] at a
    have b : 0 < serD 0 (-D.m :: D.q) ⟪n, Y i⟫ := by linarith
    rw [serD, List.length_cons, hq, sum_range_succ'] at b
    simp only [List.getD_cons_succ, List.getD_cons_zero] at b
    have z : Zonal.D 0 0 ⟪n, Y i⟫ = 1 := P_zero _
    rw [z] at b
    push_cast at b
    rw [sum_Icc_shift]
    have e : ∑ k ∈ range 15, ⟪q (k+1) • feat (k+1) n, feat (k+1) (Y i)⟫ =
        (∑ k ∈ range 15, (D.q.getD k 0 : ℝ) * Zonal.D (k+1) 0 ⟪n, Y i⟫) / D.S := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, inner_feat _ hn (hy i), P]
      simp only [q, Nat.add_sub_cancel]; ring
    rw [e, div_le_div_iff_of_pos_right S0]
    linarith
  have I := sum_le_sum fun i (_ : i ∈ (univ : Finset Label)) => inner i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at I
  rw [card_univ, Fintype.card_fin] at E
  have s1 : ∑ l ∈ range (15+1), coefs D.S D.h l = (sumI D.h : ℝ) / D.S := by
    rw [sumI_eq, hl, sum_div]; rfl
  have s2 : ∑ l ∈ Icc 1 15, ρ l * (q l)^2 = (costI D.rho D.q : ℝ) / (D.R * D.S^2) := by
    rw [sum_Icc_shift, costI_eq _ _ l2, hq, sum_div]
    refine sum_congr rfl fun k _ => ?_
    simp only [q, ρ, Nat.add_sub_cancel]; field_simp
  have z : D.h.headD 0 = D.h.getD 0 0 := by cases D.h <;> rfl
  rw [s1, s2] at E
  simp only [sum_const_zero, add_zero, coefs] at E
  rw [z] at hE
  have hE' : (2 * 167641623 * (D.S * D.S * D.R) : ℝ) <
    1000000 * ((441 * (D.h.getD 0 0 : ℤ) - 21 * sumI D.h + 42 * D.m) * (D.S * D.R) - costI D.rho D.q) := by
    exact_mod_cast hE
  have big : 2 * U < (441 * ((D.h.getD 0 0 : ℤ) : ℝ) - 21 * sumI D.h + 42 * D.m) / D.S -
      (costI D.rho D.q : ℝ) / (D.R * D.S^2) := by
    have e : (441 * ((D.h.getD 0 0 : ℤ) : ℝ) - 21 * sumI D.h + 42 * D.m) / D.S -
      (costI D.rho D.q : ℝ) / (D.R * D.S^2) =
      ((441 * ((D.h.getD 0 0 : ℤ) : ℝ) - 21 * sumI D.h + 42 * D.m) * (D.S * D.R) - costI D.rho D.q) /
        (D.S * D.S * D.R) := by field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left U_le6 zero_le_two).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have split : (441 * ((D.h.getD 0 0 : ℤ) : ℝ) - 21 * sumI D.h + 42 * D.m) / D.S =
      ((21 : ℕ) : ℝ)^2 * (((D.h.getD 0 0 : ℤ) : ℝ) / D.S) - ((21 : ℕ) : ℝ) * ((sumI D.h : ℝ) / D.S) +
        2 * (((21 : ℕ) : ℝ) * (D.m / D.S)) := by push_cast; ring
  rw [split] at big
  linarith

end T21.Two
