import T21.FanLongSound

/-! S24c, long edges: the energy certificate excludes `Data`. -/
noncomputable section
namespace T21.Long
open Finset Two
open scoped RealInnerProductSpace

variable {D : Da}

/-- The facts of `baseOk` that do not depend on the cell. -/
structure Base (D : Da) : Prop where
  ok : D.Ok
  X2 : D.X2 = 2 * D.H2
  m : D.m.length = 16
  rho : ∀ l ∈ Icc 1 15, 0 ≤ coefs D.S D.m l ∧ 1 ≤ coefs D.S D.m l * D.r l
  ser : ∀ r : ℝ, 0.6 ≤ r → r ≤ 2 → serD 0 D.m (1 - r^2/2) / D.S < r⁻¹
  q : ∀ c τ : ℝ, ∀ b : Bool, -1 ≤ τ → τ ≤ 0.954 → 0 < serD 0 (D.F b) τ
  g : ∀ (b : Bool) (τ : ℝ), serD 0 (D.G b) τ = τ * serD 0 (D.F b) τ
  lF : ∀ b, (D.F b).length = 16
  lG : ∀ b, (D.G b).length = 16
  j2 : ∀ l ∈ Icc 1 15, D.J.b2.getD l 0 = 0
  val : (D.base : ℝ) / 1000000000 ≤ (361 * coefs D.S D.m 0 - 19 * (∑ l ∈ range 16, coefs D.S D.m l)) / 2 + 19 * (D.I.mu / D.S + D.J.mu / D.S) -
    (∑ l ∈ Icc 1 15, D.r l * ((D.bI l 0)^2 + (D.bI l 1)^2 * Zonal.D l 1 1 + 4 * (D.bI l 2)^2 * Zonal.D l 2 1 + (D.bJ l 0)^2)) / 2 - U

theorem qOk_sound (hX : D.X = 2 * D.H) {F G : List ℤ} {cuts : List ℤ} (h : qOk D F G cuts = true) :
    F.length = 16 ∧ G.length = 16 ∧ (∀ τ : ℝ, -1 ≤ τ → τ ≤ 0.954 → 0 < serD 0 F τ) ∧ ∀ τ : ℝ, serD 0 G τ = τ * serD 0 F τ := by
  simp only [qOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨f, g⟩, ⟨p, l⟩, z⟩ := h
  refine ⟨f, g, fun τ h0 h1 => ?_, fun τ => ?_⟩
  · have a := (Rel.lin D.X F leg).posOn hX (by norm_num) p (x := τ) (by push_cast; linarith) (by rw [l]; push_cast; linarith)
    rw [lin_leg _ (by omega)] at a
    exact pos_of_mul_pos_right a (by norm_num)
  · have a := ev_zero z τ
    rw [ev_sub, ev_mul, ev_lin _ (by omega), ev_lin _ (by omega), ser_eq, ser_eq] at a
    simp only [ev_cons, ev_nil] at a
    push_cast at a
    linarith

theorem cost_eq (o : D.Ok) : ∑ l ∈ Icc 1 15, D.r l * ((D.bI l 0)^2 + (D.bI l 1)^2 * Zonal.D l 1 1 + 4 * (D.bI l 2)^2 * Zonal.D l 2 1 + (D.bJ l 0)^2) =
    (costI D : ℝ) / (4398046511104 * D.D₀) := by
  have R0 := o.R; have S0 := o.S; have D0 := o.D0
  rw [eq_div_iff (by positivity), costI, sumI_tab, o.r0, sum_mul]
  simp only [zero_mul, Int.cast_zero, zero_add]
  refine sum_congr rfl fun l hl => ?_
  have l16 : l < 16 := by have := (mem_Icc.mp hl).2; omega
  have h1 := rad_one 1 (by norm_num) l (by omega)
  have h2 := rad_one 2 (by norm_num) l (by omega)
  rw [show rad1 = rads 1 from rfl, show rad2 = rads 2 from rfl]
  push_cast
  rw [← h1, ← h2]
  simp only [Da.r, Da.bI, Da.bJ, Da.c, Da.D₀]; push_cast; field_simp; ring

theorem base_sound (h : baseOk D = true) : Base D := by
  simp only [baseOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hX, hX2⟩, ⟨R0, S0⟩, m, r0, al, ⟨sp, sl⟩, q0, q1, j2, v⟩ := h
  have R0' : (0 : ℝ) < D.R := by exact_mod_cast R0
  have S0' : (0 : ℝ) < D.S := by exact_mod_cast S0
  have o : D.Ok := ⟨hX, R0', S0', r0⟩
  have D0 := o.D0
  obtain ⟨f0, g0, a0, b0⟩ := qOk_sound hX q0
  obtain ⟨f1, g1, a1, b1⟩ := qOk_sound hX q1
  refine ⟨o, hX2, m, fun l hl => ?_, fun r h0 h1 => ?_, fun _ τ b h0 h1 => ?_, fun b τ => ?_, fun b => ?_, fun b => ?_, fun l hl => ?_, ?_⟩
  · have l16 : l < 16 := by have := (mem_Icc.mp hl).2; omega
    have l0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
    have a := List.all_eq_true.mp al l (List.mem_range.mpr l16)
    simp only [decide_eq_true_eq, l0, false_or] at a
    obtain ⟨_, a1, a2⟩ := a
    have a1 : (0 : ℝ) ≤ D.m.getD l 0 := by exact_mod_cast a1
    have a2 : (D.S * D.R : ℝ) ≤ D.m.getD l 0 * D.rho.getD l 0 := by exact_mod_cast a2
    refine ⟨div_nonneg a1 S0'.le, ?_⟩
    rw [coefs, Da.r, div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]; exact a2
  · exact resid_sound hX S0 (by omega) (by norm_num) sp (by linarith) (by push_cast; linarith) (by rw [sl]; push_cast; linarith)
  · cases b
    · exact a0 τ h0 h1
    · exact a1 τ h0 h1
  · cases b
    · exact b0 τ
    · exact b1 τ
  · cases b <;> assumption
  · cases b <;> assumption
  · have l16 : l < 16 := by have := (mem_Icc.mp hl).2; omega
    simpa using List.all_eq_true.mp j2 l (List.mem_range.mpr l16)
  · rw [cost_eq o]
    have s : ∑ l ∈ range 16, coefs D.S D.m l = (sumI D.m : ℝ) / D.S := by rw [sumI_16 m, sum_div]; rfl
    rw [s, coefs, U]
    have v : (8796093022208000000000 * (D.D₀ * D.base) : ℝ) ≤ 1000000000 * (4398046511104000000000 *
      (D.R * D.S * (361 * D.m.getD 0 0 - 19 * sumI D.m + 38 * (D.I.mu + D.J.mu))) - 1000000000 * costI D - 1474591305024268350259200 * D.D₀) := by
      exact_mod_cast v
    rw [div_le_iff₀ (by norm_num)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 8796093022208000000000 * D.D₀)
    refine (by linarith : (8796093022208000000000 * D.D₀ * D.base : ℝ) ≤ _).trans (v.trans_eq ?_)
    simp only [Da.D₀]; push_cast; field_simp; ring

/-- The value of the shift of a mark at a point. -/
theorem mark_eval (b0 b1 b2 : List ℤ) (b : ℕ → ℕ → ℝ) (hb : ∀ l ∈ Icc 1 15, b l 0 = D.c b0 l ∧ b l 1 = D.c b1 l ∧ b l 2 = D.c b2 l) {x e z : V}
    (O : Ortho x e) (hz : ‖z‖ = 1) (γ : ℝ) :
    ∑ l ∈ Icc 1 15, ⟪mshift b x e γ l, feat l z⟫ = (Zz b0 0 ⟪x, z⟫ + (γ * ⟪e, z⟫) * Zz b1 1 ⟪x, z⟫ +
      (2 * (γ * ⟪e, z⟫)^2 - γ^2 * (1 - ⟪x, z⟫^2)) * Zz b2 2 ⟪x, z⟫) / D.S := by
  simp only [Zz, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨h0, h1, h2⟩ := hb l hl
  rw [mshift_eval b O hz, mF, h0, h1, h2]
  simp only [Da.c]; ring

/-- The planes contribute a nonnegative amount at every point. -/
theorem planes_pos (B : Base D) (nv : Pl → V) (L : List Pl) {z : V} (hz : ‖z‖ = 1) (hn : ∀ p ∈ L, ‖nv p‖ = 1) (M0 : ∀ p ∈ L, (0 : ℝ) < p.M)
    (sm : ∀ p ∈ L, (p.S : ℝ) / p.M ≤ 0.954) (le : ∀ p ∈ L, ⟪nv p, z⟫ ≤ p.S / p.M) :
    0 ≤ (L.map fun p => D.g p 0).sum + ∑ l ∈ Icc 1 15, ⟪D.W nv L l, feat l z⟫ := by
  have S0 := B.ok.S
  simp only [W_eval nv L hz hn, sum_sumL, ← List.sum_map_add]
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have τ0 : -1 ≤ ⟪nv p, z⟫ := by
    have := (abs_le.mp (abs_real_inner_le_norm (nv p) z)).1; rwa [hn p hp, hz, one_mul] at this
  have h1 := le p hp
  have q := B.q 0 _ p.cls τ0 (h1.trans (sm p hp))
  have g := B.g p.cls ⟪nv p, z⟫
  have M := M0 p hp
  have e : D.g p 0 + ∑ l ∈ Icc 1 15, D.g p l * Zonal.P l ⟪nv p, z⟫ = (p.S / p.M - ⟪nv p, z⟫) * serD 0 (D.F p.cls) ⟪nv p, z⟫ / D.S := by
    have a : D.g p 0 + ∑ l ∈ Icc 1 15, D.g p l * Zonal.P l ⟪nv p, z⟫ = (p.S * serD 0 (D.F p.cls) ⟪nv p, z⟫ - p.M * serD 0 (D.G p.cls) ⟪nv p, z⟫) / (p.M * D.S) := by
      rw [serD_16 (B.lF _), serD_16 (B.lG _)]
      have : ∑ l ∈ Icc 1 15, D.g p l * Zonal.P l ⟪nv p, z⟫ = (p.S * (∑ l ∈ Icc 1 15, ((D.F p.cls).getD l 0 : ℝ) * Zonal.P l ⟪nv p, z⟫) -
          p.M * ∑ l ∈ Icc 1 15, ((D.G p.cls).getD l 0 : ℝ) * Zonal.P l ⟪nv p, z⟫) / (p.M * D.S) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun l _ => by simp only [Da.g, gI]; push_cast; ring
      rw [this]
      simp only [Da.g, gI]; push_cast; ring
    rw [a, g]; field_simp
  rw [e]
  have := sub_nonneg.mpr h1
  positivity

/-- The facts of `validOk`. -/
theorem valid_sound {b : Bx} {p : Pl} (h : validOk b p = true) {t u w : ℝ} (m : b.Mem t u w) (t1 : t ≤ 1) :
    (0 : ℝ) < p.M ∧ (0 : ℝ) < p.S ∧ (p.S : ℝ)^2 + p.A^2 + p.B^2 = p.M^2 ∧ (p.S : ℝ) / p.M ≤ 0.954 ∧
      (p.A / p.S : ℝ) * u + p.B / p.S * w ≤ 1 - t ∧ |(p.B / p.S : ℝ)| * (1 - t) ≤ 0.31448 * (p.A / p.S * u + p.B / p.S * w) ∧
      ∀ x : ℝ, 0 ≤ x → p.M * (1 - x^2/2) = p.S * t + p.A * u + p.B * w → (p.x0 : ℝ) ≤ 1000 * x ∧ 1000 * x ≤ p.x1 := by
  simp only [validOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨M0, S0, x0, x01, n, s⟩, h1, h2, h3, h4, h5⟩ := h
  have M0 : (0 : ℝ) < p.M := by exact_mod_cast M0
  have S0 : (0 : ℝ) < p.S := by exact_mod_cast S0
  have x0 : (0 : ℝ) ≤ p.x0 := by exact_mod_cast x0
  have x01 : (p.x0 : ℝ) ≤ p.x1 := by exact_mod_cast x01
  have n : (p.S * p.S + p.A * p.A + p.B * p.B : ℝ) = p.M * p.M := by exact_mod_cast n
  have s : (1000 * p.S : ℝ) ≤ 954 * p.M := by exact_mod_cast s
  have h1 := linOk_sound h1 m
  have h2 := linOk_sound h2 m
  have h3 := linOk_sound h3 m
  have h4 := linOk_sound h4 m
  have h5 := linOk_sound h5 m
  push_cast at h1 h2 h3 h4 h5
  refine ⟨M0, S0, by linarith, by rw [div_le_iff₀ M0]; linarith, ?_, ?_, fun x hx e => ⟨?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ S0]; linarith
  · rw [abs_div, abs_of_pos S0, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc,
      div_le_div_iff_of_pos_right S0]
    rcases abs_cases (p.B : ℝ) with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;> linarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    refine le_of_mul_le_mul_left ?_ M0
    linarith
  · refine le_of_sq_le_sq ?_ (x0.trans x01)
    refine le_of_mul_le_mul_left ?_ M0
    linarith

end T21.Long
