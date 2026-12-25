import T21.FanLong
import T21.TwoFourFree

/-! Soundness of the checks of `FanLong.lean` for the free points. -/
noncomputable section
namespace T21.Long
open Finset Two

/-- `∑ b_l P_l^(k)(t)`, not divided by the unit. -/
def Zz (b : List ℤ) (k : ℕ) (t : ℝ) : ℝ := ∑ l ∈ Icc 1 15, (b.getD l 0 : ℝ) * Zonal.D l k t

variable {D : Da} {M : Mk}

theorem quad_pos {A B d w T : ℝ} (d0 : 0 < d) (h : B^2 < 4 * (A * d)) (_ : w^2 ≤ T) : 0 < A + B * w + d * w^2 := by
  have : 0 < 4 * d * (A + B * w + d * w^2) := by nlinarith [sq_nonneg (2 * d * w + B)]
  exact pos_of_mul_pos_right this (by linarith)

theorem four_t {r t : ℝ} (ht : t = 1 - r^2/2) : 4 * (1 - t^2) = 4 * r^2 - r^4 := by rw [ht]; ring

/-- `1 - t^2` increases with the distance up to `√2`. -/
theorem height_mono {r y : ℝ} (r0 : 0 ≤ r) (ry : r ≤ y) (y2 : y^2 ≤ 2) : 4 * r^2 - r^4 ≤ 4 * y^2 - y^4 := by
  have a : r^2 ≤ y^2 := pow_le_pow_left₀ r0 ry 2
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (by linarith : 0 ≤ 4 - r^2 - y^2)]

/-- The multiplier of `-u` pays for the multiplier `j` of `-u^2`. -/
theorem side_term {j m u T : ℝ} (j0 : 0 ≤ j) (m0 : 0 ≤ m) (h : j^2 * T ≤ m^2) (uT : u^2 ≤ T) (u0 : u ≤ 0) : m * u + j * u^2 ≤ 0 := by
  have a : (j * -u)^2 ≤ m^2 := by
    have := mul_le_mul_of_nonneg_left uT (sq_nonneg j); nlinarith
  have b : j * -u ≤ m := le_of_sq_le_sq a m0
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (neg_nonneg.mpr u0)]

theorem piece_side {j m y : ℤ} {r t : ℝ} (r0 : 0 < r) (g : 8000 * r ≤ y) (y1 : (y : ℝ) ≤ 8160) (ht : t = 1 - r^2/2)
    (h : j * j * (y * y * (256000000 - y * y)) ≤ 16384000000000000 * (m * m)) : (j : ℝ)^2 * (1 - t^2) ≤ (m : ℝ)^2 := by
  have h : (j * j * (y * y * (256000000 - y * y)) : ℝ) ≤ 16384000000000000 * (m * m) := by exact_mod_cast h
  have T := four_t ht
  have z : (0 : ℝ) ≤ y / 8000 := by linarith
  have hm := height_mono r0.le (y := y / 8000) (by linarith) (by nlinarith only [z, (by linarith : (y : ℝ) / 8000 ≤ 1.02)])
  have a := mul_le_mul_of_nonneg_left hm (sq_nonneg (j : ℝ))
  have e : (j : ℝ)^2 * (4 * (y / 8000)^2 - (y / 8000)^4) = j * j * (y * y * (256000000 - y * y)) / 4096000000000000 := by ring
  rw [e, ← T] at a
  linarith only [a, h]

theorem piece_pos (hX : D.X2 = 2 * D.H2) (S0 : (0 : ℝ) < D.S) {nh x k j m y : ℤ}
    (g1 : posOn D.X2 D.H2 27 (frD (pk D.X2) (k + j) (linO (pk D.X2) (scaleL 1 M.b2) rad2)) 8000 x [y] = true)
    (g2 : posOn D.X2 D.H2 63 (frQ (pk D.X2) (frA (pk D.X2) D M nh k (linO (pk D.X2) (scaleL 1 M.b0) rad0) (linO (pk D.X2) (scaleL 1 M.b2) rad2))
      (frB (pk D.X2) M m (linO (pk D.X2) (scaleL 1 M.b1) rad1)) (frD (pk D.X2) (k + j) (linO (pk D.X2) (scaleL 1 M.b2) rad2))) 8000 x [y] = true)
    {r t : ℝ} (r0 : 0 < r) (h0 : (x : ℝ) ≤ 8000 * r) (g : 8000 * r ≤ y) (ht : t = 1 - r^2/2) :
    0 < 2 * Zz M.b2 2 t + (k + j) ∧ (M.c / r^3 + Zz M.b1 1 t + m)^2 <
      4 * ((D.S / r + Zz M.b0 0 t - M.mu - (1-t^2) * Zz M.b2 2 t - k * (nh / 100 * (1-t^2))) * (2 * Zz M.b2 2 t + (k + j))) := by
  have z0 := Rel.lin D.X2 (scaleL 1 M.b0) rad0
  have z1 := Rel.lin D.X2 (scaleL 1 M.b1) rad1
  have z2 := Rel.lin D.X2 (scaleL 1 M.b2) rad2
  have s := sem_pk D.X2
  have T4 := s.of [0, 0, 4, 0, -1]
  have a := s.add (s.of [1759218604441600 * D.S]) (s.mul (s.of [0, 1]) (s.add (s.add (s.smul 400 z0) (s.of [-(1759218604441600 * M.mu)]))
    (s.mul T4 (s.add (s.smul (-100) z2) (s.of [-(4398046511104 * (nh * k))])))))
  have b := s.add (s.of [4398046511104 * M.c]) (s.mul (s.of [0, 0, 0, 1]) (s.add z1 (s.of [4398046511104 * m])))
  have d := s.add (s.smul 2 z2) (s.of [4398046511104 * (k + j)])
  have q := s.add (s.mul (s.of [0, 0, 0, 0, 0, 1]) (s.mul a d)) (s.smul (-100) (s.mul b b))
  have p1 := Rel.posOn hX d (by norm_num) g1 (x := r) (by push_cast; exact h0) (by simp only [last]; push_cast; exact g)
  have p2 := Rel.posOn hX q (by norm_num) g2 (x := r) (by push_cast; exact h0) (by simp only [last]; push_cast; exact g)
  clear q d b a T4 s z0 z1 z2 g1 g2
  rw [show rad0 = rads 0 from rfl, show rad1 = rads 1 from rfl, show rad2 = rads 2 from rfl] at p2
  rw [show rad2 = rads 2 from rfl] at p1
  simp only [lin_rad 0 (by norm_num) _ (scale_length _ _), lin_rad 1 (by norm_num) _ (scale_length _ _),
    lin_rad 2 (by norm_num) _ (scale_length _ _), ← ht, serD_scale, ev_cons, ev_nil, id] at p1 p2
  rw [show ∑ l ∈ Icc 1 15, (M.b2.getD l 0 : ℝ) * Zonal.D l 2 t = Zz M.b2 2 t from rfl] at p1 p2
  rw [show ∑ l ∈ Icc 1 15, (M.b1.getD l 0 : ℝ) * Zonal.D l 1 t = Zz M.b1 1 t from rfl,
    show ∑ l ∈ Icc 1 15, (M.b0.getD l 0 : ℝ) * Zonal.D l 0 t = Zz M.b0 0 t from rfl] at p2
  constructor
  · push_cast at p1
    linarith only [p1]
  · generalize Zz M.b0 0 t = Z0 at p2 ⊢
    generalize Zz M.b1 1 t = Z1 at p2 ⊢
    generalize Zz M.b2 2 t = Z2 at p2 ⊢
    have T := four_t ht
    have T1 : 1 - t^2 = (4 * r^2 - r^4) / 4 := by linarith only [T]
    have : 0 < 100 * (4398046511104 : ℝ)^2 * r^6 * (4 * ((D.S / r + Z0 - M.mu - (1-t^2) * Z2 - k * (nh / 100 * (1-t^2))) *
        (2 * Z2 + (k + j))) - (M.c / r^3 + Z1 + m)^2) := by
      refine p2.trans_eq ?_
      push_cast; rw [T1]; field_simp; ring
    have := pos_of_mul_pos_right this (by positivity)
    linarith only [this]

theorem go_sound (hX : D.X2 = 2 * D.H2) (S0 : (0 : ℝ) < D.S) {nh near en : ℤ} (nr : near ≤ 8160) :
    ∀ (l : List Pc) (x : ℤ), freeGo D M nh near en (linO (pk D.X2) (scaleL 1 M.b0) rad0) (linO (pk D.X2) (scaleL 1 M.b1) rad1)
      (linO (pk D.X2) (scaleL 1 M.b2) rad2) x l = true →
    ∀ r t : ℝ, 0 < r → (x : ℝ) ≤ 8000 * r → (l = [] → (x : ℝ) < 8000 * r) → 8000 * r ≤ en → t = 1 - r^2/2 →
    ∃ k j m : ℝ, 0 ≤ k ∧ 0 ≤ j ∧ 0 ≤ m ∧ ((m = 0 ∧ j = 0) ∨ (8000 * r ≤ near ∧ j^2 * (1 - t^2) ≤ m^2)) ∧ 0 < 2 * Zz M.b2 2 t + (k + j) ∧
      (M.c / r^3 + Zz M.b1 1 t + m)^2 <
        4 * ((D.S / r + Zz M.b0 0 t - M.mu - (1-t^2) * Zz M.b2 2 t - k * (nh / 100 * (1-t^2))) * (2 * Zz M.b2 2 t + (k + j))) := by
  intro l
  induction l with
  | nil =>
    intro x h r t _ _ h0 h2 _
    simp only [freeGo, beq_iff_eq] at h
    have h0 := h0 rfl
    rw [h] at h0; linarith
  | cons c l ih =>
    intro x h r t r0 h0 _ h2 ht
    simp only [freeGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨k0, j0, m0, _, cs⟩, g1, g2, g3⟩ := h
    rcases le_or_gt (8000 * r) c.y with g | g
    · obtain ⟨p1, p2⟩ := piece_pos hX S0 g1 g2 r0 h0 g ht
      refine ⟨c.k, c.j, c.m, by exact_mod_cast k0, by exact_mod_cast j0, by exact_mod_cast m0, ?_, p1, p2⟩
      rcases cs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact .inl ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
      · exact .inr ⟨g.trans (by exact_mod_cast e1), piece_side r0 g (by exact_mod_cast e1.trans nr) ht e2⟩
    · exact ih c.y g3 r t r0 g.le (fun _ => g) h2 ht

/-- The condition for a free point and one mark. The distances are checked up to `mid` and from `mid`. -/
theorem free_sound (hX : D.X2 = 2 * D.H2) (S0 : (0 : ℝ) < D.S) {nh near mid : ℤ} (nr : near ≤ 8160) (m0 : 4800 < mid) (m2 : mid < 16000)
    {l l' : List Pc} (h : freeOk D M nh near 4800 mid l = true) (h' : freeOk D M nh near mid 16000 l' = true)
    {r t u : ℝ} (r0 : 0.6 ≤ r) (r2 : r ≤ 2) (ht : t = 1 - r^2/2) (n1 : (nh : ℝ) ≤ 100) (hu : u^2 ≤ nh / 100 * (1 - t^2))
    (side : 8000 * r ≤ near → u ≤ 0) :
    (M.mu : ℝ) / D.S < r⁻¹ + M.c / D.S * (u * r⁻¹^3) + (Zz M.b0 0 t + u * Zz M.b1 1 t + (2*u^2 - (1-t^2)) * Zz M.b2 2 t) / D.S := by
  have rp : 0 < r := by linarith
  have ex : ∃ k j m : ℝ, 0 ≤ k ∧ 0 ≤ j ∧ 0 ≤ m ∧ ((m = 0 ∧ j = 0) ∨ (8000 * r ≤ near ∧ j^2 * (1 - t^2) ≤ m^2)) ∧ 0 < 2 * Zz M.b2 2 t + (k + j) ∧
      (M.c / r^3 + Zz M.b1 1 t + m)^2 <
        4 * ((D.S / r + Zz M.b0 0 t - M.mu - (1-t^2) * Zz M.b2 2 t - k * (nh / 100 * (1-t^2))) * (2 * Zz M.b2 2 t + (k + j))) := by
    rcases le_or_gt (8000 * r) mid with g | g
    · refine go_sound hX S0 nr _ _ h r t rp (by push_cast; linarith) (fun e => ?_) g ht
      rw [freeOk, e] at h
      simp only [freeGo, beq_iff_eq] at h
      omega
    · exact go_sound hX S0 nr _ _ h' r t rp g.le (fun _ => g) (by push_cast; linarith) ht
  obtain ⟨k, j, m, k0, j0, m0, cs, d0, q⟩ := ex
  have T0 : 0 ≤ 1 - t^2 := by
    have := four_t ht
    have : 0 ≤ r^2 * (4 - r^2) := mul_nonneg (sq_nonneg r) (by nlinarith)
    linarith
  have st : m * u + j * u^2 ≤ 0 := by
    rcases cs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; simp
    · refine side_term j0 m0 e2 (hu.trans ?_) (side e1)
      have := mul_le_mul_of_nonneg_right (by linarith : (nh : ℝ) / 100 ≤ 1) T0
      linarith
  have a := quad_pos (w := u) d0 q hu
  have b := mul_nonneg k0 (sub_nonneg.mpr hu)
  have c : 0 < D.S / r + Zz M.b0 0 t - M.mu + (M.c / r^3 + Zz M.b1 1 t) * u + (2*u^2 - (1-t^2)) * Zz M.b2 2 t := by linarith
  rw [← sub_pos]
  have : 0 < (D.S / r + Zz M.b0 0 t - M.mu + (M.c / r^3 + Zz M.b1 1 t) * u + (2*u^2 - (1-t^2)) * Zz M.b2 2 t) / D.S := by positivity
  refine this.trans_eq ?_
  field_simp; ring

end T21.Long
