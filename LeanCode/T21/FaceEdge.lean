import T21.FaceTabP
import T21.FaceCount

/-! # The face functions in their natural form, and the charges at an edge -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

variable {φ : ℕ → ℝ → ℝ}

/-! ### Natural form -/
/-- One pair: energy minus series. -/
def ownF (φ : ℕ → ℝ → ℝ) (H : List ℕ) (u : ℝ) : ℝ := (√(2 - 2 * u))⁻¹ - ser φ H u
/-- Charge of a short side with product `u`, the products of the two other sides are `a` and `b`. -/
def chgS (κ u a b : ℝ) : ℝ := κ * (g0 u * (11796 / 8192 + (2 - 2 * u) - 2 * ((2 - 2 * a) + (2 - 2 * b))))
/-- Charge of a long side. -/
def chgL (p : Pr) (u a b : ℝ) : ℝ :=
  fa p u - 4 * fb p u + 8 * fK p u - fc p u * (2 + 2 * u) - 2 * fK p u * ((2 - 2 * a) + (2 - 2 * b)) - fm p u * quo u a b
theorem chgS_swap (κ u a b : ℝ) : chgS κ u b a = chgS κ u a b := by unfold chgS; ring
theorem chgL_swap (p : Pr) (u a b : ℝ) : chgL p u b a = chgL p u a b := by unfold chgL; rw [quo_swap]; ring

theorem nat_S (H1 H2 H3 : List ℕ) (κ x y z t1 t2 t3 : ℝ) :
    (sideS φ axS rowS H1 κ x + t1) + (sideS φ axS rowS H2 κ y + t2) + (sideS φ axS rowS H3 κ z + t3) + PS κ g0 x y z =
    (ownF φ H1 x + t1 + chgS κ x y z) + (ownF φ H2 y + t2 + chgS κ y x z) + (ownF φ H3 z + t3 + chgS κ z x y) := by
  simp only [sideS, PS, chgS, rho, ownF, g0]; ring
theorem nat_M (p : Pr) (H1 H2 H3 : List ℕ) (x y z t1 t2 t3 : ℝ) :
    (sideL φ axL rowL H1 p x + t1) + (sideS φ axS rowS H2 (p.k / 2 ^ 20) y + t2) + (sideS φ axS rowS H3 (p.k / 2 ^ 20) z + t3) +
      PM (p.k / 2 ^ 20) g0 (fK p) (fm p) x y z =
    (ownF φ H1 x + t1 + chgL p x y z) + (ownF φ H2 y + t2 + chgS (p.k / 2 ^ 20) y x z) + (ownF φ H3 z + t3 + chgS (p.k / 2 ^ 20) z x y) := by
  simp only [sideS, sideL, PM, chgS, chgL, rho, ownF, g0, fa, fb, fc, fK, fm]; ring
theorem nat_D (p : Pr) (H1 H2 H3 : List ℕ) (x y z t1 t2 t3 : ℝ) :
    (sideL φ axL rowL H1 p x + t1) + (sideL φ axL rowL H2 p y + t2) + (sideS φ axS rowS H3 (p.k / 2 ^ 20) z + t3) +
      PD (p.k / 2 ^ 20) g0 (fK p) (fm p) x y z =
    (ownF φ H1 x + t1 + chgL p x y z) + (ownF φ H2 y + t2 + chgL p y x z) + (ownF φ H3 z + t3 + chgS (p.k / 2 ^ 20) z x y) := by
  simp only [sideS, sideL, PD, chgS, chgL, rho, ownF, g0, fa, fb, fc, fK, fm]; ring

/-! ### Piecewise linear functions -/
/-- On an axis every piecewise linear function is the same convex combination of two neighbouring values. -/
theorem pl_comb {L : List Nd} (A : Axis L) {n : ℕ} (hl : L.length = n + 2) {t : ℝ} (ht : t ∈ Set.Icc (pt L 0) (pt L (n+1))) :
    ∃ i θ, i + 1 < L.length ∧ θ ∈ I01 ∧ ∀ v, plf L v t = lerp θ (v i) (v (i+1)) := by
  obtain ⟨i, hi, h⟩ := cell_exists (n := n) (by omega) ht.1 ht.2
  have hi : i + 1 < L.length := by omega
  exact ⟨i, _, hi, pos_mem (pt_lt A hi) h, fun v => plf_eq A v hi h⟩
theorem plf_S {t : ℝ} (ht : t ∈ boxS) : ∃ i θ, i + 1 < 40 ∧ θ ∈ I01 ∧ ∀ v, plf axS v t = lerp θ (v i) (v (i+1)) := pl_comb axis_S (n := 38) lenS ht
theorem plf_L {t : ℝ} (ht : t ∈ boxL) : ∃ i θ, i + 1 < 21 ∧ θ ∈ I01 ∧ ∀ v, plf axL v t = lerp θ (v i) (v (i+1)) := pl_comb axis_L (n := 19) lenL ht
/-- The same on a given cell. -/
theorem plf_at {L : List Nd} (A : Axis L) {i : ℕ} (hi : i + 1 < L.length) {t : ℝ} (h : t ∈ Set.Icc (pt L i) (pt L (i+1))) :
    ∃ θ ∈ I01, ∀ v, plf L v t = lerp θ (v i) (v (i+1)) := ⟨_, pos_mem (pt_lt A hi) h, fun v => plf_eq A v hi h⟩
theorem lerp_nonpos {θ a b : ℝ} (h : θ ∈ I01) (ha : a ≤ 0) (hb : b ≤ 0) : lerp θ a b ≤ 0 := by
  have := mul_nonneg h.1 (neg_nonneg.mpr hb); have := mul_nonneg (sub_nonneg.mpr h.2) (neg_nonneg.mpr ha); unfold lerp; linarith

theorem g_nodes : ∀ i < 40, (rowS.getD i r0).g ≤ 65536 := by decide +kernel
theorem g_mem {u : ℝ} (h : u ∈ boxS) : g0 u ∈ I01 := by
  obtain ⟨i, θ, hi, hθ, H⟩ := plf_S h
  have b : ∀ j < 40, gv j ∈ I01 := fun j hj =>
    ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).mpr (by
      have := g_nodes j hj
      calc ((rowS.getD j r0).g : ℝ) ≤ (65536 : ℕ) := by exact_mod_cast this
        _ = 2 ^ 16 := by norm_num)⟩
  have e : g0 u = lerp θ (gv i) (gv (i+1)) := H gv
  have b0 := b i (by omega); have b1 := b (i+1) hi
  rw [e]
  have k0 := lerp_mono hθ b0.1 b1.1
  have k1 := lerp_mono hθ b0.2 b1.2
  unfold lerp at *
  exact ⟨by linarith, by linarith⟩

/-! ### The outer inequality -/
/-- The inequality for the pairs that are not edges. -/
def Outer (φ : ℕ → ℝ → ℝ) (p : Pr) (H : List ℕ) : Prop := ∀ ρ ∈ Set.Icc (con% : ℝ) 2,
  ser φ H (1 - ρ ^ 2 / 2) + max 0 (max (p.k / 2 ^ 20 * (11796 / 8192 - ρ ^ 2))
    (max (p.a0 / 2 ^ 20 - p.b0 / 2 ^ 20 * ρ ^ 2) (p.a1 / 2 ^ 20 - p.b1 / 2 ^ 20 * ρ ^ 2))) ≤ ρ⁻¹

variable {p : Pr} {H : List ℕ}
/-- The four consequences for a pair with product `v`. -/
theorem Outer.all (h : Outer φ p H) {v : ℝ} (v0 : -1 ≤ v) (v1 : v ≤ conp%) :
    0 ≤ ownF φ H v ∧ p.k / 2 ^ 20 * (11796 / 8192 - (2 - 2 * v)) ≤ ownF φ H v ∧
    p.a0 / 2 ^ 20 - p.b0 / 2 ^ 20 * (2 - 2 * v) ≤ ownF φ H v ∧ p.a1 / 2 ^ 20 - p.b1 / 2 ^ 20 * (2 - 2 * v) ≤ ownF φ H v := by
  have sq : √(2 - 2 * v) ^ 2 = 2 - 2 * v := sq_sqrt (by linarith)
  have g := h (√(2 - 2 * v)) ⟨by
    refine le_sqrt_of_sq_le ?_; norm_num; linarith, by rw [sqrt_le_left (by norm_num)]; linarith⟩
  rw [sq, show 1 - (2 - 2 * v) / 2 = v by ring] at g
  unfold ownF
  generalize p.k / 2 ^ 20 * (11796 / 8192 - (2 - 2 * v)) = e1 at *
  generalize p.a0 / 2 ^ 20 - p.b0 / 2 ^ 20 * (2 - 2 * v) = e2 at *
  generalize p.a1 / 2 ^ 20 - p.b1 / 2 ^ 20 * (2 - 2 * v) = e3 at *
  have m0 := le_max_left 0 (max e1 (max e2 e3))
  have m1 := le_max_right 0 (max e1 (max e2 e3))
  have m2 := le_max_left e1 (max e2 e3)
  have m3 := le_max_right e1 (max e2 e3)
  have m4 := le_max_left e2 e3
  have m5 := le_max_right e2 e3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Short edge: `s` is the sum of the squares of the four other sides, `v` the product of the opposite pair. -/
theorem short_charge (h : Outer φ p H) {u v a b a' b' : ℝ} (hu : u ∈ boxS) (v0 : -1 ≤ v) (v1 : v ≤ conp%)
    (hq : (2 - 2 * u) + (2 - 2 * v) ≤ (2 - 2 * a) + (2 - 2 * b) + (2 - 2 * a') + (2 - 2 * b')) :
    chgS (p.k / 2 ^ 20) u a b + chgS (p.k / 2 ^ 20) u a' b' ≤ 2 * ownF φ H v ∧
    (0 < chgS (p.k / 2 ^ 20) u a b + chgS (p.k / 2 ^ 20) u a' b' →
      (2 - 2 * a) + (2 - 2 * b) + (2 - 2 * a') + (2 - 2 * b') < 11796 / 8192 + (2 - 2 * u)) := by
  obtain ⟨o0, o1, -, -⟩ := h.all v0 v1
  obtain ⟨g0', g1⟩ := g_mem hu
  have k0 : (0 : ℝ) ≤ p.k / 2 ^ 20 := by positivity
  have e : chgS (p.k / 2 ^ 20) u a b + chgS (p.k / 2 ^ 20) u a' b' =
      2 * (g0 u * (p.k / 2 ^ 20 * (11796 / 8192 + (2 - 2 * u) - ((2 - 2 * a) + (2 - 2 * b) + (2 - 2 * a') + (2 - 2 * b'))))) := by unfold chgS; ring
  rw [e]
  constructor
  · have m := mul_le_mul_of_nonneg_left (show 11796 / 8192 + (2 - 2 * u) - ((2 - 2 * a) + (2 - 2 * b) + (2 - 2 * a') + (2 - 2 * b')) ≤ 11796 / 8192 - (2 - 2 * v) by linarith) k0
    have m := m.trans o1
    have := mul_le_mul_of_nonneg_left m g0'
    have := mul_le_mul_of_nonneg_right g1 o0
    linarith
  · intro pos
    by_contra! le
    have := mul_nonneg k0 (neg_nonneg.mpr (sub_nonpos.mpr le))
    have := mul_nonneg g0' this
    linarith

theorem s_le : ∀ i < 21, (rowL.getD i rl0).s ≤ 1024 := s1024
/-- Long edge: `q` is the square of the length of the difference that the diagonal inequality uses. -/
theorem long_charge (h : Outer φ p H) {u v a b a' b' : ℝ} (hu : u ∈ boxL) (v0 : -1 ≤ v) (v1 : v ≤ conp%)
    (hq : ∀ l : ℝ, 0 ≤ (4 - (2 - 2 * v)) - 2 * l * (4 - ((2 - 2 * a) + (2 - 2 * b) + (2 - 2 * a') + (2 - 2 * b')) / 2) + l ^ 2 * (2 + 2 * u))
    (hc : 0 ≤ quo u a b + quo u a' b') : chgL p u a b + chgL p u a' b' ≤ 2 * ownF φ H v := by
  obtain ⟨-, -, o2, o3⟩ := h.all v0 v1
  obtain ⟨i, θ, hi, hθ, C⟩ := plf_L hu
  have node : ∀ j < 21, p.af (rowL.getD j rl0) - 4 * p.bf (rowL.getD j rl0) + 8 * p.kf (rowL.getD j rl0) - p.cf (rowL.getD j rl0) * (2 + 2 * u)
      - p.kf (rowL.getD j rl0) * ((2 - 2 * a) + (2 - 2 * b) + (2 - 2 * a') + (2 - 2 * b')) ≤ ownF φ H v := by
    intro j hj
    have s1 := s_le j hj
    generalize rowL.getD j rl0 = r at *
    have q := hq (r.l / 2 ^ 7)
    have s2 : ((Nat.sub 1024 r.s : ℕ) : ℝ) = 1024 - r.s := by rw [Nat.sub_eq, Nat.cast_sub s1]; norm_num
    have b0 : (0 : ℝ) ≤ p.bb r.s / 2 ^ 30 := by positivity
    have q := mul_nonneg b0 q
    have w1 : (0 : ℝ) ≤ r.s / 1024 := by positivity
    have w2 : (0 : ℝ) ≤ (1024 - r.s) / 1024 := by
      have : (r.s : ℝ) ≤ 1024 := by exact_mod_cast s1
      exact div_nonneg (by linarith) (by norm_num)
    have m1 := mul_le_mul_of_nonneg_left o2 w1
    have m2 := mul_le_mul_of_nonneg_left o3 w2
    simp only [K.Pr.af, K.Pr.bf, K.Pr.kf, K.Pr.cf, Pr.kk, Pr.cc, Pr.aa, Pr.bb, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, s2] at *
    nlinarith only [q, m1, m2]
  have m0 : 0 ≤ fm p u := by
    have : fm p u = lerp θ (p.mf (rowL.getD i rl0)) (p.mf (rowL.getD (i+1) rl0)) := C fun i => p.mf (rowL.getD i rl0)
    rw [this]
    have := lerp_mono hθ (mv_nonneg p i) (mv_nonneg p (i+1))
    simpa [lerp, mv] using this
  have key : fa p u - 4 * fb p u + 8 * fK p u - fc p u * (2 + 2 * u) - fK p u * ((2 - 2 * a) + (2 - 2 * b) + (2 - 2 * a') + (2 - 2 * b')) ≤ ownF φ H v := by
    have ea : fa p u = lerp θ (p.af (rowL.getD i rl0)) (p.af (rowL.getD (i+1) rl0)) := C fun i => p.af (rowL.getD i rl0)
    have eb : fb p u = lerp θ (p.bf (rowL.getD i rl0)) (p.bf (rowL.getD (i+1) rl0)) := C fun i => p.bf (rowL.getD i rl0)
    have eK : fK p u = lerp θ (p.kf (rowL.getD i rl0)) (p.kf (rowL.getD (i+1) rl0)) := C fun i => p.kf (rowL.getD i rl0)
    have ec : fc p u = lerp θ (p.cf (rowL.getD i rl0)) (p.cf (rowL.getD (i+1) rl0)) := C fun i => p.cf (rowL.getD i rl0)
    have := lerp_mono hθ (node i (by omega)) (node (i+1) hi)
    rw [ea, eb, eK, ec]
    unfold lerp at *
    linarith
  have := mul_nonneg m0 hc
  unfold chgL
  linarith

/-! ### Circumradius -/
theorem circ_of {u v w : ℝ} (hv : v < 1) (hw : w < 1) (h : 0 ≤ supportPoly u v w cap%) : Circ (2 - 2 * u) ((2 - 2 * v) + (2 - 2 * w)) := by
  unfold supportPoly at h
  unfold Circ
  set a := 2 - 2 * u with ha
  set b := 2 - 2 * v with hb
  set c := 2 - 2 * w with hc
  have b0 : 0 < b := by rw [hb]; linarith
  have c0 : 0 < c := by rw [hc]; linarith
  have key : 39160000 / 100000000 * (a - (b + c)) ^ 2 ≤ b * c * (4 * (39160000 / 100000000) - a) := by
    have : 0 ≤ 4 * b * c - (a - (b + c)) ^ 2 - a * b * c - 4 * (2 * cap% ^ 2 / (1 - cap% ^ 2)) * (a * b * c / 8) := by
      refine (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h).trans (le_of_eq ?_)
      rw [ha, hb, hc]; ring
    norm_num at this ⊢
    linarith
  have bc : 0 < b * c := mul_pos b0 c0
  have pos : 0 ≤ 4 * (39160000 / 100000000) - a := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg bc neg
    have := sq_nonneg (a - (b + c))
    linarith
  have am : b * c ≤ (b + c) ^ 2 / 4 := by nlinarith [sq_nonneg (b - c)]
  have := mul_le_mul_of_nonneg_right am pos
  linarith
end T21.Face
#print axioms T21.Face.nat_D
#print axioms T21.Face.short_charge
#print axioms T21.Face.long_charge
#print axioms T21.Face.circ_of
