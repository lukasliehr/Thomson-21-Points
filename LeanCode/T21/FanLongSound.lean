import T21.FanFrame
import T21.FanLongC
import T21.FanLongEnergy
import T21.FanLongFree
import T21.FanLongPair
import T21.FanLongCover

/-! S24c, long edges: no position of `Y_j` satisfies `Data` (energy certificate `da`). -/
noncomputable section
namespace T21.Long
open Finset Two
open scoped RealInnerProductSpace

theorem bessel {x e z : V} (h : Ortho x e) (hz : ‖z‖ = 1) : ⟪e, z⟫^2 ≤ 1 - ⟪x, z⟫^2 := by
  have p := sq_nonneg ‖z - ⟪x, z⟫ • x - ⟪e, z⟫ • e‖
  have xx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.hx]; norm_num
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.he]; norm_num
  have zz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  rw [← real_inner_self_eq_norm_sq] at p
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, xx, ee, zz, h.hxe,
    real_inner_comm x e, real_inner_comm x z, real_inner_comm e z] at p
  linarith

/-! ### Sums over the planes of a cell -/

theorem inner_sumL {n : ℕ} (L : List Pl) (f : Pl → Feat n) (v : Feat n) : ⟪v, (L.map f).sum⟫ = (L.map fun p => ⟪v, f p⟫).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, inner_add_right, ih]

theorem sum_sumL (s : Finset ℕ) (L : List Pl) (f : ℕ → Pl → ℝ) : ∑ l ∈ s, (L.map (f l)).sum = (L.map fun p => ∑ l ∈ s, f l p).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem neg_sumL (L : List Pl) (f : Pl → ℝ) : -(L.map f).sum = (L.map fun p => -f p).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, neg_add, ih]

variable {D : Da}

/-- The shift of the planes. -/
def Da.W (D : Da) (nv : Pl → V) (L : List Pl) (l : ℕ) : Feat l := (L.map fun p => D.g p l • feat l (nv p)).sum

theorem W_eval (nv : Pl → V) (L : List Pl) {y : V} (hy : ‖y‖ = 1) (hn : ∀ p ∈ L, ‖nv p‖ = 1) (l : ℕ) :
    ⟪D.W nv L l, feat l y⟫ = (L.map fun p => D.g p l * Zonal.P l ⟪nv p, y⟫).sum := by
  rw [real_inner_comm, Da.W, inner_sumL]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [real_inner_smul_right, real_inner_comm, inner_feat l (hn p hp) hy]

/-- The squares of the shifts, in terms of the functions of the certificate. -/
theorem square_sum {x y e f e' : V} (F : Frame3 x e f) (hy : ‖y‖ = 1) {γ : ℝ} (O : Ortho y e') (hγ : γ • e' = x - ⟪x, y⟫ • y)
    (γ2 : γ^2 = 1 - ⟪x, y⟫^2) (nv : Pl → V) (L : List Pl) (hn : ∀ p ∈ L, ‖nv p‖ = 1) (nx : ∀ p ∈ L, ⟪nv p, x⟫ = p.S / p.M)
    (ne : ∀ p ∈ L, ⟪nv p, e⟫ = p.A / p.M) (nn : ∀ p ∈ L, ∀ p' ∈ L, ⟪nv p, nv p'⟫ = (p.S * p'.S + p.A * p'.A + p.B * p'.B) / (p.M * p'.M)) :
    -∑ l ∈ Icc 1 15, D.r l * ‖mshift D.bI x e 1 l + mshift D.bJ y e' γ l + D.W nv L l‖^2 =
      -(∑ l ∈ Icc 1 15, D.r l * ((D.bI l 0)^2 + (D.bI l 1)^2 * Zonal.D l 1 1 + 4 * (D.bI l 2)^2 * Zonal.D l 2 1 + (D.bJ l 0)^2)) -
        D.jj * (1 - ⟪x, y⟫^2) - 2 * D.pair ⟪x, y⟫ ⟪e, y⟫ + 2 * (L.map D.hI).sum + 2 * (L.map fun p => D.hJ p ⟪nv p, y⟫ ⟪x, y⟫).sum +
        (L.map fun p => (L.map fun p' => D.hP p p').sum).sum := by
  have Ox : Ortho x e := ⟨F.xx, F.ee, F.xe⟩
  have xx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.xx]; norm_num
  have yy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.ee]; norm_num
  have ee' : ⟪e', e'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, O.he]; norm_num
  have g1 : ∀ z, γ * ⟪e', z⟫ = ⟪x, z⟫ - ⟪x, y⟫ * ⟪y, z⟫ := fun z => by
    rw [← real_inner_smul_left, hγ, inner_sub_left, real_inner_smul_left]
  have AA (l : ℕ) : ⟪mshift D.bI x e 1 l, mshift D.bI x e 1 l⟫ = (D.bI l 0)^2 + (D.bI l 1)^2 * Zonal.D l 1 1 + 4 * (D.bI l 2)^2 * Zonal.D l 2 1 := by
    rw [mshift_inner D.bI Ox Ox, xx, ee, real_inner_comm x e, F.xe]
    simp only [mK, mF, mFt, mFu, mFtt, mFtu, show Zonal.D l 0 1 = 1 from Zonal.P_one l]; ring
  have BB (l : ℕ) : ⟪mshift D.bJ y e' γ l, mshift D.bJ y e' γ l⟫ = (D.bJ l 0)^2 + (D.bJ l 1)^2 * (1 - ⟪x, y⟫^2) * Zonal.D l 1 1 := by
    rw [mshift_inner' D.bJ D.bJ O O _ _ _ rfl, yy, ee', real_inner_comm y e', O.hxe, ← γ2]
    simp only [mF, mFt, mFu, Da.bJ, show Zonal.D l 0 1 = 1 from Zonal.P_one l]; ring
  have AB (l : ℕ) : ⟪mshift D.bI x e 1 l, mshift D.bJ y e' γ l⟫ = D.bJ l 0 * mF (D.bI l) l 1 ⟪x, y⟫ ⟪e, y⟫ +
      D.bJ l 1 * (mFt (D.bI l) l 1 ⟪x, y⟫ ⟪e, y⟫ * (1 - ⟪x, y⟫^2) + mFu (D.bI l) l ⟪x, y⟫ ⟪e, y⟫ * (-(⟪x, y⟫ * ⟪e, y⟫))) := by
    have h1 : γ * ⟪x, e'⟫ = 1 - ⟪x, y⟫^2 := by rw [real_inner_comm, g1, xx, real_inner_comm x y]; ring
    have h2 : 1 * γ * ⟪e, e'⟫ = -(⟪x, y⟫ * ⟪e, y⟫) := by rw [one_mul, real_inner_comm, g1, F.xe, real_inner_comm e y]; ring
    rw [mshift_inner' D.bI D.bJ Ox O _ _ _ rfl, h1, h2, one_mul, one_pow]
  have AW (l : ℕ) : ⟪mshift D.bI x e 1 l, D.W nv L l⟫ = (L.map fun p => D.g p l * mF (D.bI l) l 1 (p.S / p.M) (p.A / p.M)).sum := by
    rw [Da.W, inner_sumL]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [real_inner_smul_right, mshift_eval D.bI Ox (hn p hp), one_mul, one_pow, real_inner_comm, nx p hp, real_inner_comm, ne p hp]
  have BW (l : ℕ) : ⟪mshift D.bJ y e' γ l, D.W nv L l⟫ =
      (L.map fun p => D.g p l * (D.bJ l 0 * Zonal.D l 0 ⟪nv p, y⟫ + D.bJ l 1 * (p.S / p.M - ⟪x, y⟫ * ⟪nv p, y⟫) * Zonal.D l 1 ⟪nv p, y⟫)).sum := by
    rw [Da.W, inner_sumL]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [real_inner_smul_right, mshift_eval D.bJ O (hn p hp), g1, real_inner_comm (nv p) x, nx p hp, real_inner_comm (nv p) y]
    simp only [mF, Da.bJ]; ring
  have WW (l : ℕ) : ⟪D.W nv L l, D.W nv L l⟫ = (L.map fun p => (L.map fun p' =>
      D.g p l * D.g p' l * Zonal.P l ((p.S * p'.S + p.A * p'.A + p.B * p'.B) / (p.M * p'.M))).sum).sum := by
    conv_lhs => rw [Da.W, inner_sumL, ← Da.W]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [real_inner_smul_right, W_eval nv L (hn p hp) hn, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p' hp' => ?_)
    rw [nn p' hp' p hp, show (p'.S * p.S + p'.A * p.A + p'.B * p.B : ℝ) / (p'.M * p.M) = (p.S * p'.S + p.A * p'.A + p.B * p'.B) / (p.M * p'.M) by
      congr 1 <;> ring]
    ring
  have all (l : ℕ) : ‖mshift D.bI x e 1 l + mshift D.bJ y e' γ l + D.W nv L l‖^2 =
      ⟪mshift D.bI x e 1 l, mshift D.bI x e 1 l⟫ + ⟪mshift D.bJ y e' γ l, mshift D.bJ y e' γ l⟫ + 2 * ⟪mshift D.bI x e 1 l, mshift D.bJ y e' γ l⟫ +
        2 * ⟪mshift D.bI x e 1 l, D.W nv L l⟫ + 2 * ⟪mshift D.bJ y e' γ l, D.W nv L l⟫ + ⟪D.W nv L l, D.W nv L l⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right]
    rw [real_inner_comm (mshift D.bI x e 1 l) (mshift D.bJ y e' γ l), real_inner_comm (mshift D.bI x e 1 l) (D.W nv L l),
      real_inner_comm (mshift D.bJ y e' γ l) (D.W nv L l)]
    ring
  have I : (L.map D.hI).sum = -∑ l ∈ Icc 1 15, D.r l * ⟪mshift D.bI x e 1 l, D.W nv L l⟫ := by
    simp only [AW, ← List.sum_map_mul_left]
    rw [sum_sumL, neg_sumL]; rfl
  have J : (L.map fun p => D.hJ p ⟪nv p, y⟫ ⟪x, y⟫).sum = -∑ l ∈ Icc 1 15, D.r l * ⟪mshift D.bJ y e' γ l, D.W nv L l⟫ := by
    simp only [BW, ← List.sum_map_mul_left]
    rw [sum_sumL, neg_sumL]; rfl
  have K : (L.map fun p => (L.map fun p' => D.hP p p').sum).sum = -∑ l ∈ Icc 1 15, D.r l * ⟪D.W nv L l, D.W nv L l⟫ := by
    simp only [WW, ← List.sum_map_mul_left]
    rw [sum_sumL, neg_sumL]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    rw [sum_sumL, neg_sumL]; rfl
  rw [I, J, K, Da.pair, Da.jj]
  simp only [all, ← AB, AA, BB, mul_sum, sum_mul, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ => by ring

end T21.Long
