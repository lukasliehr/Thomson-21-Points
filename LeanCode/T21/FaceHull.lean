import T21.FaceEdge

/-! # The one-hull inequality

`hull_bound`: for a minimizer, a triangulation of its hull and arbitrary data on the vertices, twice the energy is at least the sum of the
bounds of the faces minus `2 π` times the sum of the weights of the angles, plus a lower bound for the harmonic part. The bound of a face
is a hypothesis about membership in a list that passes the check of `T21/FaceKernel4.lean`. -/
noncomputable section
namespace T21.Face
open Finset CaseGeometry K
open scoped RealInnerProductSpace

/-- Numbers of a certificate on the vertices of a hull: common part `m` and rest `d` of the weights of the angles, the vector `X x y z` of
the side `y z` seen from `x`, the bound `f` of a face, series and tables of the side functions of an edge. -/
structure HC where
  (p : Pr) (m : ℕ) (d : Label → ℕ) (X : Label → Label → Label → ℕ) (f : Finset Label → ℝ) (H BS BL : Label → Label → List ℕ)

/-- `g` belongs to the face with the corners `x, y, z` in this order. -/
structure HC.Fits (C : HC) (g : Fa) (x y z : Label) : Prop where
  d1 : g.d1 = C.d x
  d2 : g.d2 = C.d y
  d3 : g.d3 = C.d z
  x1 : g.x1 = C.X x y z
  x2 : g.x2 = C.X y x z
  x3 : g.x3 = C.X z x y

/-- `g` is in a list that passes the check for three short sides, or for a first side that is long. -/
def GoodS (p : Pr) (m : ℕ) (g : Fa) : Prop := ∃ l, allS p m rawS cfS c40 mX bX top40 l = true ∧ g ∈ l
def GoodL (p : Pr) (m : ℕ) (g : Fa) : Prop := ∃ l, allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l = true ∧ g ∈ l

/-- The bound `C.f` of the face `x y z` comes from a checked list; the long sides are opposite to the first corners. -/
inductive HC.Checked (C : HC) (Y : Config) (x y z : Label) : Prop
  | S (g : Fa) (h : GoodS C.p C.m g) (fit : C.Fits g x y z) (b : C.f {x, y, z} ≤ bd g.k)
      (s1 : chord Y y z ≤ con%) (s2 : chord Y x z ≤ con%) (s3 : chord Y x y ≤ con%)
  | M (g : Fa) (h : GoodL C.p C.m g) (fit : C.Fits g x y z) (b : C.f {x, y, z} ≤ bd g.k)
      (s1 : con% < chord Y y z) (s2 : chord Y x z ≤ con%) (s3 : chord Y x y ≤ con%)
  | D (g : Fa) (h : GoodL C.p C.m g) (fit : C.Fits g x y z) (b : C.f {x, y, z} ≤ bd g.k')
      (s1 : con% < chord Y y z) (s2 : con% < chord Y x z) (s3 : chord Y x y ≤ con%)

variable (φ : ℕ → ℝ → ℝ) (N : ℕ) in
/-- The hypotheses on the data. -/
structure HC.OK (C : HC) (Y : Config) (A : Faceted Y) : Prop where
  lam : C.m ≤ C.p.lam
  Xs : ∀ x y z, C.X x y z = C.X x z y
  Hs : ∀ y z, C.H y z = C.H z y
  Bs : ∀ y z, C.BS y z = C.BS z y ∧ C.BL y z = C.BL z y
  side : ∀ y z, A.Edge y z → Side (N := N) C.p (C.H y z) (C.BS y z) (C.BL y z)
  outer : ∀ y z, y ≠ z → Outer φ C.p (C.H y z)
  edge : ∀ y z x x', x ≠ x' → {y, z, x} ∈ A.tiles → {y, z, x'} ∈ A.tiles →
    (chord Y y z ≤ con% → ∀ a < 40, lane (C.X x y z) (21 + a) + lane (C.X x' y z) (21 + a) ≤ 2 * (C.BS y z).getD a 0) ∧
    (con% < chord Y y z → ∀ a < 21, lane (C.X x y z) a + lane (C.X x' y z) a ≤ 2 * (C.BL y z).getD a 0)
  face : ∀ t ∈ A.tiles, ∃ x y z, t = {x, y, z} ∧ C.Checked Y x y z

variable (φ : ℕ → ℝ → ℝ) in
/-- The hypotheses on the data when only the nodes `LS y z`, `LL y z` of the short and of the long axis are used for the edge `y z`.
At the other nodes the vectors `X` may have any values. -/
structure HC.OKL (C : HC) (Y : Config) (A : Faceted Y) (LS LL : Label → Label → ℕ → Prop) : Prop where
  lam : C.m ≤ C.p.lam
  Xs : ∀ x y z, C.X x y z = C.X x z y
  Hs : ∀ y z, C.H y z = C.H z y
  Bs : ∀ y z, C.BS y z = C.BS z y ∧ C.BL y z = C.BL z y
  /-- the product of an edge is between two neighbouring nodes that are used -/
  loc : ∀ y z, A.Edge y z →
    (chord Y y z ≤ con% → ∃ i, i + 1 < 40 ∧ LS y z i ∧ LS y z (i + 1) ∧ product Y y z ∈ Set.Icc (pt axS i) (pt axS (i + 1))) ∧
    (con% < chord Y y z → ∃ i, i + 1 < 21 ∧ LL y z i ∧ LL y z (i + 1) ∧ product Y y z ∈ Set.Icc (pt axL i) (pt axL (i + 1)))
  side : ∀ y z, A.Edge y z → (∀ i, i + 1 < 40 → LS y z i → LS y z (i + 1) → SdS φ C.p (C.H y z) (C.BS y z) i) ∧
    (∀ i, i + 1 < 21 → LL y z i → LL y z (i + 1) → SdL φ C.p (C.H y z) (C.BL y z) i)
  outer : ∀ y z, y ≠ z → Outer φ C.p (C.H y z)
  edge : ∀ y z x x', x ≠ x' → {y, z, x} ∈ A.tiles → {y, z, x'} ∈ A.tiles →
    (chord Y y z ≤ con% → ∀ a < 40, LS y z a → lane (C.X x y z) (21 + a) + lane (C.X x' y z) (21 + a) ≤ 2 * (C.BS y z).getD a 0) ∧
    (con% < chord Y y z → ∀ a < 21, LL y z a → lane (C.X x y z) a + lane (C.X x' y z) a ≤ 2 * (C.BL y z).getD a 0)
  face : ∀ t ∈ A.tiles, ∃ x y z, t = {x, y, z} ∧ C.Checked Y x y z

/-- The weight of the angles at a vertex. -/
def HC.w (C : HC) (v : Label) : ℝ := C.m / 2 ^ 20 + C.d v / 2 ^ 20

section
variable {φ : ℕ → ℝ → ℝ} {N : ℕ} {Y : Config}

theorem prod_symm (Y : Config) (i j : Label) : product Y i j = product Y j i := real_inner_comm ..
theorem long_iff (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) : con% < chord Y i j ↔ product Y i j < conp% := by
  have s := chord_sq hy i j
  have n : 0 ≤ chord Y i j := norm_nonneg _
  change _ = 2 - 2 * product Y i j at s
  constructor
  · intro h; nlinarith
  · intro h; by_contra! c; nlinarith
theorem prod_ge (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) : -1 ≤ product Y i j := by
  have h : |product Y i j| ≤ ‖Y i‖ * ‖Y j‖ := abs_real_inner_le_norm (Y i) (Y j)
  rw [hy, hy, one_mul] at h; exact (abs_le.mp h).1

theorem ptS_ends : pt axS 0 = 7861 / 16384 ∧ pt axS 39 = 13133 / 16384 := by
  have h : (nd axS 0).x = 7861 ∧ (nd axS 39).x = 13133 := by decide +kernel
  constructor <;> unfold pt <;> simp [h]
theorem ptL_ends : pt axL 0 = 3552 / 16384 ∧ pt axL 20 = 7862 / 16384 := by
  have h : (nd axL 0).x = 3552 ∧ (nd axL 20).x = 7862 := by decide +kernel
  constructor <;> unfold pt <;> simp [h]

variable (C : HC) (Y) in
/-- transfer, charge and value at the corner `x` of the face `x y z` -/
def HC.t (x y z : Label) : ℝ :=
  if product Y y z < conp% then trL (C.BL y z) (C.X x y z) (product Y y z) else trS (C.BS y z) (C.X x y z) (product Y y z)
variable (C : HC) (Y) in
def HC.c (x y z : Label) : ℝ :=
  if product Y y z < conp% then chgL C.p (product Y y z) (product Y x y) (product Y x z)
  else chgS (C.p.k / 2 ^ 20) (product Y y z) (product Y x y) (product Y x z)
variable (φ) (C : HC) (Y) in
def HC.e (y z : Label) : ℝ := ownF φ (C.H y z) (product Y y z)
variable (φ) (C : HC) (Y) in
def HC.G (x y z : Label) : ℝ := C.e φ Y y z + C.t Y x y z + C.c Y x y z + C.w x * angle (product Y y z) (product Y x y) (product Y x z)

theorem HC.c_symm (C : HC) (x y z : Label) : C.c Y x y z = C.c Y x z y := by
  unfold HC.c; rw [prod_symm Y z y, chgL_swap, chgS_swap]

section face
variable (TT : Tabs φ N) (h07 : S07) (h15 : S15) (h19 : S19) (hY : minimizes Y) (A : Faceted Y) {C : HC} {LS LL : Label → Label → ℕ → Prop} (ok : C.OKL φ Y A LS LL)
include h07 h15 h19 hY

theorem in_box {i j : Label} (e : A.Edge i j) : (con% < chord Y i j → product Y i j ∈ boxL) ∧ (chord Y i j ≤ con% → product Y i j ∈ boxS) := by
  have un := hY.1.2
  have cap := h19 Y hY
  have fac := h15 Y hY A
  have lo : 2 * cap% ^ 2 - 1 < product Y i j :=
    edge_inner A hY.1 cap fac (by norm_num) cap e
  have up : product Y i j < 13133 / 16384 := by
    have := (h07 Y hY).2 i j ((A.edge i j).mp e).1
    have s := chord_sq un i j
    change _ = 2 - 2 * product Y i j at s
    nlinarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (long_iff un i j).mp h
    constructor
    · rw [ptL_ends.1]; norm_num at lo ⊢; linarith
    · rw [ptL_ends.2]; norm_num at this ⊢; linarith
  · have := not_lt.mp ((not_congr (long_iff un i j)).mp (not_lt.mpr h))
    constructor
    · rw [ptS_ends.1]; norm_num at this ⊢; linarith
    · rw [ptS_ends.2]; exact up.le

theorem edges_of {x y z : Label} (t : {x, y, z} ∈ A.tiles) : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A.Edge y z ∧ A.Edge x z ∧ A.Edge x y := by
  obtain ⟨a, b, c⟩ := tile_ne A t
  have tr := A.tile_triangle a b c t
  exact ⟨a, b, c, tr.2.2.2.2.1, (A.mask_sym ..).trans tr.2.2.2.2.2, tr.2.2.2.1⟩

theorem circ_face {x y z : Label} (t : {x, y, z} ∈ A.tiles) (hv : product Y x z < 1) (hw : product Y x y < 1) :
    Circ (2 - 2 * product Y y z) ((2 - 2 * product Y x z) + (2 - 2 * product Y x y)) := by
  obtain ⟨n, s, hn, hs, on, -⟩ := A.tile_plane (h19 Y hY) t
  have un := hY.1.2
  exact circ_of hv hw (PhysicalFace.support_from_plane n (Y x) (Y y) (Y z) hn (un _) (un _) (un _) (hY.1.1.ne (tile_ne A t).1)
    (on x (by simp)) (on y (by simp)) (on z (by simp)) (by norm_num) hs.le (by norm_num))

include TT ok in
/-- The bound of one face. -/
theorem face_le {x y z : Label} (t : {x, y, z} ∈ A.tiles) (h : C.Checked Y x y z) :
    C.f {x, y, z} ≤ C.G φ Y x y z + C.G φ Y y x z + C.G φ Y z x y := by
  obtain ⟨-, -, -, e1, e2, e3⟩ := edges_of h07 h15 h19 hY A t
  have un := hY.1.2
  have b1 := ok.loc _ _ e1
  have b2 := ok.loc _ _ e2
  have b3 := ok.loc _ _ e3
  have s1 := ok.side _ _ e1
  have s2 := ok.side _ _ e2
  have s3 := ok.side _ _ e3
  have asw : ∀ u v w, angle u v w = angle u w v := fun u v w => (angle_swap ..)
  have yx := prod_symm Y y x
  have zx := prod_symm Y z x
  have zy := prod_symm Y z y
  have L : ∀ i j, con% < chord Y i j → product Y i j < conp% := fun i j h => (long_iff un i j).mp h
  have S : ∀ i j, chord Y i j ≤ con% → ¬product Y i j < conp% := fun i j h => (not_congr (long_iff un i j)).mp (not_lt.mpr h)
  unfold HC.G HC.w
  cases h with
  | S g hg fit b c1 c2 c3 =>
    obtain ⟨l, hl, hm⟩ := hg
    obtain ⟨i, hi, i0, i1, ix⟩ := b1.1 c1
    obtain ⟨j, hj, j0, j1, jy⟩ := b2.1 c2
    obtain ⟨k, hk, k0, k1, kz⟩ := b3.1 c3
    have r := (listS TT hl ok.lam hm hi hj hk (s1.1 i hi i0 i1) (s2.1 j hj j0 j1) (s3.1 k hk k0 k1) ix jy kz).2
    rw [nat_S, fit.d1, fit.d2, fit.d3, fit.x1, fit.x2, fit.x3] at r
    have T1 : C.t Y x y z = trS (C.BS y z) (C.X x y z) (product Y y z) := if_neg (S _ _ c1)
    have T2 : C.t Y y x z = trS (C.BS x z) (C.X y x z) (product Y x z) := if_neg (S _ _ c2)
    have T3 : C.t Y z x y = trS (C.BS x y) (C.X z x y) (product Y x y) := if_neg (S _ _ c3)
    have Q1 : C.c Y x y z = chgS (C.p.k / 2 ^ 20) (product Y y z) (product Y x z) (product Y x y) := (if_neg (S _ _ c1)).trans (chgS_swap ..).symm
    have Q2 : C.c Y y x z = chgS (C.p.k / 2 ^ 20) (product Y x z) (product Y y z) (product Y x y) := by
      refine (if_neg (S _ _ c2)).trans ?_; rw [yx, chgS_swap]
    have Q3 : C.c Y z x y = chgS (C.p.k / 2 ^ 20) (product Y x y) (product Y y z) (product Y x z) := by
      refine (if_neg (S _ _ c3)).trans ?_; rw [zx, zy, chgS_swap]
    rw [T1, T2, T3, Q1, Q2, Q3, yx, zx, zy, asw (product Y y z), asw (product Y x z), asw (product Y x y)]
    refine (b.trans r).trans (le_of_eq ?_)
    unfold HC.e; ring
  | M g hg fit b c1 c2 c3 =>
    obtain ⟨l, hl, hm⟩ := hg
    obtain ⟨i, hi, i0, i1, ix⟩ := b1.2 c1
    obtain ⟨j, hj, j0, j1, jy⟩ := b2.1 c2
    obtain ⟨k, hk, k0, k1, kz⟩ := b3.1 c3
    have v1 : product Y x z ∈ boxS := cell_box axis_S (n := 38) lenS hj jy
    have w1 : product Y x y ∈ boxS := cell_box axis_S (n := 38) lenS hk kz
    have r := (listM TT hl ok.lam hm hi hj hk (s1.2 i hi i0 i1) (s2.1 j hj j0 j1) (s3.1 k hk k0 k1) ix jy kz (circ_face h07 h15 h19 hY A t
      (lt_of_le_of_lt v1.2 (by rw [ptS_ends.2]; norm_num)) (lt_of_le_of_lt w1.2 (by rw [ptS_ends.2]; norm_num)))).2
    rw [nat_M, fit.d1, fit.d2, fit.d3, fit.x1, fit.x2, fit.x3] at r
    have T1 : C.t Y x y z = trL (C.BL y z) (C.X x y z) (product Y y z) := if_pos (L _ _ c1)
    have T2 : C.t Y y x z = trS (C.BS x z) (C.X y x z) (product Y x z) := if_neg (S _ _ c2)
    have T3 : C.t Y z x y = trS (C.BS x y) (C.X z x y) (product Y x y) := if_neg (S _ _ c3)
    have Q1 : C.c Y x y z = chgL C.p (product Y y z) (product Y x z) (product Y x y) := (if_pos (L _ _ c1)).trans (chgL_swap ..).symm
    have Q2 : C.c Y y x z = chgS (C.p.k / 2 ^ 20) (product Y x z) (product Y y z) (product Y x y) := by
      refine (if_neg (S _ _ c2)).trans ?_; rw [yx, chgS_swap]
    have Q3 : C.c Y z x y = chgS (C.p.k / 2 ^ 20) (product Y x y) (product Y y z) (product Y x z) := by
      refine (if_neg (S _ _ c3)).trans ?_; rw [zx, zy, chgS_swap]
    rw [T1, T2, T3, Q1, Q2, Q3, yx, zx, zy, asw (product Y y z), asw (product Y x z), asw (product Y x y)]
    refine (b.trans r).trans (le_of_eq ?_)
    unfold HC.e; ring
  | D g hg fit b c1 c2 c3 =>
    obtain ⟨l, hl, hm⟩ := hg
    obtain ⟨i, hi, i0, i1, ix⟩ := b1.2 c1
    obtain ⟨j, hj, j0, j1, jy⟩ := b2.2 c2
    obtain ⟨k, hk, k0, k1, kz⟩ := b3.1 c3
    have r := (listD TT hl ok.lam hm hi hj hk (s1.2 i hi i0 i1) (s2.2 j hj j0 j1) (s3.1 k hk k0 k1) ix jy kz).2
    rw [nat_D, fit.d1, fit.d2, fit.d3, fit.x1, fit.x2, fit.x3] at r
    have T1 : C.t Y x y z = trL (C.BL y z) (C.X x y z) (product Y y z) := if_pos (L _ _ c1)
    have T2 : C.t Y y x z = trL (C.BL x z) (C.X y x z) (product Y x z) := if_pos (L _ _ c2)
    have T3 : C.t Y z x y = trS (C.BS x y) (C.X z x y) (product Y x y) := if_neg (S _ _ c3)
    have Q1 : C.c Y x y z = chgL C.p (product Y y z) (product Y x z) (product Y x y) := (if_pos (L _ _ c1)).trans (chgL_swap ..).symm
    have Q2 : C.c Y y x z = chgL C.p (product Y x z) (product Y y z) (product Y x y) := by
      refine (if_pos (L _ _ c2)).trans ?_; rw [yx, chgL_swap]
    have Q3 : C.c Y z x y = chgS (C.p.k / 2 ^ 20) (product Y x y) (product Y y z) (product Y x z) := by
      refine (if_neg (S _ _ c3)).trans ?_; rw [zx, zy, chgS_swap]
    rw [T1, T2, T3, Q1, Q2, Q3, yx, zx, zy, asw (product Y y z), asw (product Y x z), asw (product Y x y)]
    refine (b.trans r).trans (le_of_eq ?_)
    unfold HC.e; ring

include ok in
/-- Transfers of the two faces at an edge. -/
theorem transfers {x x' y z : Label} (xx : x ≠ x') (t : {y, z, x} ∈ A.tiles) (t' : {y, z, x'} ∈ A.tiles) (e : A.Edge y z) :
    C.t Y x y z + C.t Y x' y z ≤ 0 := by
  have un := hY.1.2
  have b := ok.loc _ _ e
  obtain ⟨es, el⟩ := ok.edge y z x x' xx t t'
  have node : ∀ a b B : ℕ, a + b ≤ 2 * B → ((a : ℝ) - B) / 2 ^ 50 + ((b : ℝ) - B) / 2 ^ 50 ≤ 0 := fun a b B h => by
    have : (a : ℝ) + b ≤ 2 * B := by exact_mod_cast h
    rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have two : ∀ θ a b c d : ℝ, lerp θ a b + lerp θ c d = lerp θ (a + c) (b + d) := fun θ a b c d => by unfold lerp; ring
  by_cases l : product Y y z < conp%
  · have lc := (long_iff un y z).mpr l
    have T1 : C.t Y x y z = trL (C.BL y z) (C.X x y z) (product Y y z) := if_pos l
    have T2 : C.t Y x' y z = trL (C.BL y z) (C.X x' y z) (product Y y z) := if_pos l
    obtain ⟨i, hi, l0, l1, ix⟩ := b.2 lc
    obtain ⟨θ, hθ, H⟩ := plf_at axis_L hi ix
    rw [T1, T2, trL, trL, H, H, two]
    exact lerp_nonpos hθ (node _ _ _ (el lc i (by omega) l0)) (node _ _ _ (el lc (i+1) hi l1))
  · have lc := not_lt.mp ((not_congr (long_iff un y z)).mpr l)
    have T1 : C.t Y x y z = trS (C.BS y z) (C.X x y z) (product Y y z) := if_neg l
    have T2 : C.t Y x' y z = trS (C.BS y z) (C.X x' y z) (product Y y z) := if_neg l
    obtain ⟨i, hi, l0, l1, ix⟩ := b.1 lc
    obtain ⟨θ, hθ, H⟩ := plf_at axis_S hi ix
    rw [T1, T2, trS, trS, H, H, two]
    exact lerp_nonpos hθ (node _ _ _ (es lc i (by omega) l0)) (node _ _ _ (es lc (i+1) hi l1))

/-- The charges of the two faces at an edge. -/
theorem charges (h11 : S11) (h23 : S23) (h24 : S24a) {φ : ℕ → ℝ → ℝ} {p : Pr} {x x' y z : Label} (xx : x ≠ x') (t : {y, z, x} ∈ A.tiles)
    (t' : {y, z, x'} ∈ A.tiles) (e : A.Edge y z) (hC : C.p = p) (o : Outer φ p (C.H x x')) :
    ¬A.Edge x x' ∧ C.c Y x y z + C.c Y x' y z ≤ 2 * C.e φ Y x x' ∧ (0 < C.c Y x y z + C.c Y x' y z → Charged Y y z x x') := by
  subst hC
  have un := hY.1.2
  have b := in_box h07 h15 h19 hY A e
  obtain ⟨ne, dg⟩ := h24 Y hY A y z x x' xx t t'
  have cq : ∀ i j, chord Y i j ^ 2 = 2 - 2 * product Y i j := chord_sq un
  have v0 := prod_ge un x x'
  have v1 : product Y x x' ≤ conp% := by
    by_contra! c
    have := not_lt.mp ((not_congr (long_iff un x x')).mpr (not_lt.mpr c.le))
    exact ne (h11 Y hY A x x' ⟨xx, this⟩)
  refine ⟨ne, ?_⟩
  rw [cq, cq, cq, cq, cq, cq, prod_symm Y y x, prod_symm Y z x, prod_symm Y y x', prod_symm Y z x'] at dg
  by_cases l : product Y y z < conp%
  · have lc := (long_iff un y z).mpr l
    refine ⟨?_, fun _ => .inl lc⟩
    have T1 : C.c Y x y z = chgL C.p (product Y y z) (product Y x y) (product Y x z) := if_pos l
    have T2 : C.c Y x' y z = chgL C.p (product Y y z) (product Y x' y) (product Y x' z) := if_pos l
    rw [T1, T2]
    refine long_charge o (b.1 lc) v0 v1 (fun la => ?_) ?_
    · have h : 0 ≤ ‖(Y x + Y x') - la • (Y y + Y z)‖ ^ 2 := sq_nonneg _
      refine h.trans (le_of_eq ?_)
      have n1 : ∀ i, ⟪Y i, Y i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, un]; norm_num
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, n1, RCLike.conj_to_real]
      rw [real_inner_comm (Y x) (Y x'), real_inner_comm (Y y) (Y z), real_inner_comm (Y x) (Y y), real_inner_comm (Y x) (Y z),
        real_inner_comm (Y x') (Y y), real_inner_comm (Y x') (Y z)]
      unfold product; ring
    · have c := (h23 Y hY A y z x x' xx t t').1
      have cor : ∀ w, corner Y y z w = quo (product Y y z) (product Y w y) (product Y w z) := fun w => by
        unfold corner quo
        rw [cq, cq, cq, prod_symm Y y w, prod_symm Y z w, ← prod_symm Y y w, ← prod_symm Y z w, ← cq, ← cq, ← mul_pow,
          Real.sqrt_sq (mul_nonneg (show 0 ≤ chord Y y w from norm_nonneg _) (show 0 ≤ chord Y z w from norm_nonneg _))]
      rwa [cor, cor] at c
  · have lc := not_lt.mp ((not_congr (long_iff un y z)).mpr l)
    have T1 : C.c Y x y z = chgS (C.p.k / 2 ^ 20) (product Y y z) (product Y x y) (product Y x z) := if_neg l
    have T2 : C.c Y x' y z = chgS (C.p.k / 2 ^ 20) (product Y y z) (product Y x' y) (product Y x' z) := if_neg l
    rw [T1, T2]
    obtain ⟨r1, r2⟩ := short_charge o (b.2 lc) v0 v1 dg
    refine ⟨r1, fun h => .inr ?_⟩
    rw [cq, cq, cq, cq, cq, prod_symm Y y x, prod_symm Y z x, prod_symm Y y x', prod_symm Y z x']
    have := r2 h
    norm_num at this ⊢; linarith

include TT ok in
/-- **One-hull inequality**, with ranges for the edges. -/
theorem hull_bound_live (h11 : S11) (h23 : S23) (h24a : S24a) (h24c : S24c) {E0 : ℝ}
    (hE : E0 ≤ ∑ i, ∑ j, if i ≠ j then ser φ (C.H i j) (product Y i j) else 0) :
    E0 + ∑ t ∈ A.tiles, C.f t - 2 * Real.pi * ∑ v, C.w v ≤ 2 * energy Y := by
  have un := hY.1.2
  have cap := h19 Y hY
  have fac := h15 Y hY A
  have cap' : Cap Y cap% := cap
  have rot : ∀ x y z : Label, ({x, y, z} : Finset Label) = {y, z, x} := fun x y z => by ext; simp; tauto
  have tl : ∀ {x y z}, triangle A.mask x y z → {y, z, x} ∈ A.tiles := fun {x y z} t => rot x y z ▸ fac (triangle_in_faces A.mask_sym t)
  have esym : ∀ x y z, C.G φ Y x y z = C.G φ Y x z y := fun x y z => by
    unfold HC.G HC.e HC.t
    rw [C.c_symm x y z, prod_symm Y y z, ok.Hs y z, (ok.Bs y z).1, (ok.Bs y z).2, ok.Xs x y z, angle_swap]
  -- faces
  have F : ∑ t ∈ A.tiles, C.f t ≤ 1 / 2 * ∑ x, ∑ y, ∑ z, if triangle A.mask x y z then C.G φ Y x y z else 0 := by
    rw [← sum_fv A fac]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨x, y, z, rfl, h⟩ := ok.face t ht
    obtain ⟨a, b, c⟩ := tile_ne A ht
    rw [fv_three _ esym a c b]
    exact face_le TT h07 h15 h19 hY A ok ht h
  -- edges and charges
  haveI : ∀ x y, Decidable (A.Edge x y) := fun x y => inferInstanceAs (Decidable (adjacent A.mask x y = true))
  have K := count (T := fun x y z => triangle A.mask x y z) (E := fun y z => A.Edge y z) (e := C.e φ Y) (c := C.c Y) (t := C.t Y)
    (fun x y z t => t.2.2.2.2.1) (fun x y e => ((A.edge x y).mp e).1)
    (fun x y z t => ⟨t.2.2.1.symm, t.2.1.symm, t.1.symm, (A.mask_sym ..).trans t.2.2.2.2.2, (A.mask_sym ..).trans t.2.2.2.2.1, (A.mask_sym ..).trans t.2.2.2.1⟩)
    (fun y z e => by
      obtain ⟨a, b, ab, h⟩ := card_eq_two.mp (A.two_incident hY.1 (by norm_num) cap' fac y z e)
      refine ⟨a, b, ab, fun x => ?_⟩
      have : x ∈ (univ.filter fun k => triangle A.mask y z k) ↔ x = a ∨ x = b := by rw [h]; simp
      rw [← this, mem_filter]
      exact ⟨fun t => ⟨mem_univ _, t.2.1, t.2.2.1, t.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.2.1⟩, fun t => ⟨t.2.2.2.1, t.2.1, t.2.2.1, t.2.2.2.2.2.2, t.2.2.2.2.1, t.2.2.2.2.2.1⟩⟩)
    C.c_symm (fun x x' y z xx t t' => transfers h07 h15 h19 hY A ok xx (tl t) (tl t') t.2.2.2.2.1)
    (fun x x' y z xx t t' => by
      have := charges h07 h15 h19 hY A h11 h23 h24a xx (tl t) (tl t') t.2.2.2.2.1 rfl (ok.outer x x' xx)
      exact ⟨this.1, this.2.1⟩)
    (fun x x' y z y' z' xx t t' s s' h h' => by
      have c1 := (charges h07 h15 h19 hY A h11 h23 h24a xx (tl t) (tl t') t.2.2.2.2.1 rfl (ok.outer x x' xx)).2.2 h
      have c2 := (charges h07 h15 h19 hY A h11 h23 h24a xx (tl s) (tl s') s.2.2.2.2.1 rfl (ok.outer x x' xx)).2.2 h'
      have e := h24c Y hY A y z y' z' x x' xx (tl t) (tl t') (tl s) (tl s') c1 c2
      have m1 : y' ∈ ({y, z} : Finset Label) := by rw [e]; simp
      have m2 : z' ∈ ({y, z} : Finset Label) := by rw [e]; simp
      have ne := s.2.1
      simp only [mem_insert, mem_singleton] at m1 m2
      rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
      · exact absurd rfl ne
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd rfl ne)
    (fun x x' xx ne => by
      refine ((ok.outer x x' xx).all (prod_ge un x x') ?_).1
      by_contra! c
      exact ne (h11 Y hY A x x' ⟨xx, not_lt.mp ((not_congr (long_iff un x x')).mpr (not_lt.mpr c.le))⟩))
  -- angles
  have An : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then C.w x * angle (product Y y z) (product Y x y) (product Y x z) else 0) = 4 * Real.pi * ∑ v, C.w v := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← angle_pairs A hY.1 (by norm_num) cap' fac x, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by rw [mul_ite, mul_zero]
  have Sp : (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then C.G φ Y x y z else 0) =
      (∑ x, ∑ y, ∑ z, if triangle A.mask x y z then C.e φ Y y z + C.t Y x y z + C.c Y x y z else 0) +
      ∑ x, ∑ y, ∑ z, if triangle A.mask x y z then C.w x * angle (product Y y z) (product Y x y) (product Y x z) else 0 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
      split_ifs
      · rfl
      · rw [add_zero]
  -- energy
  have En : (∑ y, ∑ z, if y ≠ z then C.e φ Y y z else 0) = 2 * energy Y - ∑ i, ∑ j, if i ≠ j then ser φ (C.H i j) (product Y i j) else 0 := by
    have d := sum_eq_diag_pairs (fun i j => ‖Y i - Y j‖⁻¹) fun i j => by rw [norm_sub_rev]
    simp only [sub_self, norm_zero, inv_zero, sum_const_zero, zero_add] at d
    rw [energy_eq_pairs, eq_sub_iff_add_eq, ← d]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have : √(2 - 2 * product Y i j) = ‖Y i - Y j‖ := by
        rw [show 2 - 2 * product Y i j = chord Y i j ^ 2 from (chord_sq un i j).symm, Real.sqrt_sq (show 0 ≤ chord Y i j from norm_nonneg _)]; rfl
      unfold HC.e ownF; rw [this]; ring
    · rw [not_not.mp h]; simp
  rw [Sp, An] at F
  linarith

include TT in
/-- The hypotheses without ranges. -/
theorem HC.OK.live (h : C.OK φ N Y A) : C.OKL φ Y A (fun _ _ _ => True) fun _ _ _ => True where
  lam := h.lam
  Xs := h.Xs
  Hs := h.Hs
  Bs := h.Bs
  loc := fun y z e => ⟨fun c => by
      have b := (in_box h07 h15 h19 hY A e).2 c
      obtain ⟨i, hi, m⟩ := cell_exists (L := axS) (n := 38) (by decide) b.1 b.2
      exact ⟨i, by omega, trivial, trivial, m⟩, fun c => by
      have b := (in_box h07 h15 h19 hY A e).1 c
      obtain ⟨i, hi, m⟩ := cell_exists (L := axL) (n := 19) (by decide) b.1 b.2
      exact ⟨i, by omega, trivial, trivial, m⟩⟩
  side := fun y z e => ⟨fun _ hi _ _ => (h.side y z e).sdS TT hi, fun _ hi _ _ => (h.side y z e).sdL TT hi⟩
  outer := h.outer
  edge := fun y z x x' xx t t' => ⟨fun c a ha _ => (h.edge y z x x' xx t t').1 c a ha, fun c a ha _ => (h.edge y z x x' xx t t').2 c a ha⟩
  face := h.face
include TT in
/-- **One-hull inequality.** -/
theorem hull_bound (ok : C.OK φ N Y A) (h11 : S11) (h23 : S23) (h24a : S24a) (h24c : S24c) {E0 : ℝ}
    (hE : E0 ≤ ∑ i, ∑ j, if i ≠ j then ser φ (C.H i j) (product Y i j) else 0) :
    E0 + ∑ t ∈ A.tiles, C.f t - 2 * Real.pi * ∑ v, C.w v ≤ 2 * energy Y :=
  hull_bound_live TT h07 h15 h19 hY A (ok.live TT h07 h15 h19 hY A) h11 h23 h24a h24c hE

/-! ### Ranges of the edges -/
theorem range_of (hy : ∀ i, ‖Y i‖ = 1) {L : List K.Nd} {n0 n1 : ℕ} (h01 : n0 < n1) (hn : n1 < L.length) {y z : Label} {lo hi : ℝ} (l0 : 0 ≤ lo)
    (h0 : lo ≤ chord Y y z) (h1 : chord Y y z ≤ hi) (p0 : pt L n0 ≤ 1 - hi ^ 2 / 2) (p1 : 1 - lo ^ 2 / 2 ≤ pt L n1) :
    ∃ i, i + 1 < L.length ∧ (n0 ≤ i ∧ i ≤ n1) ∧ (n0 ≤ i + 1 ∧ i + 1 ≤ n1) ∧ product Y y z ∈ Set.Icc (pt L i) (pt L (i + 1)) := by
  have s := chord_sq hy y z
  change _ = 2 - 2 * product Y y z at s
  exact cell_range h01 hn (by nlinarith) (by nlinarith)
end face
end
end T21.Face
#print axioms T21.Face.hull_bound_live
#print axioms T21.Face.hull_bound
