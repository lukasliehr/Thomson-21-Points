import T21.TwoInner
import T21.TwoInnerSec
import T21.GlobalHull

/-! A 3-cycle that is not a face contains one point `l`, and the three faces of the hull at its edges are `ijl`, `jkl`, `kil`. -/

namespace T21.Two
open Finset CaseGeometry Fan
open scoped RealInnerProductSpace
noncomputable section

/-- The corner that is least important for `l'` can be replaced by `l`. -/
theorem sector_of {a b c l l' : V} {u v w u' v' w' : ℝ} (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (hw : 0 ≤ w') (e : l = u • a + v • b + w • c) (e' : l' = u' • a + v' • b + w' • c) (h1 : w' / w ≤ u' / u)
    (h2 : w' / w ≤ v' / v) : ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ l' = x • l + y • a + z • b := by
  refine ⟨w'/w, u' - w'/w * u, v' - w'/w * v, div_nonneg hw w0.le, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ u0] at h1; linarith
  · rw [le_div_iff₀ v0] at h2; linarith
  · rw [e, e']
    have : w' = w'/w * w := by field_simp
    nth_rw 1 [this]
    module

theorem dot_low {x y z a b : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (s : 1 ≤ x + y + z)
    (ha : 0.2168 ≤ a) (hb : 0.2168 ≤ b) : 0.2168 ≤ x * 1 + y * a + z * b := by
  nlinarith only [mul_le_mul_of_nonneg_left ha y0.le, mul_le_mul_of_nonneg_left hb z0.le, s, x0]

/-- The products of an inner point with the corners. -/
theorem inner_low {a b c l : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hl : ‖l‖ = 1) (ab : 0.2168 ≤ ⟪a, b⟫)
    (bc : 0.2168 ≤ ⟪b, c⟫) (ca : 0.2168 ≤ ⟪c, a⟫) {x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : l = x • a + y • b + z • c) :
    0.2168 ≤ ⟪l, a⟫ ∧ 0.2168 ≤ ⟪l, b⟫ ∧ 0.2168 ≤ ⟪l, c⟫ := by
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have cc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have sum1 : 1 ≤ x + y + z := by
    have := (norm_add_le (x • a + y • b) (z • c)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [← e, hl, norm_smul, norm_smul, norm_smul, ha, hb, hc, Real.norm_of_nonneg x0.le,
      Real.norm_of_nonneg y0.le, Real.norm_of_nonneg z0.le] at this
    linarith
  rw [e]
  simp only [inner_add_left, real_inner_smul_left, aa, bb, cc]
  rw [real_inner_comm a b, real_inner_comm b c, real_inner_comm c a]
  refine ⟨?_, ?_, ?_⟩
  · have := dot_low x0 y0 z0 sum1 ab ca
    linarith
  · have := dot_low y0 z0 x0 (by linarith) bc ab
    linarith
  · have := dot_low z0 x0 y0 (by linarith) ca bc
    linarith

/-- The geometry of a 3-cycle with an inner point: the normals of the planes over its edges. -/
structure Ring (a b c p q r : V) (sp sq sr : ℝ) : Prop where
  ha : ‖a‖ = 1
  hb : ‖b‖ = 1
  hc : ‖c‖ = 1
  hp : ‖p‖ = 1
  hq : ‖q‖ = 1
  hr : ‖r‖ = 1
  p0 : 0.78 ≤ sp
  q0 : 0.78 ≤ sq
  r0 : 0.78 ≤ sr
  p1 : sp < 1
  q1 : sq < 1
  r1 : sr < 1
  pa : ⟪p, a⟫ = sp
  pb : ⟪p, b⟫ = sp
  qb : ⟪q, b⟫ = sq
  qc : ⟪q, c⟫ = sq
  rc : ⟪r, c⟫ = sr
  ra : ⟪r, a⟫ = sr
  ab : 0.2168 ≤ ⟪a, b⟫
  bc : 0.2168 ≤ ⟪b, c⟫
  ca : 0.2168 ≤ ⟪c, a⟫

theorem Ring.rot {a b c p q r : V} {sp sq sr : ℝ} (R : Ring a b c p q r sp sq sr) : Ring b c a q r p sq sr sp :=
  ⟨R.hb, R.hc, R.ha, R.hq, R.hr, R.hp, R.q0, R.r0, R.p0, R.q1, R.r1, R.p1, R.qb, R.qc, R.rc, R.ra, R.pa, R.pb, R.bc, R.ca, R.ab⟩

/-- A point that is below the three planes and separated from the corners. -/
structure Under (a b c p q r : V) (sp sq sr : ℝ) (l : V) : Prop where
  hl : ‖l‖ = 1
  pl : ⟪p, l⟫ ≤ sp
  ql : ⟪q, l⟫ ≤ sq
  rl : ⟪r, l⟫ ≤ sr
  la : ⟪l, a⟫ ≤ 0.82
  lb : ⟪l, b⟫ ≤ 0.82
  lc : ⟪l, c⟫ ≤ 0.82

theorem Under.rot {a b c p q r l : V} {sp sq sr : ℝ} (R : Under a b c p q r sp sq sr l) : Under b c a q r p sq sr sp l :=
  ⟨R.hl, R.ql, R.rl, R.pl, R.lb, R.lc, R.la⟩

theorem Ring.last {a b c p q r l l' : V} {sp sq sr : ℝ} (R : Ring a b c p q r sp sq sr) (L : Under a b c p q r sp sq sr l)
    (L' : Under a b c p q r sp sq sr l') (ll : ⟪l', l⟫ ≤ 0.82) {u v w u' v' w' : ℝ} (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (hu : 0 ≤ u') (hv : 0 ≤ v') (hw : 0 ≤ w') (e : l = u • a + v • b + w • c) (e' : l' = u' • a + v' • b + w' • c) (h1 : w' / w ≤ u' / u)
    (h2 : w' / w ≤ v' / v) : False := by
  obtain ⟨x, y, z, x0, y0, z0, e''⟩ := sector_of u0 v0 w0 hw e e' h1 h2
  obtain ⟨ta, tb, tc⟩ := inner_low R.ha R.hb R.hc L.hl R.ab R.bc R.ca u0 v0 w0 e
  exact sector_false L.hl L'.hl R.ha R.hb R.hc R.hp R.hq R.hr R.p0 R.q0 R.r0 R.p1 R.q1 R.r1 R.pa R.pb R.qb R.qc R.rc R.ra
    ((real_inner_comm _ _).trans_le L.pl) ((real_inner_comm _ _).trans_le L.ql) ((real_inner_comm _ _).trans_le L.rl)
    ((real_inner_comm _ _).trans_le L'.pl) ta tb tc L.la L.lb L.lc L'.la L'.lb ll u0 v0 w0 e x0 y0 z0 e''

theorem Ring.unique {a b c p q r l l' : V} {sp sq sr : ℝ} (R : Ring a b c p q r sp sq sr) (L : Under a b c p q r sp sq sr l)
    (L' : Under a b c p q r sp sq sr l') (ll : ⟪l', l⟫ ≤ 0.82) {u v w u' v' w' : ℝ} (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (hu : 0 ≤ u') (hv : 0 ≤ v') (hw : 0 ≤ w') (e : l = u • a + v • b + w • c) (e' : l' = u' • a + v' • b + w' • c) : False := by
  have r1 : ∀ (x y z : ℝ), x • a + y • b + z • c = y • b + z • c + x • a := fun x y z => by abel
  have r2 : ∀ (x y z : ℝ), x • a + y • b + z • c = z • c + x • a + y • b := fun x y z => by abel
  rcases le_total (w'/w) (u'/u) with h | h
  · rcases le_total (w'/w) (v'/v) with g | g
    · exact R.last L L' ll u0 v0 w0 hu hv hw e e' h g
    · exact R.rot.rot.last L.rot.rot L'.rot.rot ll w0 u0 v0 hw hu hv (e.trans (r2 ..)) (e'.trans (r2 ..)) g (g.trans h)
  · rcases le_total (u'/u) (v'/v) with g | g
    · exact R.rot.last L.rot L'.rot ll v0 w0 u0 hv hw hu (e.trans (r1 ..)) (e'.trans (r1 ..)) g h
    · exact R.rot.rot.last L.rot.rot L'.rot.rot ll w0 u0 v0 hw hu hv (e.trans (r2 ..)) (e'.trans (r2 ..)) (g.trans h) g

/-- Three faces around one point. -/
structure Three (Y : Config) (l i j k : Label) (p q r : V) (sp sq sr : ℝ) : Prop where
  li : l ≠ i
  lj : l ≠ j
  lk : l ≠ k
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i
  ring : Ring (Y i) (Y j) (Y k) p q r sp sq sr
  pl : ⟪p, Y l⟫ = sp
  ql : ⟪q, Y l⟫ = sq
  rl : ⟪r, Y l⟫ = sr
  ps : ∀ m, ⟪p, Y m⟫ ≤ sp
  qs : ∀ m, ⟪q, Y m⟫ ≤ sq
  rs : ∀ m, ⟪r, Y m⟫ ≤ sr
  inside : ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Y l = x • Y i + y • Y j + z • Y k

theorem one_inner {Y : Config} (hy : admissible Y) (sep : ∀ i j, i ≠ j → 0.60 < chord Y i j) (cap : Cap Y 0.78) (A : Faceted Y)
    {i j k : Label} (cy : triangle A.mask i j k) (no : {i, j, k} ∉ A.tiles) :
    ∃ l p q r sp sq sr, Three Y l i j k p q r sp sq sr := by
  have un := hy.2
  have hh : (0 : ℝ) ≤ 0.78 := by norm_num
  have h2 : (1 : ℝ) ≤ 2 * 0.78 ^ 2 := by norm_num
  have cy1 : triangle A.mask j k i := ⟨cy.2.1, cy.2.2.1, cy.1, cy.2.2.2.2.1, cy.2.2.2.2.2, cy.2.2.2.1⟩
  have cy2 : triangle A.mask k i j := ⟨cy1.2.1, cy1.2.2.1, cy1.1, cy1.2.2.2.2.1, cy1.2.2.2.2.2, cy1.2.2.2.1⟩
  have n1 : ({j, k, i} : Finset Label) = {i, j, k} := by ext; simp; tauto
  have n2 : ({k, i, j} : Finset Label) = {i, j, k} := by ext; simp; tauto
  obtain ⟨x, tx, ix, jx, kx, u, v, w, u0, v0, w0, ex⟩ := A.inner_apex hy cap cy hh h2 no
  obtain ⟨y, ty, jy, ky, iy, u', v', w', u0', v0', w0', ey⟩ := A.inner_apex hy cap cy1 hh h2 (n1 ▸ no)
  obtain ⟨z, tz, kz, iz, jz, u₂, v₂, w₂, u0₂, v0₂, w0₂, ez⟩ := A.inner_apex hy cap cy2 hh h2 (n2 ▸ no)
  obtain ⟨p, sp, hp, hsp, onp, lep⟩ := A.tile_plane cap tx
  obtain ⟨q, sq, hq, hsq, onq, leq⟩ := A.tile_plane cap ty
  obtain ⟨r, sr, hr, hsr, onr, ler⟩ := A.tile_plane cap tz
  have dot : ∀ a b : Label, a ≠ b → ⟪Y a, Y b⟫ ≤ 0.82 := fun a b ab => by
    have d := sep a b ab
    have g := norm_sub_sq_real (Y a) (Y b)
    rw [un, un] at g; rw [chord] at d
    nlinarith only [d, g]
  have lt1 {n : V} {s : ℝ} {a b : Label} (hn : ‖n‖ = 1) (ab : a ≠ b) (na : ⟪n, Y a⟫ = s) (nb : ⟪n, Y b⟫ = s) : s < 1 := by
    have h := real_inner_le_norm n (Y a + Y b)
    rw [hn, one_mul, inner_add_right, na, nb] at h
    have g := norm_add_sq_real (Y a) (Y b)
    rw [un, un] at g
    nlinarith only [h, g, dot a b ab, norm_nonneg (Y a + Y b)]
  have edge {n : V} {s : ℝ} {a b : Label} (hn : ‖n‖ = 1) (hs : 0.78 < s) (na : ⟪n, Y a⟫ = s) (nb : ⟪n, Y b⟫ = s) : 0.2168 ≤ ⟪Y a, Y b⟫ := by
    have := edge_product_of_support hn (un a) (un b) hh (hs.trans_eq na.symm) (hs.trans_eq nb.symm)
    norm_num at this ⊢; linarith
  have pi := onp i (by simp); have pj := onp j (by simp); have px := onp x (by simp)
  have qj := onq j (by simp); have qk := onq k (by simp); have qy := onq y (by simp)
  have rk := onr k (by simp); have ri := onr i (by simp); have rz := onr z (by simp)
  have R : Ring (Y i) (Y j) (Y k) p q r sp sq sr := ⟨un i, un j, un k, hp, hq, hr, hsp.le, hsq.le, hsr.le, lt1 hp cy.1 pi pj,
    lt1 hq cy.2.1 qj qk, lt1 hr cy.2.2.1 rk ri, pi, pj, qj, qk, rk, ri, edge hp hsp pi pj, edge hq hsq qj qk, edge hr hsr rk ri⟩
  have Un : ∀ m, m ≠ i → m ≠ j → m ≠ k → Under (Y i) (Y j) (Y k) p q r sp sq sr (Y m) := fun m a b c =>
    ⟨un m, lep m, leq m, ler m, dot _ _ a, dot _ _ b, dot _ _ c⟩
  have ey' : Y y = w' • Y i + u' • Y j + v' • Y k := by rw [ey]; abel
  have ez' : Y z = v₂ • Y i + w₂ • Y j + u₂ • Y k := by rw [ez]; abel
  have Ux := Un x ix.symm jx.symm kx.symm
  have xy : y = x := by
    by_contra h
    exact R.unique Ux (Un y iy.symm jy.symm ky.symm) (dot _ _ h) u0 v0 w0 w0'.le u0'.le v0'.le ex ey'
  have xz : z = x := by
    by_contra h
    exact R.unique Ux (Un z iz.symm jz.symm kz.symm) (dot _ _ h) u0 v0 w0 v0₂.le w0₂.le u0₂.le ex ez'
  subst xy; rw [xz] at rz
  exact ⟨y, p, q, r, sp, sq, sr, ix.symm, jx.symm, kx.symm, cy.1, cy.2.1, cy.2.2.1, R, px, qy, rz, lep, leq, ler, u, v, w, u0, v0, w0, ex⟩

end
end T21.Two
