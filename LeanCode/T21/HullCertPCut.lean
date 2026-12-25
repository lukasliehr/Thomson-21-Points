import T21.HullCertPTree
import T21.HullCertPUse

/-! # Certificates of a fixed hull with their own function set: `rcut` gives one inequality for all sets of long edges -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Gen
open T21.Cls hiding byt lab1 byt_lt force_eq
open T21.Face.K (Fa Pr allS allL' rawS rawL cfS cfL c40 c21 W0 rp61 top40 top61)
open T21.Face (VecP edgeOK mX bX GoodS GoodL HC bd xOK_sound)
open scoped Classical

/-! ### The bounds of one face -/
theorem rface_sound {v q y : ℕ} (hv : v < 2 ^ 224) (sm : ∀ l < 7, bt v (32 * l) 32 < 2 ^ 26) (hq : q < 2 ^ 60) (hy : y < 2 ^ 31) (h : rface v q y = true) :
    y ≤ bt v 0 32 + 4194300 ∧ y ≤ bt v 32 32 + 4 * bt q 0 20 + 2097150 ∧ y ≤ bt v 64 32 + 4 * bt q 0 20 + 4 * bt q 20 20 ∧
      y ≤ bt v 96 32 + 4 * bt q 20 20 + 2097150 ∧ y ≤ bt v 128 32 + 4 * bt q 20 20 + 4 * bt q 40 20 ∧ y ≤ bt v 160 32 + 4 * bt q 40 20 + 2097150 ∧
      y ≤ bt v 192 32 + 4 * bt q 40 20 + 4 * bt q 0 20 := by
  have p0 : Nat.land q 1048575 = bt q 0 20 := land_eq q 20 rfl
  have p1 : Nat.land (Nat.shiftRight q 20) 1048575 = bt q 20 20 := fld_eq q 20 20 rfl
  have p2 : Nat.shiftRight q 40 = bt q 40 20 := by
    show q >>> 40 = _
    rw [Nat.shiftRight_eq_div_pow, bt, Nat.mod_eq_of_lt]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hq)
  have l0 := bt_lt q 0 20; have l1 := bt_lt q 20 20; have l2 := bt_lt q 40 20
  have rr : v = bt v 0 32 + 2 ^ 32 * bt v 32 32 + 2 ^ 64 * bt v 64 32 + 2 ^ 96 * bt v 96 32 + 2 ^ 128 * bt v 128 32 + 2 ^ 160 * bt v 160 32 + 2 ^ 192 * bt v 192 32 := by
    have a := bt_full hv
    rw [show 224 = 32 + (32 + (32 + (32 + (32 + (32 + 32))))) by norm_num, bt_split, bt_split, bt_split, bt_split, bt_split, bt_split] at a
    simp only [Nat.zero_add, Nat.reduceAdd] at a
    exact a.symm.trans (by ring)
  have v0 := sm 0 (by norm_num); have v1 := sm 1 (by norm_num); have v2 := sm 2 (by norm_num); have v3 := sm 3 (by norm_num)
  have v4 := sm 4 (by norm_num); have v5 := sm 5 (by norm_num); have v6 := sm 6 (by norm_num)
  simp only [Nat.reduceMul] at v0 v1 v2 v3 v4 v5 v6
  unfold rface at h
  rw [p0, p1, p2] at h
  generalize bt v 0 32 = a0 at *; generalize bt v 32 32 = a1 at *; generalize bt v 64 32 = a2 at *; generalize bt v 96 32 = a3 at *
  generalize bt v 128 32 = a4 at *; generalize bt v 160 32 = a5 at *; generalize bt v 192 32 = a6 at *
  generalize bt q 0 20 = q0 at *; generalize bt q 20 20 = q1 at *; generalize bt q 40 20 = q2 at *
  have e : Nat.add v (Nat.add 3064988158728503055077010987947742390264746818618261500 (Nat.add (Nat.mul q0 25108406941546723055343157692830665664483208754168156127232)
      (Nat.add (Nat.mul q1 1361129468000666503984342756396086853632) (Nat.mul q2 25108406947392729606027898833329158849128052286206941069312)))) =
      (a0 + 4194300) + 2 ^ 32 * (a1 + 4 * q0 + 2097150) + 2 ^ 64 * (a2 + 4 * q0 + 4 * q1) + 2 ^ 96 * (a3 + 4 * q1 + 2097150) + 2 ^ 128 * (a4 + 4 * q1 + 4 * q2) +
      2 ^ 160 * (a5 + 4 * q2 + 2097150) + 2 ^ 192 * (a6 + 4 * q2 + 4 * q0) := by
    show v + (3064988158728503055077010987947742390264746818618261500 + (q0 * 25108406941546723055343157692830665664483208754168156127232 +
      (q1 * 1361129468000666503984342756396086853632 + q2 * 25108406947392729606027898833329158849128052286206941069312))) = _
    rw [rr]; ring
  rw [e] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := lane_ge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h hy
  exact ⟨h0 (by decide +kernel), h1 (by decide +kernel), h2 (by decide +kernel), h3 (by decide +kernel), h4 (by decide +kernel), h5 (by decide +kernel), h6 (by decide +kernel)⟩

/-! ### The loops of `rcut`, with variables for the functions -/
theorem rf_abs (f : ℕ → ℕ → ℕ → Bool) (V D : ℕ) (k : ℕ → Bool) : ∀ (N S : ℕ),
    (Nat.rec (motive := fun _ => ℕ → Bool) k (fun i ih S => T21.Cls.force (Nat.land (Nat.shiftRight V (Nat.mul 224 i)) 26959946667150639794667015087019630673637144422540572481103610249215) fun v =>
      T21.Cls.force (Nat.land (Nat.shiftRight D (Nat.mul 60 i)) 1152921504606846975) fun q => T21.Cls.force (Nat.land (Nat.shiftRight D (Nat.add 2280 (Nat.mul 32 i))) 2147483647) fun y =>
      Bool.rec (motive := fun _ => Bool) false (T21.Cls.force (Nat.add S y) ih) (f v q y)) N : ℕ → Bool) S = true →
    (∀ i < N, f (bt V (224 * i) 224) (bt D (60 * i) 60) (bt D (2280 + 32 * i) 31) = true) ∧ k (S + ∑ i ∈ range N, bt D (2280 + 32 * i) 31) = true
  | 0, S, h => ⟨fun _ h => absurd h (by omega), by rw [range_zero, sum_empty, add_zero]; exact h⟩
  | N + 1, S, h => by
    replace h := (frc _ _).symm.trans h
    replace h := (frc _ _).symm.trans h
    replace h := (frc _ _).symm.trans h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    replace h2 := (frc _ _).symm.trans h2
    rw [fld_eq V _ 224 (by norm_num), fld_eq D _ 60 (by norm_num), fld_eq D _ 31 (by norm_num)] at h1
    rw [fld_eq D _ 31 (by norm_num)] at h2
    obtain ⟨g1, g2⟩ := rf_abs f V D k N _ h2
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact g1 i hi
      · exact h1
    · rw [sum_range_succ, Nat.add_comm (∑ i ∈ range N, _), ← Nat.add_assoc]; exact g2

theorem ov_abs (g : ℕ → ℕ) (E : ℕ) (k : ℕ → Bool) : ∀ (n a : ℕ),
    (Nat.rec (motive := fun _ => ℕ → Bool) k (fun e ih acc => T21.Cls.force (Nat.land (Nat.shiftRight E (Nat.mul 16 e)) 65535) fun r =>
      T21.Cls.force (Nat.add acc (Nat.sub (g r) 1048575)) ih) n : ℕ → Bool) a = true → k (a + ∑ e ∈ range n, (g (bt E (16 * e) 16) - 1048575)) = true
  | 0, a, h => by rw [range_zero, sum_empty, add_zero]; exact h
  | n + 1, a, h => by
    replace h := (frc _ _).symm.trans h
    replace h := (frc _ _).symm.trans h
    rw [fld_eq E _ 16 (by norm_num)] at h
    have := ov_abs g E k n _ h
    rw [sum_range_succ, Nat.add_comm (∑ e ∈ range n, _), ← Nat.add_assoc]; exact this

/-- sum of the two prices of the edge `e` -/
abbrev dsum (D E e : ℕ) : ℕ := dd2 D 0 20 (bt E (16 * e) 16)
theorem rcut_ex {V th E D : ℕ} (h : rcut V th E D = true) : (∀ i < 38, rface (bt V (224 * i) 224) (bt D (60 * i) 60) (bt D (2280 + 32 * i) 31) = true) ∧
    th + 4000000 * (∑ e ∈ range 57, (dsum D E e - 1048575) + Nat.shiftRight D 3496) ≤ 1000000 * ∑ i ∈ range 38, bt D (2280 + 32 * i) 31 + 4294967296000000 := by
  unfold rcut rfaces at h
  obtain ⟨h1, h2⟩ := rf_abs rface V D (fun S => T21.HC1.over D 0 20 E (fun o =>
    Nat.ble (Nat.add th (Nat.mul 4000000 (Nat.add o (Nat.shiftRight D 3496)))) (Nat.add (Nat.mul 1000000 S) 4294967296000000)) 57 0) 38 0 h
  refine ⟨h1, ?_⟩
  unfold T21.HC1.over at h2
  have h3 := ov_abs (dd2 D 0 20) E _ 57 0 h2
  rw [Nat.zero_add, Nat.zero_add] at h3
  exact Nat.le_of_ble_eq_true h3

/-! ### A face of a function set -/
/-- the bounds of a face from three lists of checks at the nodes -/
theorem good7 {p : Pr} {m d0 d1 d2 x0 x1 x2 : ℕ} {v : ℕ → ℕ} (hv : ∀ l < 7, v l < 2 ^ 26) (hS : GoodS p m ⟨d0, d1, d2, x0, x1, x2, kv (v 0), 0⟩)
    (g0 : GoodL p m ⟨d0, d1, d2, x0, x1, x2, kv (v 1), kv (v 2)⟩) (g1 : GoodL p m ⟨d1, d2, d0, x1, x2, x0, kv (v 3), kv (v 4)⟩)
    (g2 : GoodL p m ⟨d2, d0, d1, x2, x0, x1, kv (v 5), kv (v 6)⟩) : GoodV p m d0 d1 d2 x0 x1 x2 (v7 v) := by
  intro D Y x y z hp hm e0 e1 e2 k0 k1 k2 s nl f
  have cs (a b : Label) : chord Y a b = chord Y b a := norm_sub_rev _ _
  have K0 := bd_kv (hv 0 (by norm_num)); have K1 := bd_kv (hv 1 (by norm_num)); have K2 := bd_kv (hv 2 (by norm_num)); have K3 := bd_kv (hv 3 (by norm_num))
  have K4 := bd_kv (hv 4 (by norm_num)); have K5 := bd_kv (hv 5 (by norm_num)); have K6 := bd_kv (hv 6 (by norm_num))
  generalize kv (v 0) = b0 at *; generalize kv (v 1) = b1 at *; generalize kv (v 2) = b2 at *; generalize kv (v 3) = b3 at *; generalize kv (v 4) = b4 at *
  generalize kv (v 5) = b5 at *; generalize kv (v 6) = b6 at *
  have FS : D.Fits ⟨d0, d1, d2, x0, x1, x2, b0, 0⟩ x y z := ⟨e0.symm, e1.symm, e2.symm, k0.symm, k1.symm, k2.symm⟩
  have F0 : D.Fits ⟨d0, d1, d2, x0, x1, x2, b1, b2⟩ x y z := ⟨e0.symm, e1.symm, e2.symm, k0.symm, k1.symm, k2.symm⟩
  have F1 : D.Fits ⟨d1, d2, d0, x1, x2, x0, b3, b4⟩ y z x := ⟨e1.symm, e2.symm, e0.symm, k1.symm.trans (s ..), k2.symm.trans (s ..), k0.symm⟩
  have F2 : D.Fits ⟨d2, d0, d1, x2, x0, x1, b5, b6⟩ z x y := ⟨e2.symm, e0.symm, e1.symm, k2.symm, k0.symm.trans (s ..), k1.symm.trans (s ..)⟩
  rw [← hp, ← hm] at hS g0 g1 g2
  cases l0 : long Y y z <;> cases l1 : long Y x z <;> cases l2 : long Y x y <;> rw [l0, l1, l2] at f <;> simp only [v7] at f
  · exact ⟨x, y, z, rfl, .S _ hS FS (by rw [K0]; exact f) (long_false l0) (long_false l1) (long_false l2)⟩
  · exact ⟨z, x, y, set_zxy .., .M _ g2 F2 (by rw [← set_zxy x y z, K5]; exact f)
      (long_true l2) (by rw [cs]; exact long_false l0) (by rw [cs]; exact long_false l1)⟩
  · exact ⟨y, z, x, set_yzx .., .M _ g1 F1 (by rw [← set_yzx x y z, K3]; exact f)
      (by rw [cs]; exact long_true l1) (by rw [cs]; exact long_false l2) (long_false l0)⟩
  · exact ⟨y, z, x, set_yzx .., .D _ g1 F1 (by rw [← set_yzx x y z, K4]; exact f)
      (by rw [cs]; exact long_true l1) (by rw [cs]; exact long_true l2) (long_false l0)⟩
  · exact ⟨x, y, z, rfl, .M _ g0 F0 (by rw [K1]; exact f) (long_true l0) (long_false l1) (long_false l2)⟩
  · exact ⟨z, x, y, set_zxy .., .D _ g2 F2 (by rw [← set_zxy x y z, K6]; exact f)
      (long_true l2) (by rw [cs]; exact long_true l0) (by rw [cs]; exact long_false l1)⟩
  · exact ⟨x, y, z, rfl, .D _ g0 F0 (by rw [K2]; exact f) (long_true l0) (long_true l1) (long_false l2)⟩
  · exact absurd ⟨l0, l1, l2⟩ nl

/-! ### The lists of `rmkS` and `rmkL` -/
/-- weight, vector and bounds of a function set -/
abbrev RS.w (R : RS) (x : ℕ) : ℕ := rw1 R x
def RS.fS (R : RS) (i : ℕ) : Fa := ⟨rw1 R (3 * i), rw1 R (3 * i + 1), rw1 R (3 * i + 2), rx1 R (3 * i), rx1 R (3 * i + 1), rx1 R (3 * i + 2), kv (rv1 R i 0), 0⟩
def RS.f0 (R : RS) (i : ℕ) : Fa := ⟨rw1 R (3 * i), rw1 R (3 * i + 1), rw1 R (3 * i + 2), rx1 R (3 * i), rx1 R (3 * i + 1), rx1 R (3 * i + 2), kv (rv1 R i 1), kv (rv1 R i 2)⟩
def RS.f1 (R : RS) (i : ℕ) : Fa := ⟨rw1 R (3 * i + 1), rw1 R (3 * i + 2), rw1 R (3 * i), rx1 R (3 * i + 1), rx1 R (3 * i + 2), rx1 R (3 * i), kv (rv1 R i 3), kv (rv1 R i 4)⟩
def RS.f2 (R : RS) (i : ℕ) : Fa := ⟨rw1 R (3 * i + 2), rw1 R (3 * i), rw1 R (3 * i + 1), rx1 R (3 * i + 2), rx1 R (3 * i), rx1 R (3 * i + 1), kv (rv1 R i 5), kv (rv1 R i 6)⟩
def RS.lS (R : RS) : ℕ → ℕ → List Fa
  | 0, _ => []
  | n + 1, i => R.fS i :: RS.lS R n (i + 1)
def RS.lL (R : RS) : ℕ → ℕ → List Fa
  | 0, _ => []
  | n + 1, i => R.f0 i :: R.f1 i :: R.f2 i :: RS.lL R n (i + 1)
theorem rmkS_eq (R : RS) : ∀ (n i : ℕ) (k : List Fa → Bool), rmkS R n i k = k (R.lS n i)
  | 0, _, _ => rfl
  | n + 1, i, k => (rmkS_eq R n (i + 1) fun L => k (R.fS i :: L) :)
theorem rmkL_eq (R : RS) : ∀ (n i : ℕ) (k : List Fa → Bool), rmkL R n i k = k (R.lL n i)
  | 0, _, _ => rfl
  | n + 1, i, k => (rmkL_eq R n (i + 1) fun L => k (R.f0 i :: R.f1 i :: R.f2 i :: L) :)
theorem mem_RS (R : RS) : ∀ (n i j : ℕ), i ≤ j → j < i + n → R.fS j ∈ R.lS n i ∧ R.f0 j ∈ R.lL n i ∧ R.f1 j ∈ R.lL n i ∧ R.f2 j ∈ R.lL n i
  | 0, i, j, h1, h2 => by omega
  | n + 1, i, j, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · simp [RS.lS, RS.lL]
    · obtain ⟨a, b, c, d⟩ := mem_RS R n (i + 1) j h1 (by omega)
      simp only [RS.lS, RS.lL, List.mem_cons]
      exact ⟨.inr a, .inr (.inr (.inr b)), .inr (.inr (.inr c)), .inr (.inr (.inr d))⟩

/-- the bounds of the face `i` are correct -/
def RS.Ok (R : RS) (p : Pr) (m i : ℕ) : Prop := GoodV p m (rw1 R (3 * i)) (rw1 R (3 * i + 1)) (rw1 R (3 * i + 2)) (rx1 R (3 * i)) (rx1 R (3 * i + 1)) (rx1 R (3 * i + 2))
  (v7 fun l => rv1 R i l)
/-- **The checks at the nodes** for the faces `i, ..., i + n - 1` -/
theorem rs_of {R : RS} {p : Pr} {m n i : ℕ} (hS : rmkS R n i (fun l => allS p m rawS cfS c40 mX bX top40 l) = true)
    (hL : rmkL R n i (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true) : ∀ j, i ≤ j → j < i + n → R.Ok p m j := by
  intro j h1 h2
  rw [rmkS_eq] at hS; rw [rmkL_eq] at hL
  obtain ⟨a, b, c, d⟩ := mem_RS R n i j h1 h2
  exact good7 (fun l _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)) ⟨_, hS, a⟩ ⟨_, hL, b⟩ ⟨_, hL, c⟩ ⟨_, hL, d⟩
theorem rs_join {R : RS} {p : Pr} {m a b c : ℕ} (h : ∀ i, a ≤ i → i < b → R.Ok p m i) (k : ∀ i, b ≤ i → i < c → R.Ok p m i) :
    ∀ i, a ≤ i → i < c → R.Ok p m i := fun i h1 h2 => (Nat.lt_or_ge i b).elim (h i h1) fun h3 => k i h3 h2

/-! ### The edges of a hull -/
/-- the two sides of the edge `e`, and the edge of a side -/
abbrev s1 (E e : ℕ) : ℕ := bt E (16 * e) 8
abbrev s2 (E e : ℕ) : ℕ := bt E (16 * e + 8) 8
/-- `E` lists the sides of the hull `F` in pairs, `W` is the inverse list -/
structure EdgOK (F E W : ℕ) : Prop where
  darts : darts 38 F 0 = true
  we : ∀ k < 114, bt E (8 * k) 8 < 114 ∧ bt W (8 * bt E (8 * k) 8) 8 = k
  ew : ∀ x < 114, bt W (8 * x) 8 < 114 ∧ bt E (8 * bt W (8 * x) 8) 8 = x
  rev : ∀ e < 57, fv F (nx (s1 E e)) = fv F (nx (nx (s2 E e))) ∧ fv F (nx (nx (s1 E e))) = fv F (nx (s2 E e))

section edges
variable {F E W : ℕ} (h : EdgOK F E W)
include h
theorem EdgOK.s1_lt {e : ℕ} (he : e < 57) : s1 E e < 114 := by have := (h.we (2 * e) (by omega)).1; rwa [show 8 * (2 * e) = 16 * e by ring] at this
theorem EdgOK.s2_lt {e : ℕ} (he : e < 57) : s2 E e < 114 := by have := (h.we (2 * e + 1) (by omega)).1; rwa [show 8 * (2 * e + 1) = 16 * e + 8 by ring] at this
/-- every side belongs to an edge -/
theorem EdgOK.side {x : ℕ} (hx : x < 114) : ∃ e < 57, x = s1 E e ∨ x = s2 E e := by
  obtain ⟨a, b⟩ := h.ew x hx
  generalize bt W (8 * x) 8 = k at *
  refine ⟨k / 2, by omega, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one k with c | c
  · left; rw [← b]; unfold s1; congr 1; omega
  · right; rw [← b]; unfold s2; congr 1; omega
/-- two sides with opposite labels are the sides of an edge -/
theorem EdgOK.opp {x x' : ℕ} (hx : x < 114) (hx' : x' < 114) (e1 : fv F (nx x) = fv F (nx (nx x'))) (e2 : fv F (nx (nx x)) = fv F (nx x')) :
    ∃ e < 57, (x = s1 E e ∧ x' = s2 E e) ∨ (x = s2 E e ∧ x' = s1 E e) := by
  obtain ⟨e, he, k⟩ := h.side hx
  obtain ⟨r1, r2⟩ := h.rev e he
  have D := darts_of h.darts
  have un : ∀ y < 114, fv F (nx x') = fv F (nx y) → fv F (nx (nx x')) = fv F (nx (nx y)) → x' = y := fun y hy a b =>
    nx_inj (D.2 _ (nx_lt hx') _ (nx_lt hy) a b)
  refine ⟨e, he, ?_⟩
  rcases k with rfl | rfl
  · exact .inl ⟨rfl, un _ (h.s2_lt he) (e2.symm.trans r2) (e1.symm.trans r1)⟩
  · exact .inr ⟨rfl, un _ (h.s1_lt he) (e2.symm.trans r1.symm) (e1.symm.trans r2.symm)⟩
/-- a sum over the sides is a sum over the edges -/
theorem EdgOK.sum (g : ℕ → ℝ) : ∑ x ∈ range 114, g x = ∑ e ∈ range 57, (g (s1 E e) + g (s2 E e)) := by
  have a : ∑ x ∈ range 114, g x = ∑ k ∈ range 114, g (bt E (8 * k) 8) :=
    sum_nbij' (fun x => bt W (8 * x) 8) (fun k => bt E (8 * k) 8) (fun x hx => mem_range.mpr (h.ew x (mem_range.mp hx)).1)
      (fun k hk => mem_range.mpr (h.we k (mem_range.mp hk)).1) (fun x hx => (h.ew x (mem_range.mp hx)).2) (fun k hk => (h.we k (mem_range.mp hk)).2)
      fun x hx => by rw [(h.ew x (mem_range.mp hx)).2]
  have two (f : ℕ → ℝ) : ∀ n, ∑ k ∈ range (2 * n), f k = ∑ e ∈ range n, (f (2 * e) + f (2 * e + 1)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
  rw [a, show 114 = 2 * 57 by norm_num, two]
  exact sum_congr rfl fun e _ => by rw [show 8 * (2 * e) = 16 * e by ring, show 8 * (2 * e + 1) = 16 * e + 8 by ring]
end edges

/-! ### Function sets -/
/-- the threshold: energy bound and angles -/
def ThR (H : List ℕ) (m : ℕ) (d : ℕ) (th : ℕ) : Prop :=
  (1000000 : ℝ) * (2 ^ 20 * (2 * T21.U + 456 - Face.e0 H) + 159383400) + 1000000 * (2 * Real.pi * ∑ v ∈ range 21, ((m : ℝ) + bt d (32 * (v + 1)) 32)) ≤ th
structure SetOK (F E W : ℕ) (p : Pr) (m : ℕ) (H : List ℕ) (b dd X V th : ℕ) : Prop where
  core : Core p m H b
  edg : EdgOK F E W
  vec : ∀ x < 114, VecP (rx1 ⟨F, dd, X, V, W, b⟩ x)
  pair : ∀ e < 57, edgeOK b (rx1 ⟨F, dd, X, V, W, b⟩ (s1 E e)) (rx1 ⟨F, dd, X, V, W, b⟩ (s2 E e)) = true
  small : ∀ j < 266, bt V (32 * j) 32 < 2 ^ 26
  good : ∀ i < 38, RS.Ok ⟨F, dd, X, V, W, b⟩ p m i
  thr : ThR H m dd th

theorem edgeOK_comm (b x y : ℕ) : edgeOK b x y = edgeOK b y x := by
  unfold edgeOK; rw [show Nat.add x y = Nat.add y x from Nat.add_comm x y]

/-- **A certificate of a hull gives the inequality for the set of long edges of a minimizer.** -/
theorem cut_row (h07 : Known) {F E W : ℕ} {p : Pr} {m : ℕ} {H : List ℕ} {b dd X V th D : ℕ} (ok : SetOK F E W p m H b dd X V th) (c : rcut V th E D = true)
    {Y : Config} (hY : minimizes Y) (A : Faceted Y) {T : Atlas} (hT : T = A.atlas ∨ T = flip A.atlas) {φ : ℕ → Label} (L : Lay T F φ) :
    CutOn (Nat.shiftRight D 3496) (dsum D E) fun e => lg Y F φ (s1 E e) := by
  have DF := darts_of ok.edg.darts
  obtain ⟨h1, h2⟩ := rcut_ex c
  have wt1 : ∀ x < 114, rw1 ⟨F, dd, X, V, W, b⟩ x = bt dd (32 * fv F x) 32 := by
    intro x hx
    have a : Nat.land (Nat.shiftRight F (Nat.mul 8 x)) 255 = 8 * fv F x := by
      rw [fld_eq F _ 8 (by norm_num), ← (DF.1 x hx).2.2]; exact bt_byt F x
    show Nat.land (Nat.shiftRight dd (Nat.mul 4 (Nat.land (Nat.shiftRight F (Nat.mul 8 x)) 255))) 4294967295 = _
    rw [a, fld_eq dd _ 32 (by norm_num), show Nat.mul 4 (8 * fv F x) = 32 * fv F x by show 4 * _ = _; ring]
  have pr (x : ℕ) : pr1 D 0 20 x = bt D (20 * x) 20 := by
    show Nat.land (Nat.shiftRight D (Nat.add 0 (Nat.mul 20 x))) 1048575 = _
    rw [fld_eq D _ 20 (by norm_num), show Nat.add 0 (Nat.mul 20 x) = 20 * x from Nat.zero_add _]
  have key := cutV h07 hY A ok.core hT DF L (fun x => rx1 ⟨F, dd, X, V, W, b⟩ x) (fun v => bt dd (32 * v) 32) ok.vec (fun x hx x' hx' e1 e2 => by
      obtain ⟨e, he, k⟩ := ok.edg.opp hx hx' e1 e2
      rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ok.pair e he
      · rw [edgeOK_comm]; exact ok.pair e he)
    (fun x => bt D (20 * x) 20) (fun i => bt D (2280 + 32 * i) 31) (fun i => v7 fun l => rv1 ⟨F, dd, X, V, W, b⟩ i l) (fun i hi => by
      have := ok.good i hi
      unfold RS.Ok at this
      rwa [wt1 _ (by omega), wt1 _ (by omega), wt1 _ (by omega)] at this) (fun i hi l0 l1 l2 ns => by
      have vv : ∀ l < 7, bt (bt V (224 * i) 224) (32 * l) 32 = rv1 ⟨F, dd, X, V, W, b⟩ i l ∧ bt (bt V (224 * i) 224) (32 * l) 32 < 2 ^ 26 := by
        intro l hl
        have a : bt (bt V (224 * i) 224) (32 * l) 32 = bt V (32 * (7 * i + l)) 32 := by rw [bt_bt _ _ _ _ _ (by omega)]; congr 1; ring
        have s := ok.small (7 * i + l) (by omega)
        refine ⟨?_, by rw [a]; exact s⟩
        show _ = Nat.land (Nat.shiftRight V (Nat.add (Nat.mul 224 i) (Nat.mul 32 l))) 67108863
        rw [fld_eq V _ 26 (by norm_num), a, show Nat.add (Nat.mul 224 i) (Nat.mul 32 l) = 32 * (7 * i + l) by show 224 * i + 32 * l = _; ring]
        have := bt_split V (32 * (7 * i + l)) 26 6
        have q := bt_lt V (32 * (7 * i + l)) 26
        norm_num at this s q
        omega
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := rface_sound (bt_lt _ _ 224) (fun l hl => (vv l hl).2) (bt_lt _ _ 60) (bt_lt _ _ 31) (h1 i hi)
      have q (t : ℕ) (ht : t < 3) : bt (bt D (60 * i) 60) (20 * t) 20 = bt D (20 * (3 * i + t)) 20 := by rw [bt_bt _ _ _ _ _ (by omega)]; congr 1; ring
      have q0 := q 0 (by norm_num); have q1 := q 1 (by norm_num); have q2 := q 2 (by norm_num)
      have w0 := (vv 0 (by norm_num)).1; have w1 := (vv 1 (by norm_num)).1; have w2 := (vv 2 (by norm_num)).1; have w3 := (vv 3 (by norm_num)).1
      have w4 := (vv 4 (by norm_num)).1; have w5 := (vv 5 (by norm_num)).1; have w6 := (vv 6 (by norm_num)).1
      simp only [Nat.reduceMul, Nat.add_zero] at q0 q1 q2 w0 w1 w2 w3 w4 w5 w6
      rw [w0] at b0; rw [w1, q0] at b1; rw [w2, q0, q1] at b2; rw [w3, q1] at b3; rw [w4, q1, q2] at b4; rw [w5, q2] at b5; rw [w6, q2, q0] at b6
      exact le7 b0 b1 b2 b3 b4 b5 b6 l0 l1 l2 ns)
  rw [ok.edg.sum] at key
  have thr := ok.thr
  unfold ThR at thr
  -- the two sides of an edge are long together
  have lgs : ∀ e < 57, lg Y F φ (s2 E e) = lg Y F φ (s1 E e) := by
    intro e he
    obtain ⟨r1, r2⟩ := ok.edg.rev e he
    unfold lg; rw [r1, r2, long_symm]
  have ds : ∀ e, (dsum D E e : ℕ) = bt D (20 * s1 E e) 20 + bt D (20 * s2 E e) 20 := by
    intro e
    show pr1 D 0 20 (Nat.land (bt E (16 * e) 16) 255) + pr1 D 0 20 (Nat.shiftRight (bt E (16 * e) 16) 8) = _
    have a : Nat.land (bt E (16 * e) 16) 255 = s1 E e := by rw [land_eq _ 8 (by norm_num), bt_bt _ _ _ _ _ (by norm_num)]; rfl
    have c : Nat.shiftRight (bt E (16 * e) 16) 8 = s2 E e := by
      have l := bt_lt E (16 * e) 8
      show bt E (16 * e) 16 >>> 8 = _
      rw [Nat.shiftRight_eq_div_pow, show 16 = 8 + 8 by norm_num, bt_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, zero_add]
    rw [a, c, pr, pr]
  have es : ∑ e ∈ range 57, (ch (bt D (20 * s1 E e) 20) (lg Y F φ (s1 E e)) + ch (bt D (20 * s2 E e) 20) (lg Y F φ (s2 E e))) =
      4 * (∑ e ∈ range 57, (((dsum D E e - 1048575 : ℕ) : ℝ) - ((if lg Y F φ (s1 E e) = true then 1048575 - dsum D E e else dsum D E e - 1048575 : ℕ) : ℝ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [lgs e (mem_range.mp he)]
    have d := ds e
    generalize dsum D E e = k at *
    subst d
    generalize bt D (20 * s1 E e) 20 = u; generalize bt D (20 * s2 E e) 20 = w
    unfold ch
    cases lg Y F φ (s1 E e)
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; ring
    · rw [if_pos rfl, if_pos rfl, if_pos rfl]
      have cc : ((1048575 : ℕ) : ℝ) = 1048575 := Nat.cast_ofNat
      rcases Nat.le_total (u + w) 1048575 with k | k
      · rw [Nat.sub_eq_zero_of_le k, Nat.cast_sub k, Nat.cast_zero, Nat.cast_add, cc]; ring
      · rw [Nat.sub_eq_zero_of_le k, Nat.cast_sub k, Nat.cast_zero, Nat.cast_add, cc]; ring
  rw [es, sum_sub_distrib] at key
  have h2 : (th : ℝ) + 4000000 * (∑ e ∈ range 57, ((dsum D E e - 1048575 : ℕ) : ℝ) + (Nat.shiftRight D 3496 : ℕ)) ≤
      1000000 * ∑ i ∈ range 38, ((bt D (2280 + 32 * i) 31 : ℕ) : ℝ) + 4294967296000000 := by exact_mod_cast h2
  unfold CutOn
  suffices ((Nat.shiftRight D 3496 : ℕ) : ℝ) + ∑ e ∈ range 57, ((if lg Y F φ (s1 E e) = true then 1048575 - dsum D E e else dsum D E e - 1048575 : ℕ) : ℝ) ≤ 1073741824 by
    exact_mod_cast this
  generalize ∑ e ∈ range 57, ((dsum D E e - 1048575 : ℕ) : ℝ) = Z at *
  generalize ∑ e ∈ range 57, ((if lg Y F φ (s1 E e) = true then 1048575 - dsum D E e else dsum D E e - 1048575 : ℕ) : ℝ) = Q at *
  generalize ∑ i ∈ range 38, ((bt D (2280 + 32 * i) 31 : ℕ) : ℝ) = S at *
  generalize ∑ v ∈ range 21, ((m : ℝ) + (bt dd (32 * (v + 1)) 32 : ℕ)) = G at *
  linarith
end T21.HC1
#print axioms T21.HC1.rcut_ex
#print axioms T21.HC1.rs_of#print axioms T21.HC1.cut_row

