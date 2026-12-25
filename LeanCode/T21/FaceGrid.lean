import T21.FaceCredit

/-! # From the tests of the node tables to the angles on all cells -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

theorem allL_get {α : Type} {f : ℕ → α → Bool} {l : List α} {s : ℕ} (h : allL f s l = true) {j : ℕ} (hj : j < l.length) (d : α) :
    f (s + j) (l.getD j d) = true := by
  induction l generalizing s j with
  | nil => simp at hj
  | cons a l ih =>
    simp only [allL, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih h.2 (j := j) (by simpa using hj)
      rw [Nat.succ_add] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 j, Nat.succ_eq_add_one] using this

def nd (L : List Nd) (i : ℕ) : Nd := L.getD i ⟨0, 0, 0, 0, 0⟩
def pt (L : List Nd) (i : ℕ) : ℝ := (nd L i).x / 16384
def wd (L : List Nd) (i : ℕ) : ℝ := pt L (i+1) - pt L i

structure Axis (L : List Nd) : Prop where
  nice : ∀ i < L.length, (nd L i).l ≤ (nd L i).x ∧ (nd L i).x ≤ (nd L i).h ∧ (nd L i).h < 16384
  step : ∀ i, i + 1 < L.length → (nd L i).h = (nd L (i+1)).x ∧ (nd L (i+1)).l = (nd L i).x ∧ (nd L i).x < (nd L (i+1)).x ∧
    (nd L (i+1)).x - (nd L i).x ≤ (nd L i).w ∧ (nd L (i+1)).x - (nd L i).x ≤ (nd L (i+1)).w

theorem axis_of {L : List Nd} (h : axisOK L = true) : Axis L := by
  induction L with
  | nil => exact ⟨fun i h => absurd h (by simp), fun i h => absurd h (by simp)⟩
  | cons a l ih =>
    rw [axisOK.eq_def] at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have I := ih h3
    simp only [Bool.and_eq_true] at h1
    have n0 : a.l ≤ a.x ∧ a.x ≤ a.h ∧ a.h < 16384 :=
      ⟨Nat.le_of_ble_eq_true h1.2.1, Nat.le_of_ble_eq_true h1.2.2.1, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1.2.2.2)⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simpa [nd] using n0
      | succ i => simpa [nd] using I.nice i (by simpa using hi)
    · cases i with
      | succ i => simpa [nd] using I.step i (by simpa using hi)
      | zero =>
        cases l with
        | nil => simp at hi
        | cons b l =>
          simp only [Bool.and_eq_true] at h2
          obtain ⟨e1, e2, e3, e4, e5⟩ := h2
          have e1 := Nat.eq_of_beq_eq_true e1
          have e2 := Nat.eq_of_beq_eq_true e2
          have e3 := Nat.le_of_ble_eq_true e3
          have e4 := Nat.le_of_ble_eq_true e4
          have e5 := Nat.le_of_ble_eq_true e5
          simp only [nd, List.getD_cons_zero, List.getD_cons_succ, zero_add]
          exact ⟨e1, e2, e3, e4, e5⟩

def iv (L : List Nd) (i : ℕ) : Iv := ⟨(nd L i).x, (nd L (i+1)).x, mx (nd L i).e (nd L (i+1)).e⟩
theorem ivs_get {L : List Nd} {i : ℕ} (h : i + 1 < L.length) : i < (ivs L).length ∧ (ivs L).getD i ⟨0, 0, 0⟩ = iv L i := by
  induction L generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases i with
      | zero => simp [ivs, iv, nd]
      | succ i =>
        have := ih (i := i) (by simpa using h)
        simp only [ivs, List.length_cons, List.getD_cons_succ] at this ⊢
        exact ⟨by omega, by rw [this.2]; simp [iv, nd]⟩

section cells
variable {L : List Nd} (A : Axis L) {i : ℕ} (hi : i + 1 < L.length)
include A hi
theorem pt_lt : pt L i < pt L (i+1) := by
  have : ((nd L i).x : ℝ) < (nd L (i+1)).x := by exact_mod_cast (A.step i hi).2.2.1
  exact div_lt_div_of_pos_right this (by norm_num)
omit A hi in
theorem Ic_iv : Ic (iv L i) = Set.Icc (pt L i) (pt L (i+1)) := rfl
/-- The cell lies in the double cell of each of its corners. -/
theorem cell_sub {a : ℕ} (ha : a = i ∨ a = i + 1) : (nd L a).l / 16384 ≤ pt L i ∧ pt L (i+1) ≤ (nd L a).h / 16384 := by
  have s := A.step i hi
  rcases ha with rfl | rfl
  · have := (A.nice a (by omega)).1
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num), by rw [s.1]; rfl⟩
  · have := (A.nice (i+1) hi).2.1
    exact ⟨by rw [s.2.1]; rfl, div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)⟩
theorem cell_mem {a : ℕ} (ha : a = i ∨ a = i + 1) {t : ℝ} (ht : t ∈ Set.Icc (pt L i) (pt L (i+1))) : t ∈ Dc (nd L a) :=
  have s := cell_sub A hi ha
  ⟨s.1.trans ht.1, ht.2.trans s.2⟩
theorem cell_wd {a : ℕ} (ha : a = i ∨ a = i + 1) : (pt L (i+1) - pt L i) ^ 2 / 8 ≤ ((nd L a).w / 16384 : ℝ) ^ 2 / 8 := by
  have s := A.step i hi
  have w : (nd L (i+1)).x - (nd L i).x ≤ (nd L a).w := by rcases ha with rfl | rfl; exacts [s.2.2.2.1, s.2.2.2.2]
  have w' : (((nd L (i+1)).x - (nd L i).x : ℕ) : ℝ) ≤ (nd L a).w := by exact_mod_cast w
  rw [Nat.cast_sub s.2.2.1.le] at w'
  have p := pt_lt A hi
  have : pt L (i+1) - pt L i ≤ (nd L a).w / 16384 := by
    unfold pt; rw [← sub_div]; exact div_le_div_of_nonneg_right w' (by norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) this 2) (by norm_num)
end cells

/-- A lowered node value: constants for the three directions on the double cell. -/
def Low (f : ℝ → ℝ → ℝ → ℝ) (a b c : Nd) (v : ℝ) : Prop := ∃ A B C : ℝ, (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C) ∧
  (∀ y ∈ Dc b, ∀ z ∈ Dc c, Pays (fun x => f x y z) a A) ∧ (∀ x ∈ Dc a, ∀ z ∈ Dc c, Pays (fun y => f x y z) b B) ∧
  (∀ x ∈ Dc a, ∀ y ∈ Dc b, Pays (fun z => f x y z) c C) ∧
  v ≤ f (a.x / 16384) (b.x / 16384) (c.x / 16384) - A * ((a.w / 16384 : ℝ) ^ 2 / 8) - B * ((b.w / 16384 : ℝ) ^ 2 / 8)
    - C * ((c.w / 16384 : ℝ) ^ 2 / 8)

theorem Low.swap {f : ℝ → ℝ → ℝ → ℝ} {a b c : Nd} {v : ℝ} (h : Low f a b c v) : Low (fun y x z => f x y z) b a c v := by
  obtain ⟨A, B, C, h0, h1, h2, h3, h4⟩ := h
  exact ⟨B, A, C, ⟨h0.2.1, h0.1, h0.2.2⟩, h2, h1, fun x hx y hy => h3 y hy x hx, by linarith⟩
theorem Low.rot {f : ℝ → ℝ → ℝ → ℝ} {a b c : Nd} {v : ℝ} (h : Low f c a b v) : Low (fun x y z => f z x y) a b c v := by
  obtain ⟨A, B, C, h0, h1, h2, h3, h4⟩ := h
  exact ⟨B, C, A, ⟨h0.2.1, h0.2.2, h0.1⟩, fun y hy z hz => h2 z hz y hy, fun x hx z hz => h3 z hz x hx, h1, by linarith⟩

/-- A record for the node `a` as a corner of the cell `i`: the cell lies between the two neighbours in the record. -/
structure Cut (L : List Nd) (i a : ℕ) (r : Nd) : Prop where
  ex : r.x = (nd L a).x
  ee : r.e = (nd L a).e
  nice : r.l ≤ r.x ∧ r.x ≤ r.h ∧ r.h < 16384
  lo : r.l ≤ (nd L i).x
  hi : (nd L (i+1)).x ≤ r.h
  wd : (nd L (i+1)).x - (nd L i).x ≤ r.w

section cut
variable {L : List Nd} (AX : Axis L) {i : ℕ} (hi : i + 1 < L.length)
include AX hi
theorem Cut.self {a : ℕ} (ha : a = i ∨ a = i + 1) : Cut L i a (nd L a) := by
  have s := AX.step i hi
  have n0 := AX.nice i (by omega)
  have n1 := AX.nice (i+1) hi
  rcases ha with rfl | rfl
  · exact ⟨rfl, rfl, n0, n0.1, s.1.ge, s.2.2.2.1⟩
  · exact ⟨rfl, rfl, n1, s.2.1.le, n1.2.1, s.2.2.2.2⟩
theorem Cut.low : Cut L i i (cutL (nd L i)) := by
  have s := AX.step i hi
  have n0 := AX.nice i (by omega)
  exact ⟨rfl, rfl, ⟨le_rfl, n0.2⟩, le_rfl, s.1.ge, by show _ ≤ (nd L i).h - (nd L i).x; rw [s.1]⟩
theorem Cut.high : Cut L i (i+1) (cutH (nd L (i+1))) := by
  have s := AX.step i hi
  have n1 := AX.nice (i+1) hi
  exact ⟨rfl, rfl, ⟨n1.1, le_rfl, lt_of_le_of_lt n1.2.1 n1.2.2⟩, s.2.1.le, le_rfl, by show _ ≤ (nd L (i+1)).x - (nd L (i+1)).l; rw [s.2.1]⟩
omit AX hi in
theorem Cut.sub {a : ℕ} {r : Nd} (c : Cut L i a r) : r.l / 16384 ≤ pt L i ∧ pt L (i+1) ≤ r.h / 16384 :=
  ⟨div_le_div_of_nonneg_right (by exact_mod_cast c.lo) (by norm_num), div_le_div_of_nonneg_right (by exact_mod_cast c.hi) (by norm_num)⟩
omit AX hi in
theorem Cut.mem {a : ℕ} {r : Nd} (c : Cut L i a r) {t : ℝ} (ht : t ∈ Set.Icc (pt L i) (pt L (i+1))) : t ∈ Dc r :=
  ⟨c.sub.1.trans ht.1, ht.2.trans c.sub.2⟩
omit AX hi in
theorem Cut.point {a : ℕ} {r : Nd} (c : Cut L i a r) : (r.x : ℝ) / 16384 = pt L a := by rw [c.ex]; rfl
theorem Cut.width {a : ℕ} {r : Nd} (c : Cut L i a r) : (pt L (i+1) - pt L i) ^ 2 / 8 ≤ (r.w / 16384 : ℝ) ^ 2 / 8 := by
  have s := AX.step i hi
  have w' : (((nd L (i+1)).x - (nd L i).x : ℕ) : ℝ) ≤ r.w := by exact_mod_cast c.wd
  rw [Nat.cast_sub s.2.2.1.le] at w'
  have p := pt_lt AX hi
  have : pt L (i+1) - pt L i ≤ r.w / 16384 := by
    unfold pt; rw [← sub_div]; exact div_le_div_of_nonneg_right w' (by norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) this 2) (by norm_num)
end cut

/-- Lowered values at the corners of a cell; every corner has its own records. -/
theorem Low.cells {f : ℝ → ℝ → ℝ → ℝ} {L1 L2 L3 : List Nd} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {v : ℕ → ℕ → ℕ → ℝ}
    (h : Corners i j k fun a b c => ∃ r1 r2 r3, Cut L1 i a r1 ∧ Cut L2 j b r2 ∧ Cut L3 k c r3 ∧ Low f r1 r2 r3 (v a b c)) {x y z : ℝ}
    (hx : x ∈ Set.Icc (pt L1 i) (pt L1 (i+1))) (hy : y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)))
    (hz : z ∈ Set.Icc (pt L3 k) (pt L3 (k+1))) :
    lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z) v i j k ≤ f x y z := by
  classical
  let P (a b c : ℕ) (t : ℝ × ℝ × ℝ) : Prop := (0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2) ∧
    (∀ y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)), ∀ z ∈ Set.Icc (pt L3 k) (pt L3 (k+1)), Curved (fun x => f x y z) (pt L1 i) (pt L1 (i+1)) t.1) ∧
    (∀ x ∈ Set.Icc (pt L1 i) (pt L1 (i+1)), ∀ z ∈ Set.Icc (pt L3 k) (pt L3 (k+1)), Curved (fun y => f x y z) (pt L2 j) (pt L2 (j+1)) t.2.1) ∧
    (∀ x ∈ Set.Icc (pt L1 i) (pt L1 (i+1)), ∀ y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)), Curved (fun z => f x y z) (pt L3 k) (pt L3 (k+1)) t.2.2) ∧
    v a b c ≤ f (pt L1 a) (pt L2 b) (pt L3 c) - t.1 * ((pt L1 (i+1) - pt L1 i) ^ 2 / 8)
      - t.2.1 * ((pt L2 (j+1) - pt L2 j) ^ 2 / 8) - t.2.2 * ((pt L3 (k+1) - pt L3 k) ^ 2 / 8)
  have ex : ∀ a b c, ∃ t : ℝ × ℝ × ℝ, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) → (c = k ∨ c = k + 1) → P a b c t := by
    intro a b c
    by_cases ha : a = i ∨ a = i + 1
    · by_cases hb : b = j ∨ b = j + 1
      · by_cases hc : c = k ∨ c = k + 1
        · obtain ⟨r1, r2, r3, c1, c2, c3, A, B, C, h0, h1, h2, h3, h4⟩ := h a b c ha hb hc
          refine ⟨(A, B, C), fun _ _ _ => ⟨h0, fun y hy z hz => h1 y (c2.mem hy) z (c3.mem hz) _ _ (pt_lt A1 hi) c1.sub.1 c1.sub.2,
            fun x hx z hz => h2 x (c1.mem hx) z (c3.mem hz) _ _ (pt_lt A2 hj) c2.sub.1 c2.sub.2,
            fun x hx y hy => h3 x (c1.mem hx) y (c2.mem hy) _ _ (pt_lt A3 hk) c3.sub.1 c3.sub.2, ?_⟩⟩
          have q1 := mul_le_mul_of_nonneg_left (c1.width A1 hi) h0.1
          have q2 := mul_le_mul_of_nonneg_left (c2.width A2 hj) h0.2.1
          have q3 := mul_le_mul_of_nonneg_left (c3.width A3 hk) h0.2.2
          rw [c1.point, c2.point, c3.point] at h4
          simp only
          linarith
        · exact ⟨0, fun _ _ h => absurd h hc⟩
      · exact ⟨0, fun _ h => absurd h hb⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose t ht using ex
  exact lowered3 (f := f) (A := fun a b c => (t a b c).1) (B := fun a b c => (t a b c).2.1) (C := fun a b c => (t a b c).2.2)
    hx hy hz (pt_lt A1 hi) (pt_lt A2 hj) (pt_lt A3 hk)
    (fun a b c ha hb hc => (ht a b c ha hb hc).2.1) (fun a b c ha hb hc => (ht a b c ha hb hc).2.2.1)
    (fun a b c ha hb hc => (ht a b c ha hb hc).2.2.2.1) (fun a b c ha hb hc => (ht a b c ha hb hc).1)
    fun a b c ha hb hc => (ht a b c ha hb hc).2.2.2.2

theorem Low.cell {f : ℝ → ℝ → ℝ → ℝ} {L1 L2 L3 : List Nd} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {v : ℕ → ℕ → ℕ → ℝ}
    (h : Corners i j k fun a b c => Low f (nd L1 a) (nd L2 b) (nd L3 c) (v a b c)) {x y z : ℝ}
    (hx : x ∈ Set.Icc (pt L1 i) (pt L1 (i+1))) (hy : y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)))
    (hz : z ∈ Set.Icc (pt L3 k) (pt L3 (k+1))) :
    lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z) v i j k ≤ f x y z :=
  Low.cells A1 A2 A3 hi hj hk (fun a b c ha hb hc => ⟨_, _, _, Cut.self A1 hi ha, Cut.self A2 hj hb, Cut.self A3 hk hc, h a b c ha hb hc⟩) hx hy hz

/-- One angle at one node. -/
theorem one_sound {z x y : Nd} {d V : ℕ} (hd : 1 ≤ d) (nz : z.l ≤ z.x ∧ z.x ≤ z.h ∧ z.h < 16384)
    (nx : x.l ≤ x.x ∧ x.x ≤ x.h ∧ x.h < 16384) (ny : y.l ≤ y.x ∧ y.x ≤ y.h ∧ y.h < 16384)
    (hD : ∀ a ∈ Dc z, ∀ b ∈ Dc x, ∀ c ∈ Dc y, ((d : ℝ) / 16384 ^ 2) ^ 2 ≤ Δ a b c)
    (h : angOK z.x x.x y.x (top z x y d (d * (d * d)) V) = true) : Low (fun a b c => angle a b c) z x y (V / 2 ^ 30) := by
  obtain ⟨A, a0, a1, a2⟩ := own_sound hd nx.2.2 ny.2.2 hD
  obtain ⟨B, b0, b1, b2⟩ := off_sound hd nz.2.2 nx.2.2 ny.2.2 hD
  obtain ⟨C, c0, c1, c2⟩ := off_sound (z := z) (x := y) (y := x) hd nz.2.2 ny.2.2 nx.2.2
    (fun a ha b hb c hc => by have := hD a ha c hc b hb; rwa [Δ_swap] at this)
  have v := ang_sound (by omega) (by omega) h
  refine ⟨A, B, C, ⟨a0, b0, c0⟩, a2, b2, fun a ha b hb => ?_, ?_⟩
  · have := c2 a ha b hb
    simp only [angle_swap] at this; exact this
  · simp only [top, Nat.add_eq] at v
    generalize own z x y (d * (d * d)) = o1 at *
    generalize off z x y d (d * (d * d)) = o2 at *
    generalize off z y x d (d * (d * d)) = o3 at *
    push_cast at v
    rw [add_div, add_div, add_div] at v
    linarith

/-- What the test of a node proves. -/
theorem node_sound {a b c : Nd} {d V1 V2 V3 A : ℕ} (na : a.l ≤ a.x ∧ a.x ≤ a.h ∧ a.h < 16384)
    (nb : b.l ≤ b.x ∧ b.x ≤ b.h ∧ b.h < 16384) (nc : c.l ≤ c.x ∧ c.x ≤ c.h ∧ c.h < 16384)
    (h : nodeOK a b c d V1 V2 V3 A = true) :
    (∀ x ∈ Dc a, ∀ y ∈ Dc b, ∀ z ∈ Dc c, 0 < Δ x y z) ∧
    Low (fun x y z => angle x y z) a b c (V1 / 2 ^ 30) ∧ Low (fun x y z => angle y x z) a b c (V2 / 2 ^ 30) ∧
    Low (fun x y z => angle z x y) a b c (V3 / 2 ^ 30) ∧
    (A : ℝ) / 2 ^ 30 ≤ asum (a.x / 16384) (b.x / 16384) (c.x / 16384) + (a.e + b.e + c.e) / 2 ^ 30 := by
  simp only [nodeOK, Bool.and_eq_true, Nat.mul_eq] at h
  obtain ⟨hd, hD, t1, t2, t3, hA⟩ := h
  have hd := Nat.le_of_ble_eq_true hd
  have D := fun x hx y hy z hz => dlow_sound (a := a) (b := b) (c := c) hd nb.2.2 nc.2.2 (Nat.le_of_ble_eq_true hD) (z := x) hx (x := y) hy (y := z) hz
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun x hx y hy z hz => lt_of_lt_of_le (by positivity) (D x hx y hy z hz), one_sound hd na nb nc D t1,
    (one_sound hd nb na nc (fun x hx y hy z hz => ?_) t2).swap, (one_sound hd nc na nb (fun x hx y hy z hz => ?_) t3).rot, ?_⟩
  · have := D y hy x hx z hz
    have s : Δ y x z = Δ x y z := by unfold Δ; ring
    rwa [s] at this
  · have := D y hy z hz x hx
    have s : Δ y z x = Δ x y z := by unfold Δ; ring
    rwa [s] at this
  · have v1 := ang_sound (by omega) (by omega) t1
    have v2 := ang_sound (by omega) (by omega) t2
    have v3 := ang_sound (by omega) (by omega) t3
    generalize top a b c d (d * (d * d)) V1 = T1 at *
    generalize top b a c d (d * (d * d)) V2 = T2 at *
    generalize top c a b d (d * (d * d)) V3 = T3 at *
    have hA : (A : ℝ) ≤ T1 + (T2 + T3) + (a.e + (b.e + c.e)) := by exact_mod_cast Nat.le_of_ble_eq_true hA
    have := div_le_div_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 2 ^ 30)
    refine this.trans ?_
    unfold asum
    have e : ((T1 : ℝ) + (T2 + T3) + (a.e + (b.e + c.e))) / 2 ^ 30 = T1 / 2 ^ 30 + T2 / 2 ^ 30 + T3 / 2 ^ 30 + (a.e + b.e + c.e) / 2 ^ 30 := by ring
    rw [e]; linarith
end T21.Face
#print axioms T21.Face.node_sound
#print axioms T21.Face.Low.cells
#print axioms T21.Face.ivs_get
