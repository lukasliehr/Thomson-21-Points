import T21.FaceHull

/-! # Aids for the use of the one-hull inequality

The harmonic part for one series, the order of the corners of a face, bounds of the faces from a function of three corners, and a packed
test of the vectors at an edge. -/
noncomputable section
namespace T21.Face
open Finset CaseGeometry K
open scoped RealInnerProductSpace

variable {Y : Config}

/-! ### The harmonic part -/
/-- The constant of a single series with nonnegative coefficients. -/
def e0 (H : List ℕ) : ℝ := (441 * (H.getD 0 0 : ℕ) - 21 * (K.sum H : ℕ)) / 2 ^ 26

theorem zonal_off (hy : ∀ i, ‖Y i‖ = 1) (l : ℕ) :
    (if l = 0 then 441 else 0) - 21 ≤ ∑ i, ∑ j, if i ≠ j then Zonal.P l (product Y i j) else 0 := by
  have d := sum_eq_diag_pairs (fun i j => if i ≠ j then Zonal.P l (product Y i j) else 0) fun i j => by
    simp only [prod_symm Y i j, ne_comm (a := i)]
  have e : pairs (fun i j => if i ≠ j then Zonal.P l (product Y i j) else 0) = pairs fun i j => Zonal.P l ⟪Y i, Y j⟫ := by
    unfold pairs
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases a : i < j
    · simp only [a, if_true, ne_eq, a.ne, not_false_eq_true]; rfl
    · simp only [a, if_false]
  rw [d, e]
  simp only [ne_eq, not_true_eq_false, if_false, sum_const_zero, zero_add]
  split_ifs with h
  · subst h
    simp only [P_zero, pairs_const]; norm_num
  · have := zonal_pairs hy l
    linarith

/-- One series for all pairs. -/
theorem single (hy : ∀ i, ‖Y i‖ = 1) {H : List ℕ} (h : H.length ≤ 35) :
    e0 H ≤ ∑ i, ∑ j, if i ≠ j then ser leg2 H (product Y i j) else 0 := by
  have s : (∑ i, ∑ j, if i ≠ j then ser leg2 H (product Y i j) else 0) =
      ∑ l ∈ range H.length, (H.getD l 0 : ℝ) / 2 ^ 26 * ∑ i, ∑ j, if i ≠ j then Zonal.P l (product Y i j) else 0 := by
    simp only [mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · refine sum_congr rfl fun l hl => ?_
      rw [leg2, if_pos (lt_of_lt_of_le (mem_range.mp hl) h)]
    · simp
  rw [s]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (zonal_off hy l) (by positivity))
  rw [e0, sum_eq]
  push_cast
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
  rw [sub_div, mul_sum, sum_div]
  congr 1
  · cases H with
    | nil => simp
    | cons a H =>
      rw [sum_ite_eq' (range _) 0, if_pos (by simp)]; ring
  · exact sum_congr rfl fun l _ => by ring

/-! ### Order of the corners -/
/-- Every face has an order of its corners with the third side short and the long sides first. -/
theorem pattern (h16 : S16) (h19 : S19) (hY : minimizes Y) (A : Faceted Y) {t : Finset Label} (ht : t ∈ A.tiles) :
    ∃ x y z, t = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ chord Y x y ≤ con% ∧
      ((chord Y y z ≤ con% ∧ chord Y x z ≤ con%) ∨ (con% < chord Y y z ∧ chord Y x z ≤ con%) ∨ (con% < chord Y y z ∧ con% < chord Y x z)) := by
  have cs : ∀ i j, chord Y i j = chord Y j i := fun i j => norm_sub_rev ..
  have key : ∀ x y z : Label, t = {x, y, z} → x ≠ y → x ≠ z → y ≠ z → chord Y x y ≤ con% →
      ∃ x y z, t = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ chord Y x y ≤ con% ∧
        ((chord Y y z ≤ con% ∧ chord Y x z ≤ con%) ∨ (con% < chord Y y z ∧ chord Y x z ≤ con%) ∨ (con% < chord Y y z ∧ con% < chord Y x z)) := by
    intro x y z e a b c s
    rcases le_or_gt (chord Y y z) con% with h | h <;> rcases le_or_gt (chord Y x z) con% with h' | h'
    · exact ⟨x, y, z, e, a, b, c, s, .inl ⟨h, h'⟩⟩
    · exact ⟨y, x, z, e.trans (by ext; simp; tauto), a.symm, c, b, cs x y ▸ s, .inr (.inl ⟨h', h⟩)⟩
    · exact ⟨x, y, z, e, a, b, c, s, .inr (.inl ⟨h, h'⟩)⟩
    · exact ⟨x, y, z, e, a, b, c, s, .inr (.inr ⟨h, h'⟩)⟩
  obtain ⟨x, y, z, a, b, c, rfl⟩ := card_eq_three.mp (A.tile_card ht)
  obtain ⟨n, s, hn, -, on, sup⟩ := A.tile_plane (h19 Y hY) ht
  rcases h16 Y hY n s hn sup x y z a c b.symm (on x (by simp)) (on y (by simp)) (on z (by simp)) with h | h | h
  · exact key x y z rfl a b c h.le
  · exact key y z x (by ext; simp; tauto) c a.symm b.symm h.le
  · exact key z x y (by ext; simp; tauto) b.symm c.symm a h.le

/-! ### Bounds of the faces from a function of three corners -/
/-- The bound of a face from a symmetric function of its corners. -/
def fk (k : Label → Label → Label → ℕ) : Finset Label → ℝ := fv fun x y z => bd (k x y z) / 3
theorem fk_eq {k : Label → Label → Label → ℕ} (h1 : ∀ x y z, k x y z = k x z y) (h2 : ∀ x y z, k x y z = k y x z) {x y z : Label}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : fk k {x, y, z} = bd (k x y z) := by
  unfold fk
  rw [fv_three _ (fun x y z => by rw [h1 x y z]) xy yz xz, h2 y x z, h2 z x y, h1 x z y]; ring
theorem fk_sum (A : Faceted Y) (fac : faces A.mask ⊆ A.tiles) (k : Label → Label → Label → ℕ) :
    ∑ t ∈ A.tiles, fk k t = 1 / 6 * ∑ x, ∑ y, ∑ z, if triangle A.mask x y z then bd (k x y z) else 0 := by
  unfold fk
  rw [sum_fv A fac, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-! ### Packed test at an edge -/
/-- The top bits of 61 lanes. -/
def h61 : ℕ := K.geo 18446744073709551616 61 * 9223372036854775808
/-- The sum of two vectors is at most twice the third one in every lane. -/
def edgeOK (b x x' : ℕ) : Bool := Nat.beq (Nat.land h61 (Nat.sub (Nat.add (Nat.mul 2 b) h61) (Nat.add x x'))) h61
theorem vec_of {x : ℕ} (h : xOK mX bX x = true) : VecP x := xOK_sound constP.mX constP.bX h
theorem edge_sound {b x x' : ℕ} (hb : VecP b) (hx : VecP x) (hx' : VecP x') (h : edgeOK b x x' = true) :
    ∀ i < 61, lane x i + lane x' i ≤ 2 * lane b i := by
  have e61 : h61 = pack 61 fun _ => 9223372036854775808 := by
    unfold h61; rw [geo_one, mul_comm, pack_mul]
  have h := Nat.eq_of_beq_eq_true h
  have s : Nat.sub (Nat.add (Nat.mul 2 b) h61) (Nat.add x x') = pack 61 fun i => 2 * lane b i + 9223372036854775808 - (lane x i + lane x' i) := by
    have e : Nat.add (Nat.mul 2 b) h61 = Nat.add x x' + pack 61 fun i => 2 * lane b i + 9223372036854775808 - (lane x i + lane x' i) := by
      show 2 * b + h61 = x + x' + _
      conv_lhs => rw [← pack_lane hb.1, e61, pack_mul, pack_add]
      conv_rhs => rw [← pack_lane hx.1, ← pack_lane hx'.1, pack_add, pack_add]
      refine pack_congr fun i hi => ?_
      have := hx.2 i hi; have := hx'.2 i hi
      simp only [pack_lane hx.1, pack_lane hx'.1] 
      omega
    rw [e]; exact Nat.add_sub_cancel_left ..
  rw [s, e61] at h
  intro i hi
  have := top_sound (fun i hi => by have := hb.2 i hi; omega) h i hi
  have := hx.2 i hi; have := hx'.2 i hi
  omega
/-- The lists of the side functions from a vector. -/
def vS (b : ℕ) : List ℕ := (List.range 40).map fun i => lane b (21 + i)
def vL (b : ℕ) : List ℕ := (List.range 21).map fun i => lane b i
theorem vS_get {b i : ℕ} (h : i < 40) : (vS b).getD i 0 = lane b (21 + i) := by unfold vS; simp [List.getD, h]
theorem vL_get {b i : ℕ} (h : i < 21) : (vL b).getD i 0 = lane b i := by unfold vL; simp [List.getD, h]
end T21.Face
#print axioms T21.Face.single
#print axioms T21.Face.pattern
#print axioms T21.Face.fk_sum
#print axioms T21.Face.edge_sound
