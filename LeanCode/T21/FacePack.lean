import T21.FaceLane
import T21.FaceKernel4

/-! # Arithmetic of packed matrices with 40 lanes per row -/
namespace T21.Face
open K

/-- A matrix with `n` columns, packed by rows. -/
def mat (m n : ℕ) (V : ℕ → ℕ → ℕ) : ℕ := pack (m * n) fun t => V (t / n) (t % n)

theorem mat_add (m n : ℕ) (V W : ℕ → ℕ → ℕ) : mat m n V + mat m n W = mat m n fun j k => V j k + W j k := pack_add ..
theorem mat_mul (m n c : ℕ) (V : ℕ → ℕ → ℕ) : c * mat m n V = mat m n fun j k => c * V j k := pack_mul ..
theorem mat_congr {m n : ℕ} {V W : ℕ → ℕ → ℕ} (h : ∀ j < m, ∀ k < n, V j k = W j k) : mat m n V = mat m n W := by
  refine pack_congr fun t ht => ?_
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  exact h _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)) _ (Nat.mod_lt _ hn)
theorem mat_append (a b n : ℕ) (V : ℕ → ℕ → ℕ) :
    mat (a + b) n V = mat a n V + 18446744073709551616 ^ (a * n) * mat b n fun j => V (a + j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mat, pack]
  unfold mat
  rw [show (a + b) * n = a * n + b * n by ring, pack_append]
  congr 2
  refine pack_congr fun t _ => ?_
  have e1 : (a * n + t) / n = a + t / n := by rw [Nat.mul_comm, Nat.mul_add_div hn]
  have e2 : (a * n + t) % n = t % n := by rw [Nat.mul_comm, Nat.mul_add_mod]
  simp only [e1, e2]
theorem mat_one (n : ℕ) (V : ℕ → ℕ → ℕ) : mat 1 n V = pack n (V 0) := by
  unfold mat; rw [one_mul]
  exact pack_congr fun t ht => by simp only [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
theorem mat_succ (m n : ℕ) (V : ℕ → ℕ → ℕ) :
    mat (m + 1) n V = pack n (V 0) + 18446744073709551616 ^ n * mat m n fun j => V (j + 1) := by
  rw [Nat.add_comm m 1, mat_append, mat_one, one_mul]
  congr 2; refine mat_congr fun j _ k _ => by rw [Nat.add_comm]
theorem mat_lane {m n : ℕ} {V : ℕ → ℕ → ℕ} (h : ∀ j < m, ∀ k < n, V j k < 18446744073709551616) {j k : ℕ} (hj : j < m) (hk : k < n) :
    lane (mat m n V) (n * j + k) = V j k := by
  have hn : 0 < n := by omega
  have ht : n * j + k < m * n := by nlinarith
  have e1 : (n * j + k) / n = j := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hk, add_zero]
  have e2 : (n * j + k) % n = k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  unfold mat
  rw [lane_pack (f := fun t => V (t / n) (t % n)) (fun t ht => ?_) ht]
  · simp only [e1, e2]
  · exact h _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)) _ (Nat.mod_lt _ hn)
/-- Every number is a matrix. -/
theorem mat_lanes {m n x : ℕ} (h : x < 18446744073709551616 ^ (m * n)) : x = mat m n fun j k => lane x (n * j + k) := by
  conv_lhs => rw [← pack_lane h]
  exact pack_congr fun t _ => by simp only [Nat.div_add_mod]

/-! ### Constants -/
theorem geo_one (n : ℕ) : geo 18446744073709551616 n = pack n fun _ => 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [geo]; show Nat.succ (_ * _) = _; rw [ih]; simp only [pack]; omega
theorem geo_mul (m n : ℕ) (v : ℕ → ℕ) : geo (18446744073709551616 ^ n) m * pack n v = mat m n fun _ => v := by
  induction m with
  | zero => simp [geo, mat, pack]
  | succ m ih =>
    rw [mat_succ, ← ih, geo]; show Nat.succ (_ * _) * _ = _
    rw [Nat.succ_mul]; ring
theorem geo_sum (w n : ℕ) : geo w n = ∑ i ∈ Finset.range n, w ^ i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ', geo]; show Nat.succ (w * _) = _
    rw [ih, Finset.mul_sum]; simp only [pow_succ', pow_zero]; rfl
theorem pack_sum (n : ℕ) (f : ℕ → ℕ) : pack n f = ∑ i ∈ Finset.range n, f i * 18446744073709551616 ^ i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ', pack, ih, Finset.mul_sum, Nat.add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    · simp

/-! ### Bitwise and -/
theorem land_pack {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 18446744073709551616) (hg : ∀ i < n, g i < 18446744073709551616) :
    pack n f &&& pack n g = pack n fun i => f i &&& g i := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    have f0 := hf 0 (by omega)
    have g0 := hg 0 (by omega)
    have ih := ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))
    simp only [pack]
    rw [← ih]
    generalize pack n (fun i => f (i+1)) = x
    generalize pack n (fun i => g (i+1)) = y
    have e := Nat.mod_add_div ((f 0 + 18446744073709551616 * x) &&& (g 0 + 18446744073709551616 * y)) (2 ^ 64)
    rw [Nat.and_mod_two_pow, Nat.and_div_two_pow] at e
    norm_num [Nat.add_mul_mod_self_left, Nat.add_mul_div_left] at e
    rw [Nat.mod_eq_of_lt f0, Nat.mod_eq_of_lt g0, Nat.div_eq_of_lt f0, Nat.div_eq_of_lt g0, zero_add, zero_add] at e
    exact e.symm
theorem and_all {x : ℕ} (h : x < 18446744073709551616) : x &&& 18446744073709551615 = x := by
  have := Nat.and_two_pow_sub_one_eq_mod x 64
  norm_num at this
  rw [this, Nat.mod_eq_of_lt h]
theorem lt_of_and {x b : ℕ} (hb : b ≤ 64) (h : x < 18446744073709551616) (e : x &&& (18446744073709551616 - 2 ^ b) = 0) : x < 2 ^ b := by
  have d := congrArg (· / 2 ^ b) e
  simp only [Nat.and_div_two_pow, Nat.zero_div] at d
  have q : (18446744073709551616 - 2 ^ b) / 2 ^ b = 2 ^ (64 - b) - 1 := by
    have : 18446744073709551616 = 2 ^ (64 - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hb]; norm_num
    rw [this, ← Nat.sub_one_mul, Nat.mul_div_cancel _ (by positivity)]
  rw [q, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt] at d
  · exact (Nat.div_eq_zero_iff_lt (by positivity)).mp d
  · refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' hb]; norm_num; exact h
/-- The mask with the bits from `b` on. -/
theorem small_of_land {n x b : ℕ} (hb : b ≤ 64) (hx : x < 18446744073709551616 ^ n)
    (h : Nat.land x ((18446744073709551616 - 2 ^ b) * geo 18446744073709551616 n) = 0) : ∀ i < n, lane x i < 2 ^ b := by
  have h : x &&& ((18446744073709551616 - 2 ^ b) * geo 18446744073709551616 n) = 0 := h
  have p : 0 < 2 ^ b := by positivity
  rw [geo_one, pack_mul, ← pack_lane hx, land_pack (fun i _ => lane_lt ..) (fun i _ => by omega)] at h
  intro i hi
  have := lane_pack (n := n) (f := fun i => lane x i &&& (18446744073709551616 - 2 ^ b) * 1)
    (fun i _ => lt_of_le_of_lt Nat.and_le_left (lane_lt ..)) hi
  rw [h, lane_eq, Nat.zero_div, Nat.zero_mod, mul_one] at this
  exact lt_of_and hb (lane_lt ..) this.symm

/-! ### Spreading a vector -/
/-- lane `t` of the product: pairs `(a, j)` with `39 a + j = t` -/
theorem spread_mul {m : ℕ} (v : ℕ → ℕ) (hm : m ≤ 40) : pack m v * geo (18446744073709551616 ^ 39) m =
    pack (m * 40) fun t => ∑ a ∈ Finset.range m, ∑ j ∈ Finset.range m, if 39 * a + j = t then v j else 0 := by
  have R : (pack (m * 40) fun t => ∑ a ∈ Finset.range m, ∑ j ∈ Finset.range m, if 39 * a + j = t then v j else 0) =
      ∑ a ∈ Finset.range m, ∑ j ∈ Finset.range m, v j * 18446744073709551616 ^ (39 * a + j) := by
    rw [pack_sum]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at ha hj
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  rw [R, pack_sum, geo_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, pow_add]; ring
theorem pack_first (n a : ℕ) : pack (n + 1) (fun k => if k = 0 then a else 0) = a := by
  have z : ∀ n, pack n (fun _ => 0) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pack]; rw [ih]
  simp only [pack]
  rw [if_pos trivial]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  rw [z, mul_zero, add_zero]
theorem spread {m : ℕ} (hm : m ≤ 40) {v : ℕ → ℕ} (hv : ∀ j < m, v j < 288230376151711744) :
    Nat.land (pack m v * geo (18446744073709551616 ^ 39) m) (18446744073709551615 * geo (18446744073709551616 ^ 40) m)
      = mat m 40 fun j k => if k = 0 then v j else 0 := by
  have mask : 18446744073709551615 * geo (18446744073709551616 ^ 40) m = mat m 40 fun _ k => if k = 0 then 18446744073709551615 else 0 := by
    have o : (1 : ℕ) = pack 40 fun k => if k = 0 then 1 else 0 := (pack_first 39 1).symm
    have := geo_mul m 40 fun k => if k = 0 then 1 else 0
    rw [← o, mul_one] at this
    rw [this, mat_mul]; exact mat_congr fun j _ k _ => by split <;> simp
  rw [spread_mul v hm, mask]
  show (_ : ℕ) &&& (_ : ℕ) = _
  unfold mat
  rw [land_pack (fun t _ => ?_) (fun t _ => by dsimp only; split <;> norm_num)]
  · refine pack_congr fun t ht => ?_
    dsimp only
    split
    · rename_i h0
      have e : (∑ a ∈ Finset.range m, ∑ j ∈ Finset.range m, if 39 * a + j = t then v j else 0) = v (t / 40) := by
        have tm : t / 40 < m := Nat.div_lt_of_lt_mul (by omega)
        rw [Finset.sum_eq_single (t / 40), Finset.sum_eq_single (t / 40), if_pos (by omega)]
        · intro j hj hne; rw [if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_range.mpr tm) h
        · intro a ha hne
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at ha hj
          rw [if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_range.mpr tm) h
      rw [e, and_all (lt_trans (hv _ (Nat.div_lt_of_lt_mul (by omega))) (by norm_num))]
    · simp
  · calc (∑ a ∈ Finset.range m, ∑ j ∈ Finset.range m, if 39 * a + j = t then v j else 0)
        ≤ ∑ _a ∈ Finset.range m, 288230376151711744 := Finset.sum_le_sum fun a _ => by
          by_cases h : t - 39 * a < m ∧ 39 * a ≤ t
          · rw [Finset.sum_eq_single (t - 39 * a)]
            · split
              · exact (hv _ h.1).le
              · norm_num
            · intro j _ hne; rw [if_neg (by omega)]
            · intro h'; exact absurd (Finset.mem_range.mpr h.1) h'
          · refine (Finset.sum_eq_zero fun j hj => ?_).le.trans (by norm_num)
            rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
      _ = m * 288230376151711744 := by simp
      _ < 18446744073709551616 := by omega
theorem fill (m : ℕ) (v : ℕ → ℕ) : mat m 40 (fun j k => if k = 0 then v j else 0) * geo 18446744073709551616 40 = mat m 40 fun j _ => v j := by
  induction m generalizing v with
  | zero => simp [mat, pack]
  | succ m ih =>
    rw [mat_succ, mat_succ, ← ih fun j => v (j+1), add_mul, mul_assoc]
    have o : pack 40 (fun k => if k = 0 then v 0 else 0) * geo 18446744073709551616 40 = pack 40 fun _ => v 0 := by
      rw [pack_first 39 (v 0), geo_one, pack_mul]; simp only [mul_one]
    rw [o]

/-- The constants for `m` rows. -/
structure CnP (c : Cn) (m : ℕ) : Prop where
  r : c.r = geo 18446744073709551616 40
  R : c.R = geo (18446744073709551616 ^ 39) m
  M : c.M = 18446744073709551615 * geo (18446744073709551616 ^ 40) m
  s : c.s = geo (18446744073709551616 ^ 40) m
  rp : c.rp = mat m 40 fun _ _ => 1

theorem EE_eq {c : Cn} {m : ℕ} (h : CnP c m) (hm : m ≤ 40) {y z k : ℕ} (hy : y < 18446744073709551616 ^ m) (hz : z < 18446744073709551616 ^ 40)
    (by' : ∀ j < m, lane y j < 288230376151711744) : EE c y z k = mat m 40 fun j i => lane y j + (lane z i + k) := by
  show Nat.land (y * c.R) c.M * c.r + (c.s * z + c.rp * k) = _
  rw [h.r, h.R, h.M, h.s, h.rp]
  conv_lhs => rw [← pack_lane hy, ← pack_lane hz]
  rw [spread hm by', fill, geo_mul, mul_comm _ k, mat_mul, mat_add, mat_add]
  exact mat_congr fun j _ i _ => by rw [mul_one]
end T21.Face
#print axioms T21.Face.mat_lanes
#print axioms T21.Face.small_of_land
#print axioms T21.Face.spread
#print axioms T21.Face.EE_eq
