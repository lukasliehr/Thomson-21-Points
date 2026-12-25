import T21.ClassLamP
import T21.ClassLamQ
import T21.ClassLamG
import T21.ClassLamF
import T21.OneE0
import T21.ClassLamT0
import T21.ClassLamT1
import T21.ClassLamT2
import T21.ClassLamT3
import T21.ClassLamT4
import T21.ClassLamT5
import T21.ClassLamT6
import T21.ClassLamT7

/-! # The class test is sound -/
namespace T21.Ref.Lam
open T21.Face T21.Face.K T21.One T21.One.K T21.Ref.Cell

/-! ### The table -/
theorem lane_bit (T i b : ℕ) : (lane T i).testBit b = (decide (b < 64) && T.testBit (64 * i + b)) := by
  show ((T >>> (64 * i)) % 2 ^ 64).testBit b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem sl_lane_ (T x y : ℕ) {k m : ℕ} (hy : y = 64 * x) (hk : 64 * k + 64 ≤ m) : lane (Nat.mod (Nat.shiftRight T y) (Nat.pow 2 m)) k = lane T (x + k) := by
  subst hy
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [lane_bit, lane_bit]
  by_cases hb : b < 64
  · simp only [hb, decide_true, Bool.true_and]
    show ((T >>> (64 * x)) % 2 ^ m).testBit (64 * k + b) = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (show 64 * k + b < m by omega), Bool.true_and]
    congr 1; ring
  · simp [hb]
theorem sl_lane (T j : ℕ) {k : ℕ} (hk : k < 1024) : lane (Nat.mod (Nat.shiftRight T (Nat.mul 65536 j)) (Nat.pow 2 65536)) k = lane T (1024 * j + k) :=
  sl_lane_ T (1024 * j) (Nat.mul 65536 j) (show 65536 * j = 64 * (1024 * j) by ring) (by omega)
/-- the cell `(j, k)` of the table passes its test -/
def Cel (V : TV) (j k : ℕ) : Prop :=
  celK j k (lane V.v0 (1024 * j + k)) (lane V.v1 (1024 * j + k)) (lane V.v2 (1024 * j + k)) (lane V.v3 (1024 * j + k)) (lane V.v4 (1024 * j + k)) (lane V.v5 (1024 * j + k))
    (lane V.v6 (1024 * j + k)) (lane V.v7 (1024 * j + k)) (lane V.v8 (1024 * j + k)) (lane V.v9 (1024 * j + k)) (lane V.v10 (1024 * j + k)) (lane V.v11 (1024 * j + k))
    (lane V.v12 (1024 * j + k)) (lane V.v13 (1024 * j + k)) = true
theorem sli_eq (T j : ℕ) (f : ℕ → Bool) : sli T j f = f (Nat.mod (Nat.shiftRight T (Nat.mul 65536 j)) (Nat.pow 2 65536)) := by
  rw [sli]; exact force_eq _ _
theorem sl_open {V : TV} {j P : ℕ} (hP : P = Nat.pow 2 65536) (h : slK V j = true) : allN (fun k => celK j k
    (lane (Nat.mod (Nat.shiftRight V.v0 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v1 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v2 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v3 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v4 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v5 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v6 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v7 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v8 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v9 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v10 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v11 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v12 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v13 (Nat.mul 65536 j)) P) k)
    ) 1024 = true := by
  rw [hP]
  rw [slK, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq, sli_eq] at h
  exact h
theorem cel_aux {V : TV} {j P n k : ℕ} (hP : ∀ T, lane (Nat.mod (Nat.shiftRight T (Nat.mul 65536 j)) P) k = lane T (1024 * j + k)) (h : allN (fun k => celK j k
    (lane (Nat.mod (Nat.shiftRight V.v0 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v1 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v2 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v3 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v4 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v5 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v6 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v7 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v8 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v9 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v10 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v11 (Nat.mul 65536 j)) P) k)
    (lane (Nat.mod (Nat.shiftRight V.v12 (Nat.mul 65536 j)) P) k)    (lane (Nat.mod (Nat.shiftRight V.v13 (Nat.mul 65536 j)) P) k)
    ) n = true) (hk : k < n) : Cel V j k := by
  have := allN_sound h k hk
  simp only [hP] at this
  exact this
theorem hid {j : ℕ} {k : ℕ} (hk : k < 1024) {P : ℕ} (hP : P = Nat.pow 2 65536) : ∀ T, lane (Nat.mod (Nat.shiftRight T (Nat.mul 65536 j)) P) k = lane T (1024 * j + k) :=
  fun T => by rw [hP]; exact sl_lane T j hk
theorem cel_of_sl_ {V : TV} {j : ℕ} (h : slK V j = true) {k : ℕ} (hk : k < 1024) {P : ℕ} (hP : P = Nat.pow 2 65536) : Cel V j k := cel_aux (hid hk hP) (sl_open hP h) hk
theorem cel_of_sl {V : TV} {j : ℕ} (h : slK V j = true) {k : ℕ} (hk : k < 1024) : Cel V j k := cel_of_sl_ h hk rfl

/-- the numbers of a lane are small -/
theorem cel_bnd {j k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : ℕ} (h : celK j k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 = true) :
    v3 ≤ 134217728 ∧ v7 ≤ 134217728 ∧ v8 ≤ 1073741824 ∧ v9 ≤ 1073741824 ∧ v10 ≤ 1073741824 ∧ v11 ≤ 1073741824 ∧ v12 ≤ 1073741824 ∧ v13 ≤ 1073741824 := by
  unfold celK at h
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, h3⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8, Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10, Nat.le_of_ble_eq_true h11,
    Nat.le_of_ble_eq_true h12, Nat.le_of_ble_eq_true h13⟩
theorem ang_bnd {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) {x y z : ℕ} (hx : (x : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2)) (hy : (y : ℝ) ≤ 2 ^ 26 * (2 * α ^ 2 - 1) ^ 2) (hz : (z : ℝ) ≤ 2 ^ 26 * (2 * α * β)) :
    x ≤ 134217728 ∧ y ≤ 134217728 ∧ z ≤ 134217728 := by
  have a1 : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg β]
  have a2 : (2 * α ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg α]
  have a3 : 2 * α * β ≤ 1 := by nlinarith [sq_nonneg (α - β)]
  refine ⟨?_, ?_, ?_⟩
  · have : (x : ℝ) ≤ 134217728 := by linarith
    exact_mod_cast this
  · have : (y : ℝ) ≤ 134217728 := by linarith
    exact_mod_cast this
  · have : (z : ℝ) ≤ 134217728 := by linarith
    exact_mod_cast this

theorem tab_ok {V : TV} (H : ∀ j < 64, ∀ k < 1024, Cel V j k) {J : ℕ} (hJ : J ≤ 64) : ∀ i < 1024 * J,
    (lane V.v0 i ≤ 134217728 ∧ lane V.v1 i ≤ 134217728 ∧ lane V.v2 i ≤ 134217728) ∧ (lane V.v4 i ≤ 134217728 ∧ lane V.v5 i ≤ 134217728 ∧ lane V.v6 i ≤ 134217728) ∧
      lane V.v3 i ≤ 134217728 ∧ lane V.v7 i ≤ 134217728 ∧ lane V.v8 i ≤ 1073741824 ∧ lane V.v9 i ≤ 1073741824 ∧ lane V.v10 i ≤ 1073741824 ∧ lane V.v11 i ≤ 1073741824 ∧
      lane V.v12 i ≤ 1073741824 ∧ lane V.v13 i ≤ 1073741824 := by
  intro i hi
  have hj : i / 1024 < 64 := by omega
  have hk : i % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
  have h := H _ hj _ hk
  unfold Cel at h
  rw [show 1024 * (i / 1024) + i % 1024 = i from Nat.div_add_mod i 1024] at h
  have F := fac_of_celK hj hk h (w := (((i % 1024 : ℕ) : ℝ) - 512) / 512) (z := ((i / 1024 : ℕ) : ℝ) / 128) le_rfl (by linarith) le_rfl (by linarith)
  obtain ⟨α, β, _, _, l1, _, l2, _, l3, l4, _⟩ := F.low
  obtain ⟨α', β', _, _, m1, _, m2, _, m3, m4, _⟩ := F.up
  exact ⟨ang_bnd l1 l2 l3 l4, ang_bnd m1 m2 m3 m4, cel_bnd h⟩

/-! ### Half angles -/
theorem pp_le {p : ℕ} (h : 131072 * p ≤ 4294967296 - p * p) : p * p ≤ 4294967296 := by
  by_contra g
  have e : 4294967296 - p * p = 0 := by omega
  rw [e] at h
  have : p = 0 := by omega
  simp [this] at g
theorem rot_of {p : ℕ} (h : 131072 * p ≤ 4294967296 - p * p) : Rot (4294967296 + p * p) (4294967296 - p * p) (131072 * p) := by
  refine ⟨by positivity, ?_, h⟩
  obtain ⟨e, he⟩ : ∃ e, e + p * p = 4294967296 := ⟨4294967296 - p * p, Nat.sub_add_cancel (pp_le h)⟩
  have e1 : 4294967296 - p * p = e := by rw [← he, Nat.add_sub_cancel]
  rw [e1]
  have : 131072 * p * (131072 * p) = 4 * (4294967296 * (p * p)) := by ring
  rw [this, ← he]; ring

theorem half {p : ℕ} (hq : p * p ≤ 4294967296) : ∃ c0 s0 : ℝ, 0 ≤ c0 ∧ 0 ≤ s0 ∧ c0 ^ 2 + s0 ^ 2 = 1 ∧ 2 * c0 ^ 2 = 1 + ((4294967296 - p * p : ℕ) : ℝ) / ((4294967296 + p * p : ℕ) : ℝ) ∧
    2 * (c0 * s0) = ((131072 * p : ℕ) : ℝ) / ((4294967296 + p * p : ℕ) : ℝ) ∧
    ∀ c : ℕ, 79228162514264337593543950336 ≤ c * c * (4294967296 + p * p) → c0 ≤ (c : ℝ) / 2 ^ 32 := by
  push_cast [Nat.cast_sub hq]
  have D0 : (0 : ℝ) < 4294967296 + p * p := by positivity
  have r0 := Real.sqrt_pos.mpr D0
  have r2 := Real.mul_self_sqrt D0.le
  refine ⟨65536 / √(4294967296 + p * p), p / √(4294967296 + p * p), by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, Real.sq_sqrt D0.le]; field_simp; ring
  · rw [div_pow, Real.sq_sqrt D0.le]; field_simp; ring
  · rw [div_mul_div_comm, r2]; field_simp; ring
  · intro c hc
    have hc : (79228162514264337593543950336 : ℝ) ≤ c * c * (4294967296 + p * p) := by exact_mod_cast hc
    rw [div_le_div_iff₀ r0 (by norm_num)]
    refine (abs_le_of_sq_le_sq' (a := (65536 : ℝ) * 2 ^ 32) ?_ (by positivity)).2
    rw [mul_pow (c : ℝ), Real.sq_sqrt D0.le]
    linarith

theorem two_end {FP FN rK u1 u2 u3 u4 u5 tt x8 x9 x10 x11 x12 : ℕ} (h : Two FP FN rK u1 u2 u3 u4 u5 tt x8 x9 x10 x11 x12) :
    ((u1 * x8 + u5 * x12 : ℕ) : ℝ) ≤ ((FP : ℝ) - FN) + ((u2 * x9 : ℕ) : ℝ) ∨
      x10 ≤ rK ∧ ((u1 * x8 + u3 * x10 : ℕ) : ℝ) ≤ ((FP : ℝ) - FN) + ((u2 * x9 + (u4 * x11 + tt) : ℕ) : ℝ) := by
  rcases h with h | ⟨h1, h⟩
  · left
    have : ((FN + (u1 * x8 + u5 * x12) : ℕ) : ℝ) ≤ ((FP + u2 * x9 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_add] at this; rw [Nat.cast_add FP] at this; linarith
  · right
    refine ⟨h1, ?_⟩
    have : ((FN + (u1 * x8 + u3 * x10) : ℕ) : ℝ) ≤ ((FP + (u2 * x9 + (u4 * x11 + tt)) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_add] at this; rw [Nat.cast_add FP] at this; linarith

/-- a cell of `[0, J]` -/
theorem cell_of {x : ℝ} {J : ℕ} (hJ : 1 ≤ J) (h0 : 0 ≤ x) (h1 : x ≤ J) : ∃ j < J, (j : ℝ) ≤ x ∧ x ≤ (j : ℝ) + 1 := by
  rcases lt_or_ge ⌊x⌋₊ J with h | h
  · exact ⟨_, h, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
  · have : (J : ℝ) ≤ x := le_trans (by exact_mod_cast h) (Nat.floor_le h0)
    have e : x = J := le_antisymm h1 this
    refine ⟨J - 1, by omega, ?_, ?_⟩ <;> rw [e, Nat.cast_sub hJ] <;> push_cast <;> linarith

theorem shr {a : ℕ} : ((a >>> 88 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 24 * ((a : ℝ) / (2 : ℝ) ^ 112) ∧ (2 : ℝ) ^ 24 * ((a : ℝ) / (2 : ℝ) ^ 112) ≤ ((a >>> 88 + 1 : ℕ) : ℝ) := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 : ((a / 2 ^ 88 : ℕ) : ℝ) ≤ (a : ℝ) / ((2 ^ 88 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (a : ℝ) / ((2 ^ 88 : ℕ) : ℝ) ≤ ((a / 2 ^ 88 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity) : a < (a / 2 ^ 88 + 1) * 2 ^ 88).le
  have e : (2 : ℝ) ^ 24 * ((a : ℝ) / 2 ^ 112) = (a : ℝ) / ((2 ^ 88 : ℕ) : ℝ) := by push_cast; ring
  rw [e]; exact ⟨h1, h2⟩

/-- one bound of the square, all coefficients written out -/
theorem lane_bound {D e T a1 b2 b1 : ℕ} {p : ℕ} (hD : D = 4294967296 + p * p) (he : e = 4294967296 - p * p) (hT : T = 131072 * p) (R : Rot D e T) (hq : p * p ≤ 4294967296)
    {c' x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℕ} {w z c h A B : ℝ} (hc' : 79228162514264337593543950336 ≤ c' * c' * D) (F : Fac x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 w z)
    (hc : (c' : ℝ) / 2 ^ 32 ≤ c) (hc1 : c ≤ 1) (hG : (h - c * ang w z) ^ 2 ≤ (1 - c ^ 2) * (1 - ang w z ^ 2))
    (hA : (a1 : ℝ) ≤ 2 ^ 24 * A) (hA' : 2 ^ 24 * A ≤ ((a1 + 1 : ℕ) : ℝ)) (hB : (b1 : ℝ) ≤ 2 ^ 24 * B) (hB' : 2 ^ 24 * B ≤ (b2 : ℝ))
    {rK u1 u2 u3 u4 u5 tt : ℕ}
    (H : Two 0 0 rK u1 u2 u3 u4 u5 tt x8 x9 x10 x11 x12 ∨
    (cd (67108864 * (D - e)) D ≤ x0 ∧ cd (a1 * T) D * x2 + (cd (a1 * T) D + cd (a1 * e * 67108864) D + (2 * b2 - a1) * 67108864) ≤ a1 * e / D * x0 + (a1 - 2 * b2) * 67108864 ∧
      Two (4 * (a1 * a1) * (e * e - T * T) / (67108864 * (D * D)) * x1 + (8 * ((a1 - 2 * b2) * a1) * e / (67108864 * D) * x0 + (8 * ((2 * b2 - a1) * a1) * T / (67108864 * D) * x2 +
      (4 * ((a1 - 2 * b2) * (a1 - 2 * b2) + (2 * b2 - a1) * (2 * b2 - a1)) + 4 * (a1 * a1) * (T * T) / (D * D) + 8 * (a1 * a1) * (e * T) / (D * D) + 8 * ((2 * b2 - a1) * a1) * e / D))))
      (cd (8 * ((a1 - 2 * b2) * a1) * T) (67108864 * D) * x2 + (cd (8 * (a1 * a1) * (e * T)) (67108864 * (D * D)) * x3 + (cd (8 * ((2 * b2 - a1) * a1) * e) (67108864 * D) * x0 +
      (cd (8 * ((a1 - 2 * b2) * a1) * e) D + cd (8 * ((a1 - 2 * b2) * a1) * T) (67108864 * D) + cd (8 * (a1 * a1) * (e * T)) (67108864 * (D * D)) +
        cd (8 * ((2 * b2 - a1) * a1) * e) (67108864 * D))))) rK u1 u2 u3 u4 u5 tt x8 x9 x10 x11 x12) ∨
    (x4 + 1 ≤ 67108864 * (D + e) / D ∧
      cd ((a1 + 1) * e) D * x4 + (cd ((a1 + 1) * T) D * x6 + (cd ((a1 + 1) * e) D + cd ((a1 + 1) * T) D + ((a1 + 1) - 2 * b1) * 67108864)) ≤ (a1 + 1) * e * 67108864 / D + (2 * b1 - (a1 + 1)) * 67108864 ∧
      Two (4 * ((a1 + 1) * (a1 + 1)) * (e * e - T * T) / (67108864 * (D * D)) * x5 + (8 * (((a1 + 1) - 2 * b1) * (a1 + 1)) * e / (67108864 * D) * x4 + (8 * (((a1 + 1) - 2 * b1) * (a1 + 1)) * T / (67108864 * D) * x6 +
      (8 * ((a1 + 1) * (a1 + 1)) * (e * T) / (67108864 * (D * D)) * x7 +
      (4 * (((a1 + 1) - 2 * b1) * ((a1 + 1) - 2 * b1) + (2 * b1 - (a1 + 1)) * (2 * b1 - (a1 + 1))) + 4 * ((a1 + 1) * (a1 + 1)) * (T * T) / (D * D) + 8 * ((2 * b1 - (a1 + 1)) * (a1 + 1)) * e / D)))))
      (cd (8 * ((2 * b1 - (a1 + 1)) * (a1 + 1)) * e) (67108864 * D) * x4 + (cd (8 * ((2 * b1 - (a1 + 1)) * (a1 + 1)) * T) (67108864 * D) * x6 +
      (cd (8 * (((a1 + 1) - 2 * b1) * (a1 + 1)) * e) D + cd (8 * ((a1 + 1) * (a1 + 1)) * (e * T)) (D * D) + cd (8 * ((2 * b1 - (a1 + 1)) * (a1 + 1)) * e) (67108864 * D) +
        cd (8 * ((2 * b1 - (a1 + 1)) * (a1 + 1)) * T) (67108864 * D)))) rK u1 u2 u3 u4 u5 tt x8 x9 x10 x11 x12)) :
    ∃ FP FN : ℕ, Two FP FN rK u1 u2 u3 u4 u5 tt x8 x9 x10 x11 x12 ∧ (FP : ℝ) - FN ≤ 2 ^ 52 * (A * h ^ 2 - B) ^ 2 := by
  obtain ⟨c0, s0, c00, s00, h1, hC, hS, hle⟩ := half hq
  rw [← hD, ← he] at hC
  rw [← hD, ← hT] at hS
  rw [← hD] at hle
  have hcc := (hle c' hc').trans hc
  have D0 := R.D0
  have Dr : (0 : ℝ) < D := by exact_mod_cast D0
  obtain ⟨α, β, a0, b0, ab, al, y0, y0', y1, y2, y2', y3⟩ := F.low
  obtain ⟨α', β', a0', b0', ab', au, v0, v0', v1, v2, v2', v3⟩ := F.up
  have an1 : |ang w z| ≤ 1 := au.trans (by nlinarith [sq_nonneg β'])
  rcases H with H | ⟨g1, g2, H⟩ | ⟨g1, g2, H⟩
  · exact ⟨0, 0, H, by simp only [Nat.cast_zero, sub_zero]; positivity⟩
  · refine ⟨_, _, H, low_sq R hA hB' ab y0 y0' y1 y2 y2' y3 ?_ g2⟩
    clear H g2
    have g3 := cd_up D0 (67108864 * (D - e))
    have g1 : (cd (67108864 * (D - e)) D : ℝ) ≤ x0 := by exact_mod_cast g1
    push_cast [Nat.cast_sub R.eD] at g3
    have g4 : (67108864 : ℝ) * (D - e) / D = 67108864 * (1 - e / D) := by field_simp
    rw [g4] at g3
    have g5 : s0 ^ 2 ≤ α ^ 2 := by linarith
    have g6 : s0 ≤ α := (abs_le_of_sq_le_sq' g5 a0).2
    have g7 : β ≤ c0 := (abs_le_of_sq_le_sq' (by linarith : β ^ 2 ≤ c0 ^ 2) c00).2
    have g8 : 0 ≤ c0 * α - s0 * β := by
      have k1 := mul_le_mul_of_nonneg_left g6 c00
      have k2 := mul_le_mul_of_nonneg_left g7 s00
      linarith
    have := geo_low c00 s00 h1 a0 b0 ab hcc hc1 al an1 hG g8
    rw [← hS, show (e : ℝ) / D = 2 * c0 ^ 2 - 1 by linarith]
    have s2 : s0 ^ 2 = 1 - c0 ^ 2 := by linarith
    have b2 : β ^ 2 = 1 - α ^ 2 := by linarith
    have : (c0 * α - s0 * β) ^ 2 = c0 ^ 2 * α ^ 2 + (1 - c0 ^ 2) * (1 - α ^ 2) - 2 * (c0 * s0) * (α * β) := by rw [← s2, ← b2]; ring
    linarith
  · refine ⟨_, _, H, up_sq R hA' hB ab' v0 v0' v1 v2 v2' v3 ?_ g2⟩
    clear H g2
    have g3 := dn (67108864 * (D + e)) D
    have g1 : ((x4 : ℝ) + 1) ≤ (67108864 * (D + e) / D : ℕ) := by exact_mod_cast g1
    push_cast at g3
    have g4 : (67108864 : ℝ) * (D + e) / D = 67108864 * (1 + e / D) := by field_simp
    rw [g4] at g3
    have g5 : α' ^ 2 ≤ c0 ^ 2 := by linarith
    have g6 : α' ≤ c0 := (abs_le_of_sq_le_sq' g5 c00).2
    have := geo_up c00 s00 h1 a0' b0' ab' hcc hc1 au hG g6
    rw [← hS, show (e : ℝ) / D = 2 * c0 ^ 2 - 1 by linarith]
    have s2 : s0 ^ 2 = 1 - c0 ^ 2 := by linarith
    have b2 : β' ^ 2 = 1 - α' ^ 2 := by linarith
    have : (c0 * α' + s0 * β') ^ 2 = c0 ^ 2 * α' ^ 2 + (1 - c0 ^ 2) * (1 - α' ^ 2) + 2 * (c0 * s0) * (α' * β') := by rw [← s2, ← b2]; ring
    linarith

theorem lm4 {x D e : ℕ} (D0 : 0 < D) (h : e ≤ D) : cd (x * e * 67108864) D ≤ x * 67108864 :=
  cd_le D0 (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_left _ h)
theorem lm6 {D e : ℕ} (h : e ≤ D) : 67108864 * (D + e) / D ≤ 134217728 := Nat.div_le_of_le_mul (by omega)
theorem lm7 {x D e : ℕ} (h : e ≤ D) : x * e * 67108864 / D ≤ x * 67108864 :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_right_comm, Nat.mul_comm]; exact Nat.mul_le_mul_right _ h)

set_option maxHeartbeats 2000000 in
theorem cls_sound {V : TV} (HV : ∀ j < 64, slK V j = true) : ClsOk (clsK V) := by
  intro c s1 s2 E t a b H s w z h cc ω hs1 hs2 hw z0 zE hρ hc hc1 hh hG o0 o2
  have Hc : ∀ j < 64, ∀ k < 1024, Cel V j k := fun j hj k hk => cel_of_sl (HV j hj) hk
  unfold clsK cl2 coe bnd cut at H
  generalize tanB (Nat.mul c c) 15 0 = p at H
  obtain ⟨J, hJ⟩ : ∃ J, J = cd (Nat.mul 128 E) s1 := ⟨_, rfl⟩
  rw [← hJ, Bool.and_eq_true] at H
  obtain ⟨H1, H⟩ := H
  rw [Bool.and_eq_true] at H
  obtain ⟨H2, H3⟩ := H
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at H1
  obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩ := H1
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at H2
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := H2
  have e1 : 79228162514264337593543950336 ≤ c * c * (4294967296 + p * p) := Nat.le_of_ble_eq_true e1
  have e2 : 1 ≤ J := Nat.le_of_ble_eq_true e2
  have e3 : J ≤ 64 := Nat.le_of_ble_eq_true e3
  have e4 : 1 ≤ t := Nat.le_of_ble_eq_true e4
  have e5 : 1 ≤ s1 := Nat.le_of_ble_eq_true e5
  have e6 : 1 ≤ s2 := Nat.le_of_ble_eq_true e6
  have e7 : 131072 * p ≤ 4294967296 - p * p := Nat.le_of_ble_eq_true e7
  have R := rot_of e7
  have f4 : a >>> 88 + 1 + (b >>> 88 + 1) ≤ 1073741824 := Nat.le_of_ble_eq_true f4
  -- the cell
  have p1 : (0 : ℝ) < s1 := by exact_mod_cast e5
  have p2 : (0 : ℝ) < s2 := by exact_mod_cast e6
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have zJ : 128 * z ≤ J := by
    have g1 := cd_up (show 0 < s1 by omega) (128 * E)
    have g2 : z * s1 ≤ E := by
      have := (mul_le_mul_of_nonneg_left hs1 z0).trans zE
      rw [← mul_div_assoc] at this
      exact (div_le_div_iff_of_pos_right (by positivity)).mp this
    have g3 : 128 * z ≤ (128 * E : ℕ) / (s1 : ℝ) := by rw [le_div_iff₀ p1]; push_cast; linarith
    rw [hJ]; exact g3.trans g1
  obtain ⟨j, hj, j1, j2⟩ := cell_of e2 (by linarith : 0 ≤ 128 * z) zJ
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  obtain ⟨k, hk, k1, k2⟩ := cell_of (J := 1024) (by norm_num) (by linarith : 0 ≤ 512 * (w + 1)) (by norm_num; linarith)
  have F := fac_of_celK (by omega) hk (Hc j (by omega) k hk) (w := w) (z := z) (by linarith) (by linarith) (by linarith) (by linarith)
  have hi : 1024 * j + k < 1024 * J := by omega
  -- the vectors
  have B := tab_ok Hc e3
  have hm : Nat.sub (Nat.pow 2 (Nat.mul 65536 J)) 1 = 18446744073709551616 ^ (1024 * J) - 1 := by
    show 2 ^ (65536 * J) - 1 = _
    rw [show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, ← pow_mul]; congr 2; ring
  rw [hm] at H3
  have ho : Pk (1024 * J) (Nat.div (18446744073709551616 ^ (1024 * J) - 1) 18446744073709551615) (fun _ => 1) 1 := ⟨ones_div _, fun _ _ => le_rfl⟩
  have hsh := @shr a
  have hsb := @shr b
  have K := fun b1 b2 b3 b5 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 => vecs_sound ho (Pk.cut V.v0 fun i hi => (B i hi).1.1) (Pk.cut V.v1 fun i hi => (B i hi).1.2.1)
    (Pk.cut V.v2 fun i hi => (B i hi).1.2.2) (Pk.cut V.v3 fun i hi => (B i hi).2.2.1) (Pk.cut V.v4 fun i hi => (B i hi).2.1.1) (Pk.cut V.v5 fun i hi => (B i hi).2.1.2.1)
    (Pk.cut V.v6 fun i hi => (B i hi).2.1.2.2) (Pk.cut V.v7 fun i hi => (B i hi).2.2.2.1) (Pk.cut V.v8 fun i hi => (B i hi).2.2.2.2.1) (Pk.cut V.v9 fun i hi => (B i hi).2.2.2.2.2.1)
    (Pk.cut V.v10 fun i hi => (B i hi).2.2.2.2.2.2.1) (Pk.cut V.v11 fun i hi => (B i hi).2.2.2.2.2.2.2.1) (Pk.cut V.v12 fun i hi => (B i hi).2.2.2.2.2.2.2.2.1)
    (Pk.cut V.v13 fun i hi => (B i hi).2.2.2.2.2.2.2.2.2) b1 b2 b3 b5 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 H3 hi
  have a1l : a >>> 88 ≤ 1073741824 := by omega
  have a2l : a >>> 88 + 1 ≤ 1073741824 := by omega
  have b2l : b >>> 88 + 1 ≤ 1073741824 := by omega
  have eD := R.eD
  have TD : 131072 * p ≤ 4294967296 + p * p := e7.trans eD
  have D0 := R.D0
  have K := K (Nat.le_of_ble_eq_true f1) (Nat.le_of_ble_eq_true f2) (Nat.le_of_ble_eq_true f3) (Nat.le_of_ble_eq_true f5)
    ((cd_le D0 (Nat.mul_le_mul_left 67108864 (Nat.sub_le (4294967296 + p * p) (4294967296 - p * p)))).trans (by norm_num))
    ((Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ eD)).trans a1l)
    ((Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans a1l)).trans (by norm_num))
    ((cd_le D0 (Nat.mul_le_mul_left (a >>> 88) TD)).trans (a1l.trans (by norm_num)))
    ((lm4 D0 eD).trans ((Nat.mul_le_mul_right _ a1l).trans (by norm_num)))
    ((Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 b2l))).trans (by norm_num))
    ((lm6 eD).trans (by norm_num))
    ((lm7 eD).trans
      ((Nat.mul_le_mul_right _ a2l).trans (by norm_num)))
    ((Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 ((Nat.le_succ _).trans b2l)))).trans (by norm_num))
    ((cd_le D0 (Nat.mul_le_mul_left (a >>> 88 + 1) eD)).trans (a2l.trans (by norm_num)))
    ((cd_le D0 (Nat.mul_le_mul_left (a >>> 88 + 1) TD)).trans (a2l.trans (by norm_num)))
    ((Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans a2l)).trans (by norm_num))
  rcases K with K | K
  · exfalso
    have g1 : lane V.v13 (1024 * j + k) * (100 * s2) ≤ 18158513697557839871 := (Nat.mul_le_mul_right _ K).trans (Nat.div_mul_le_self _ _)
    have g1 : (lane V.v13 (1024 * j + k) : ℝ) * (100 * s2) ≤ 18158513697557839871 := by exact_mod_cast g1
    have g2 := F.r
    have r0 : 0 < 1 + w * z := by
      by_contra g
      have := mul_nonneg s0.le (sub_nonneg.mpr (not_lt.mp g))
      linarith
    have g3 : s * (1 + w * z) ≤ (s2 : ℝ) / 2 ^ 32 * ((lane V.v13 (1024 * j + k) : ℝ) / 2 ^ 26) :=
      mul_le_mul hs2 (by rw [le_div_iff₀ (by positivity)]; linarith) r0.le (by positivity)
    have g4 : (s2 : ℝ) / 2 ^ 32 * ((lane V.v13 (1024 * j + k) : ℝ) / 2 ^ 26) = (lane V.v13 (1024 * j + k) : ℝ) * (100 * s2) / (100 * 2 ^ 58) := by ring
    rw [g4] at g3
    have g5 := hρ.trans g3
    rw [le_div_iff₀ (by positivity)] at g5
    norm_num at g5
    linarith
  · obtain ⟨FP, FN, g1, g2⟩ := lane_bound rfl rfl rfl R (pp_le e7) e1 F hc hc1 hG hsh.1 hsh.2 hsb.1 hsb.2 K
    exact om_end e5 e6 e4 hs1 hs2 F.l F.k F.q g2 o0 o2 (two_end g1)

/-- all slices of the table -/
theorem slices : ∀ j < 64, slK tab j = true := by
  intro j hj
  interval_cases j
  exacts [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63]
/-- The class test with the stored table is sound. -/
theorem cls_ok : ClsOk (clsK tab) := cls_sound slices
end T21.Ref.Lam
#print axioms T21.Ref.Lam.cls_ok
