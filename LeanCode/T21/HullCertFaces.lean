import T21.HullCertBits

/-! # What the checks of the faces and of the library say -/
namespace T21.HC1
open Finset

theorem and2_iff {a b : Bool} : (Bool.rec (motive := fun _ => Bool) false b a) = true ↔ a = true ∧ b = true := by cases a <;> simp

/-! ### Labels and weights of one face -/
theorem lab_eq {f : ℕ} : lab f = f / 256 + (1099511627776 * (f / 65536 + 256 * (f % 256)) + 1208925819614629174706176 * (f % 65536)) := by
  have a : Nat.land f 255 = f % 256 := Nat.and_two_pow_sub_one_eq_mod f 8
  have b : Nat.land f 65535 = f % 65536 := Nat.and_two_pow_sub_one_eq_mod f 16
  have c : Nat.shiftRight f 8 = f / 256 := Nat.shiftRight_eq_div_pow f 8
  have d : Nat.shiftRight f 16 = f / 65536 := Nat.shiftRight_eq_div_pow f 16
  unfold lab; rw [a, b, c, d]; rfl

theorem bt_add {a s : ℕ} (b w : ℕ) (h : a < 2 ^ s) : bt (a + 2 ^ s * b) s w = b % 2 ^ w := by
  rw [bt, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]

/-- the labels of the three sides -/
theorem lab_sound {f u : ℕ} (hf : f < 2 ^ 24) (h : Nat.land u 79226953588516779458895609855 = lab f) :
    (bt u 0 8 = bt f 8 8 ∧ bt u 8 8 = bt f 16 8) ∧ (bt u 40 8 = bt f 16 8 ∧ bt u 48 8 = bt f 0 8) ∧ (bt u 80 8 = bt f 0 8 ∧ bt u 88 8 = bt f 8 8) := by
  have key (s : ℕ) (m : bt 79226953588516779458895609855 s 8 = 2 ^ 8 - 1) : bt u s 8 = bt (lab f) s 8 := by rw [← h]; exact (bt_mask m u).symm
  rw [key 0 (by decide +kernel), key 8 (by decide +kernel), key 40 (by decide +kernel), key 48 (by decide +kernel), key 80 (by decide +kernel), key 88 (by decide +kernel), lab_eq]
  have e : f = bt f 0 8 + 256 * bt f 8 8 + 65536 * bt f 16 8 := by
    have := bt_full hf
    rw [show 24 = 8 + (8 + 8) by norm_num, bt_split, bt_split] at this; norm_num at this; omega
  have a0 := bt_lt f 0 8; have a1 := bt_lt f 8 8; have a2 := bt_lt f 16 8
  have e1 : f / 256 = bt f 8 8 + 256 * bt f 16 8 := by omega
  have e2 : f / 65536 = bt f 16 8 := by omega
  have e3 : f % 256 = bt f 0 8 := by omega
  have e4 : f % 65536 = bt f 0 8 + 256 * bt f 8 8 := by omega
  rw [e1, e2, e3, e4]
  generalize bt f 0 8 = v0 at *; generalize bt f 8 8 = v1 at *; generalize bt f 16 8 = v2 at *
  clear key h e e1 e2 e3 e4 hf
  norm_num at a0 a1 a2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show v1 + 256 * v2 + (1099511627776 * (v2 + 256 * v0) + 1208925819614629174706176 * (v0 + 256 * v1)) = 0 + 2 ^ 0 * (v1 + 256 * (v2 + (4294967296 * (v2 + 256 * v0) + 4722366482869645213696 * (v0 + 256 * v1)))) by ring, bt_add _ _ (by norm_num)]
    norm_num; omega
  · rw [show v1 + 256 * v2 + (1099511627776 * (v2 + 256 * v0) + 1208925819614629174706176 * (v0 + 256 * v1)) = v1 + 2 ^ 8 * (v2 + 256 * (16777216 * (v2 + 256 * v0) + 18446744073709551616 * (v0 + 256 * v1))) by ring, bt_add _ _ (by norm_num; omega)]
    norm_num; omega
  · rw [show v1 + 256 * v2 + (1099511627776 * (v2 + 256 * v0) + 1208925819614629174706176 * (v0 + 256 * v1)) = (v1 + 256 * v2) + 2 ^ 40 * (v2 + 256 * (v0 + 4294967296 * (v0 + 256 * v1))) by ring, bt_add _ _ (by norm_num; omega)]
    norm_num; omega
  · rw [show v1 + 256 * v2 + (1099511627776 * (v2 + 256 * v0) + 1208925819614629174706176 * (v0 + 256 * v1)) = (v1 + 256 * v2 + 1099511627776 * v2) + 2 ^ 48 * (v0 + 256 * (16777216 * (v0 + 256 * v1))) by ring, bt_add _ _ (by norm_num; omega)]
    norm_num; omega
  · rw [show v1 + 256 * v2 + (1099511627776 * (v2 + 256 * v0) + 1208925819614629174706176 * (v0 + 256 * v1)) = (v1 + 256 * v2 + 1099511627776 * (v2 + 256 * v0)) + 2 ^ 80 * (v0 + 256 * v1) by ring, bt_add _ _ (by norm_num; omega)]
    norm_num; omega
  · rw [show v1 + 256 * v2 + (1099511627776 * (v2 + 256 * v0) + 1208925819614629174706176 * (v0 + 256 * v1)) = (v1 + 256 * v2 + 1099511627776 * (v2 + 256 * v0) + 1208925819614629174706176 * v0) + 2 ^ 88 * v1 by ring, bt_add _ _ (by norm_num; omega)]
    norm_num; omega

theorem aw_eq (A f : ℕ) (hf : f < 2 ^ 24) : aw A f = ax A (bt f 0 8) + (1099511627776 * ax A (bt f 8 8) + 1208925819614629174706176 * ax A (bt f 16 8)) := by
  have a : Nat.land f 255 = bt f 0 8 := land_eq f 8 rfl
  have b : Nat.land (Nat.shiftRight f 8) 255 = bt f 8 8 := fld_eq f 8 8 rfl
  have c : Nat.shiftRight f 16 = bt f 16 8 := by
    rw [← fld_eq f 16 8 rfl]
    show f >>> 16 = (f >>> 16) &&& (2 ^ 8 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]; norm_num at hf ⊢; omega
  unfold aw; rw [a, b, c]; rfl
theorem ax_lt (A v : ℕ) : ax A v < 256 := by
  rw [show ax A v = bt A v 8 from fld_eq A v 8 rfl]; exact bt_lt _ _ _

/-- three fields with 4 bits -/
theorem km_eq {u : ℕ} (hu : u < 2 ^ 120) : Nat.land u 1188422437715045927813729157120 = 2 ^ 16 * bt u 16 4 + 2 ^ 56 * bt u 56 4 + 2 ^ 96 * bt u 96 4 := by
  set X := Nat.land u 1188422437715045927813729157120 with hX
  have one (s w) (m : bt 1188422437715045927813729157120 s w = 2 ^ w - 1) : bt X s w = bt u s w := bt_mask m u
  have zero (s w) (m : bt 1188422437715045927813729157120 s w = 0) : bt X s w = 0 := bt_mask0 m u
  have lt : X < 2 ^ 120 := lt_of_le_of_lt Nat.and_le_left hu
  have e := bt_full lt
  rw [show 120 = 16 + (4 + (36 + (4 + (36 + (4 + 20))))) by norm_num, bt_split, bt_split, bt_split, bt_split, bt_split, bt_split] at e
  simp only [Nat.zero_add, Nat.reduceAdd] at e
  rw [zero 0 16 (by decide +kernel), one 16 4 (by decide +kernel), zero 20 36 (by decide +kernel), one 56 4 (by decide +kernel), zero 60 36 (by decide +kernel),
    one 96 4 (by decide +kernel), zero 100 20 (by decide +kernel)] at e
  rw [← e]; ring

/-- the numbers `q` of the three corners -/
theorem q_sound {A f u r : ℕ} (hf : f < 2 ^ 24) (hu : u < 2 ^ 120) (h : Nat.land r 324439325496207538293148059893760 = Nat.land u 1188422437715045927813729157120 + 1048576 * aw A f) :
    bt r 16 12 = bt u 16 4 + 16 * ax A (bt f 0 8) ∧ bt r 56 12 = bt u 56 4 + 16 * ax A (bt f 8 8) ∧ bt r 96 12 = bt u 96 4 + 16 * ax A (bt f 16 8) := by
  have key (s : ℕ) (m : bt 324439325496207538293148059893760 s 12 = 2 ^ 12 - 1) : bt r s 12 = bt (Nat.land u 1188422437715045927813729157120 + 1048576 * aw A f) s 12 := by rw [← h]; exact (bt_mask m r).symm
  rw [key 16 (by decide +kernel), key 56 (by decide +kernel), key 96 (by decide +kernel), km_eq hu, aw_eq A f hf]
  have a1 := bt_lt u 16 4; have a2 := bt_lt u 56 4; have a3 := bt_lt u 96 4
  have b1 := ax_lt A (bt f 0 8); have b2 := ax_lt A (bt f 8 8); have b3 := ax_lt A (bt f 16 8)
  generalize bt u 16 4 = k0 at *; generalize bt u 56 4 = k1 at *; generalize bt u 96 4 = k2 at *
  generalize ax A (bt f 0 8) = c0 at *; generalize ax A (bt f 8 8) = c1 at *; generalize ax A (bt f 16 8) = c2 at *
  simp only [bt]; norm_num at a1 a2 a3 ⊢
  omega

/-! ### The seven bounds of a face -/
theorem dig (a b c m : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ 32) : (a + 2 ^ m * (b + 2 ^ 32 * c)) / 2 ^ (m + 31) % 2 = 1 ↔ 2 ^ 31 ≤ b := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  norm_num at *; omega
/-- Digits: a lane with its highest bit after `+ 2^31 - s` is at least `s`. -/
theorem lane_ge {x0 x1 x2 x3 x4 x5 x6 s h : ℕ} (h0 : x0 < 2 ^ 31) (h1 : x1 < 2 ^ 31) (h2 : x2 < 2 ^ 31) (h3 : x3 < 2 ^ 31) (h4 : x4 < 2 ^ 31) (h5 : x5 < 2 ^ 31)
    (h6 : x6 < 2 ^ 31) (H : atLeast (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6) s h = true) (hs : s < 2 ^ 31) :
    (h.testBit 31 = true → s ≤ x0) ∧ (h.testBit 63 = true → s ≤ x1) ∧ (h.testBit 95 = true → s ≤ x2) ∧ (h.testBit 127 = true → s ≤ x3) ∧
      (h.testBit 159 = true → s ≤ x4) ∧ (h.testBit 191 = true → s ≤ x5) ∧ (h.testBit 223 = true → s ≤ x6) := by
  have H := Nat.eq_of_beq_eq_true H
  set Z := Nat.sub (Nat.add (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6) 13479973336713870765757598744263302691024331148677648317163446992896) (Nat.mul s 6277101736848182401506974708411517874814724153223283736577) with hZ
  have hZ' : Z = (x0 + 2 ^ 31 - s) + 2 ^ 32 * (x1 + 2 ^ 31 - s) + 2 ^ 64 * (x2 + 2 ^ 31 - s) + 2 ^ 96 * (x3 + 2 ^ 31 - s) + 2 ^ 128 * (x4 + 2 ^ 31 - s) +
      2 ^ 160 * (x5 + 2 ^ 31 - s) + 2 ^ 192 * (x6 + 2 ^ 31 - s) := by
    show (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6) + 13479973336713870765757598744263302691024331148677648317163446992896 - s * 6277101736848182401506974708411517874814724153223283736577 = _
    norm_num at *; omega
  have top (n : ℕ) (hn : h.testBit n = true) : Z / 2 ^ n % 2 = 1 := by
    have : (Nat.land Z h).testBit n = true := by rw [H]; exact hn
    have : Z.testBit n = true := by rw [show Nat.land Z h = Z &&& h from rfl, Nat.testBit_and, Bool.and_eq_true] at this; exact this.1
    rw [Nat.testBit_eq_decide_div_mod_eq] at this; exact of_decide_eq_true this
  clear_value Z
  subst hZ'
  obtain ⟨y0, e0⟩ : ∃ y, y = x0 + 2 ^ 31 - s := ⟨_, rfl⟩
  obtain ⟨y1, e1⟩ : ∃ y, y = x1 + 2 ^ 31 - s := ⟨_, rfl⟩
  obtain ⟨y2, e2⟩ : ∃ y, y = x2 + 2 ^ 31 - s := ⟨_, rfl⟩
  obtain ⟨y3, e3⟩ : ∃ y, y = x3 + 2 ^ 31 - s := ⟨_, rfl⟩
  obtain ⟨y4, e4⟩ : ∃ y, y = x4 + 2 ^ 31 - s := ⟨_, rfl⟩
  obtain ⟨y5, e5⟩ : ∃ y, y = x5 + 2 ^ 31 - s := ⟨_, rfl⟩
  obtain ⟨y6, e6⟩ : ∃ y, y = x6 + 2 ^ 31 - s := ⟨_, rfl⟩
  rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6] at top
  have b0 : y0 < 2 ^ 32 := by omega
  have b1 : y1 < 2 ^ 32 := by omega
  have b2 : y2 < 2 ^ 32 := by omega
  have b3 : y3 < 2 ^ 32 := by omega
  have b4 : y4 < 2 ^ 32 := by omega
  have b5 : y5 < 2 ^ 32 := by omega
  have b6 : y6 < 2 ^ 32 := by omega
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · have t := (dig 0 y0 (y1 + 2 ^ 32 * y2 + 2 ^ 64 * y3 + 2 ^ 96 * y4 + 2 ^ 128 * y5 + 2 ^ 160 * y6) 0 (by norm_num) b0).mp (by rw [← top 31 b]; congr 2 <;> ring)
    omega
  · have t := (dig y0 y1 (y2 + 2 ^ 32 * y3 + 2 ^ 64 * y4 + 2 ^ 96 * y5 + 2 ^ 128 * y6) 32 b0 b1).mp (by rw [← top 63 b]; congr 2 <;> ring)
    omega
  · have t := (dig (y0 + 2 ^ 32 * y1) y2 (y3 + 2 ^ 32 * y4 + 2 ^ 64 * y5 + 2 ^ 96 * y6) 64 (by norm_num at *; omega) b2).mp (by rw [← top 95 b]; congr 2 <;> ring)
    omega
  · have t := (dig (y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2) y3 (y4 + 2 ^ 32 * y5 + 2 ^ 64 * y6) 96 (by norm_num at *; omega) b3).mp (by rw [← top 127 b]; congr 2 <;> ring)
    omega
  · have t := (dig (y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2 + 2 ^ 96 * y3) y4 (y5 + 2 ^ 32 * y6) 128 (by norm_num at *; omega) b4).mp (by rw [← top 159 b]; congr 2 <;> ring)
    omega
  · have t := (dig (y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2 + 2 ^ 96 * y3 + 2 ^ 128 * y4) y5 y6 160 (by norm_num at *; omega) b5).mp (by rw [← top 191 b]; congr 2 <;> ring)
    omega
  · have t := (dig (y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2 + 2 ^ 96 * y3 + 2 ^ 128 * y4 + 2 ^ 160 * y5) y6 0 192 (by norm_num at *; omega) b6).mp (by rw [← top 223 b]; congr 2 <;> ring)
    omega

/-- the bound with the number `l` -/
def vb (r l : ℕ) : ℕ := bt r (120 + 32 * l) 32

theorem face_sound {P n A f u y h : ℕ} (hf : f < 2 ^ 24) (hu : u < 2 ^ 120) (hy : y < 2 ^ 47) (small : ∀ j < n, ∀ l < 7, vb (typ P j) l < 2 ^ 26)
    (H : face P n A f u y h = true) : ∃ j < n, ∃ s, s = y / 2 ^ 16 ∧
    ((bt u 0 8 = bt f 8 8 ∧ bt u 8 8 = bt f 16 8) ∧ (bt u 40 8 = bt f 16 8 ∧ bt u 48 8 = bt f 0 8) ∧ (bt u 80 8 = bt f 0 8 ∧ bt u 88 8 = bt f 8 8)) ∧
    (bt (typ P j) 16 12 = bt u 16 4 + 16 * ax A (bt f 0 8) ∧ bt (typ P j) 56 12 = bt u 56 4 + 16 * ax A (bt f 8 8) ∧
      bt (typ P j) 96 12 = bt u 96 4 + 16 * ax A (bt f 16 8)) ∧
    (h.testBit 31 = true → s ≤ vb (typ P j) 0 + 4194300) ∧ (h.testBit 63 = true → s ≤ vb (typ P j) 1 + 4 * bt u 20 20 + 2097150) ∧
      (h.testBit 95 = true → s ≤ vb (typ P j) 2 + 4 * bt u 20 20 + 4 * bt u 60 20) ∧ (h.testBit 127 = true → s ≤ vb (typ P j) 3 + 4 * bt u 60 20 + 2097150) ∧
      (h.testBit 159 = true → s ≤ vb (typ P j) 4 + 4 * bt u 60 20 + 4 * bt u 100 20) ∧ (h.testBit 191 = true → s ≤ vb (typ P j) 5 + 4 * bt u 100 20 + 2097150) ∧
      (h.testBit 223 = true → s ≤ vb (typ P j) 6 + 4 * bt u 100 20 + 4 * bt u 20 20) := by
  obtain ⟨h1, H⟩ := and2_iff.mp H
  obtain ⟨h2, H⟩ := and2_iff.mp H
  have H : (Bool.rec (motive := fun _ => Bool) false (atLeast (lanes (typ P (Nat.land y 65535)) u) (Nat.shiftRight y 16) h)
    (Nat.beq (Nat.land (typ P (Nat.land y 65535)) 324439325496207538293148059893760) (Nat.add (Nat.land u 1188422437715045927813729157120) (Nat.mul 1048576 (aw A f))))) = true := H
  obtain ⟨h3, h4⟩ := and2_iff.mp H
  have hj : Nat.land y 65535 < n := Nat.ble_eq.mp h1
  generalize Nat.land y 65535 = j at *
  have sm := small j hj
  have rlt : typ P j < 2 ^ 344 := by
    rw [show typ P j = bt P (344 * j) 344 from fld_eq _ _ 344 rfl]; exact bt_lt _ _ _
  refine ⟨j, hj, Nat.shiftRight y 16, Nat.shiftRight_eq_div_pow y 16, lab_sound hf (Nat.eq_of_beq_eq_true h2), q_sound hf hu (Nat.eq_of_beq_eq_true h3), ?_⟩
  generalize typ P j = r at *
  have p0 : Nat.land (Nat.shiftRight u 20) 1048575 = bt u 20 20 := fld_eq u 20 20 rfl
  have p1 : Nat.land (Nat.shiftRight u 60) 1048575 = bt u 60 20 := fld_eq u 60 20 rfl
  have p2 : Nat.land (Nat.shiftRight u 100) 1048575 = bt u 100 20 := fld_eq u 100 20 rfl
  have l0 := bt_lt u 20 20; have l1 := bt_lt u 60 20; have l2 := bt_lt u 100 20
  have rr : Nat.shiftRight r 120 = vb r 0 + 2 ^ 32 * vb r 1 + 2 ^ 64 * vb r 2 + 2 ^ 96 * vb r 3 + 2 ^ 128 * vb r 4 + 2 ^ 160 * vb r 5 + 2 ^ 192 * vb r 6 := by
    have a : r / 2 ^ 120 = bt r 120 224 := by rw [bt, Nat.mod_eq_of_lt]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact rlt)
    show r >>> 120 = _
    rw [Nat.shiftRight_eq_div_pow, a, show 224 = 32 + (32 + (32 + (32 + (32 + (32 + 32))))) by norm_num, bt_split, bt_split, bt_split, bt_split, bt_split, bt_split]
    simp only [vb, Nat.reduceAdd, Nat.reduceMul]; ring
  have v0 := sm 0 (by norm_num); have v1 := sm 1 (by norm_num); have v2 := sm 2 (by norm_num); have v3 := sm 3 (by norm_num)
  have v4 := sm 4 (by norm_num); have v5 := sm 5 (by norm_num); have v6 := sm 6 (by norm_num)
  have e : lanes r u = (vb r 0 + 4194300) + 2 ^ 32 * (vb r 1 + 4 * bt u 20 20 + 2097150) + 2 ^ 64 * (vb r 2 + 4 * bt u 20 20 + 4 * bt u 60 20) +
      2 ^ 96 * (vb r 3 + 4 * bt u 60 20 + 2097150) + 2 ^ 128 * (vb r 4 + 4 * bt u 60 20 + 4 * bt u 100 20) + 2 ^ 160 * (vb r 5 + 4 * bt u 100 20 + 2097150) +
      2 ^ 192 * (vb r 6 + 4 * bt u 100 20 + 4 * bt u 20 20) := by
    unfold lanes; rw [p0, p1, p2, rr]
    show (vb r 0 + 2 ^ 32 * vb r 1 + 2 ^ 64 * vb r 2 + 2 ^ 96 * vb r 3 + 2 ^ 128 * vb r 4 + 2 ^ 160 * vb r 5 + 2 ^ 192 * vb r 6) +
      (3064988158728503055077010987947742390264746818618261500 + (bt u 20 20 * 25108406941546723055343157692830665664483208754168156127232 + (bt u 60 20 * 1361129468000666503984342756396086853632 + bt u 100 20 * 25108406947392729606027898833329158849128052286206941069312))) = _
    ring
  rw [e] at h4
  have hs : Nat.shiftRight y 16 < 2 ^ 31 := by show y >>> 16 < _; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hy)
  exact lane_ge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h4 hs
end T21.HC1
