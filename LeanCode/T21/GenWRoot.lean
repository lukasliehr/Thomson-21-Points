import T21.GenWUnit
import T21.GenRoot
import T21.GenNineUse

/-! # A searched class: the choice of the root, and the tables of the checker from the tables of the certificates

`X`, `Y`, `Z` are tables with one entry for every word, each with its own slack function (`Valid`). For a vertex `v0` of degree 7 let `sW` be the
weighted slack: `b` times the slack of `v0`; for a neighbour `v` of `v0` with degree below 7 the part `b / k` of its slack, if it has `k` neighbours of
degree 7; the slack of the vertices with degree below 7 that have no neighbour of degree 7. The mean of the weighted sums over the `b`
vertices of degree 7 is at most the sum of all slacks, so some `v0` has a weighted sum within the budget (`pick`). The search starts there. -/

noncomputable section
namespace T21.GenW
open T21.Gen CAP
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry
open scoped Classical

variable {T : Atlas} {N : List ℕ} {X Y Z : Gen.Cls} {C : Cls}

/-! ## The choice of the root -/

/-- number of neighbours of degree 7 -/
def k7 (T : Atlas) (v : Label) : ℕ := ((T.nbr v).filter fun u => deg T u = 7).card
def sW (T : Atlas) (s : Label → ℕ) (b : ℕ) (v0 v : Label) : ℕ :=
  if v = v0 then b * s v else if deg T v = 7 then 0 else if T.edge v v0 then b * s v / k7 T v else if k7 T v = 0 then s v else 0

theorem pick (s : Label → ℕ) {b : ℕ} (hb : num T 7 = b) (b0 : 0 < b) : ∃ v0, deg T v0 = 7 ∧ ∑ v, sW T s b v0 v ≤ ∑ v, s v := by
  set S := univ.filter (deg T · = 7) with hS
  have cS : S.card = b := by rw [← hb, num]
  have one : ∀ v, ∑ v0 ∈ S, sW T s b v0 v ≤ b * s v := by
    intro v
    by_cases d : deg T v = 7
    · have : ∀ v0 ∈ S, sW T s b v0 v = if v = v0 then b * s v else 0 := fun v0 _ => by unfold sW; rw [if_pos d]
      rw [sum_congr rfl this, sum_ite_eq, if_pos (by simp [hS, d])]
    have ne : ∀ v0 ∈ S, v ≠ v0 := fun v0 h e => d (by rw [e]; exact (mem_filter.mp h).2)
    by_cases k : k7 T v = 0
    · have : ∀ v0 ∈ S, sW T s b v0 v = s v := fun v0 h => by
        have : ¬T.edge v v0 := fun e => by
          have := card_eq_zero.mp k
          exact notMem_empty v0 (this ▸ mem_filter.mpr ⟨mem_nbr.mpr e, (mem_filter.mp h).2⟩)
        unfold sW; rw [if_neg (ne v0 h), if_neg d, if_neg this, if_pos k]
      rw [sum_congr rfl this, sum_const, cS, smul_eq_mul]
    · have : ∀ v0 ∈ S, sW T s b v0 v = if T.edge v v0 then b * s v / k7 T v else 0 := fun v0 h => by
        unfold sW; rw [if_neg (ne v0 h), if_neg d, if_neg k]
      rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul]
      have : S.filter (T.edge v) = (T.nbr v).filter fun u => deg T u = 7 := by
        ext u; simp only [hS, mem_filter, mem_univ, true_and, mem_nbr]; exact and_comm
      rw [this]; exact Nat.mul_div_le _ _
  have all : ∑ v0 ∈ S, ∑ v, sW T s b v0 v ≤ ∑ _v0 ∈ S, ∑ v, s v := by
    rw [sum_comm, sum_const, cS, smul_eq_mul, mul_sum]
    exact sum_le_sum fun v _ => one v
  obtain ⟨v0, h, le⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) all
  exact ⟨v0, (mem_filter.mp h).2, le⟩

/-- the number of the letters 7 in the word of a star -/
theorem word_count (cap : Gen.Cap T) (r : T.Regular) {v u : Label} (e : T.edge v u) : (T.word v u).count 7 = k7 T v := by
  have im : ((T.nbr v).filter fun x => deg T x = 7) = ((range (T.nbr v).card).filter fun i => deg T (T.ringAt v u i) = 7).image (T.ringAt v u) := by
    conv_lhs => rw [← Atlas.ringAt_image r e]
    rw [filter_image]
  rw [k7, im, card_image_of_injOn ((Atlas.ringAt_injOn r e).mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1)), card_filter, ← count_sum]
  have len := word_length cap v u
  refine sum_congr (by rw [len, cap.deg]) fun i hi => ?_
  have hi : i < (T.word v u).length := by rw [len, cap.deg]; exact mem_range.mp hi
  rw [List.getD_eq_getElem _ _ hi]
  simp only [Atlas.word, List.getElem_map, List.getElem_range, cap.deg]

/-! ## The entries for known words -/

def vec (x a b c : ℕ) : ℕ → ℕ := fun j => if j = 0 then x else if j = 1 then a else if j = 2 then b else c

theorem lane_pk {f : ℕ → ℕ} (hf : ∀ j < 4, f j < 65536) {j : ℕ} (hj : j < 4) : lane (pk f) (2 * j) = f j := by
  have h := slot_packSum 32 4 f (fun j hj => (hf j hj).trans (by norm_num)) j hj
  rw [slot_eq] at h
  have m : pk f / 2 ^ (32 * j) % 2 ^ 32 % 65536 = f j % 65536 := congrArg (· % 65536) h
  rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_eq_of_lt (hf j hj)] at m
  rw [lane, show 16 * (2 * j) = 32 * j by ring]; exact m

theorem pk_vec (x a b c : ℕ) : Nat.add x (Nat.add (Nat.add (Nat.shiftLeft a 32) (Nat.shiftLeft b 64)) (Nat.shiftLeft c 96)) = pk (vec x a b c) := by
  have l : ∀ x k, Nat.shiftLeft x k = x * 2 ^ k := fun x k => Nat.shiftLeft_eq x k
  rw [l, l, l]
  simp only [pk, packSum, sum_range_succ, range_zero, sum_empty, vec]
  norm_num
  show x + (a * _ + b * _ + c * _) = _
  ring

theorem leq4_ok {ε : ℕ → ℕ} {x a b c : ℕ} (hε : ∀ j < 4, ε j < 65536) (hx : x < 65536) (ha : a < 65536) (hb : b < 65536) (hc : c < 65536)
    (h : leq4 (pk ε) x (Nat.add (Nat.add (Nat.shiftLeft a 32) (Nat.shiftLeft b 64)) (Nat.shiftLeft c 96)) = true) : ∀ j < 4, ε j ≤ vec x a b c j := by
  intro j hj
  unfold leq4 at h
  rw [pk_vec, M4_eq, G4_eq] at h
  have := half_ok h hj
  rwa [lane_pk hε hj, lane_pk (fun j _ => by unfold vec; split_ifs <;> assumption) hj] at this

theorem ent4_eq (t : Tr) {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) : ent4 t (192 + 8 * h) (8 * i) = pk fun j => tabVal4 t 3 h i j := by
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold ent4
  rw [eh, land_M4]
  refine packSum_congr _ _ fun j _ => ?_
  unfold tabVal4
  show Nat.shiftRight (t.get (h % 4 + 12 + 16 * (8 * i / 25000))) (16 * (8 * i % 25000)) / _ % _ = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 16 * (8 * i % 25000) = 128 * (i % 3125) by omega,
    show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k, Nat.div_div_eq_div_mul, ← pow_add]
theorem tabVal4_lt (t : Tr) (st h i j : ℕ) : tabVal4 t st h i j < 65536 := Nat.mod_lt _ (by norm_num)
theorem tabVal_lt (t : Tr) (st h i : ℕ) : tabVal t st h i < 65536 := Nat.mod_lt _ (by norm_num)

theorem walk_ok {f : ℕ → ℕ → Bool} : ∀ (l : List ℕ) (Q k : ℕ), (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → walk f l.length Q k = true →
    f (l.foldl (fun a p => p - 3 + 5 * a) Q) (k + l.count 7) = true
  | [], Q, k, _, h => h
  | p :: l, Q, k, hl, h => by
    have h : and (walk f l.length (5 * Q + 1) k) (and (walk f l.length (5 * Q + 2) k) (and (walk f l.length (5 * Q + 3) k)
      (walk f l.length (5 * Q + 4) (k + 1)))) = true := h
    obtain ⟨h1, h⟩ := and_iff.mp h
    obtain ⟨h2, h⟩ := and_iff.mp h
    obtain ⟨h3, h4⟩ := and_iff.mp h
    have hr : ∀ x ∈ l, 4 ≤ x ∧ x ≤ 7 := fun x hx => hl x (by simp [hx])
    obtain rfl | rfl | rfl | rfl : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by have := hl p (by simp); omega
    · have := walk_ok l _ _ hr h1; rwa [Nat.add_comm (5 * Q)] at this
    · have := walk_ok l _ _ hr h2; rwa [Nat.add_comm (5 * Q)] at this
    · have := walk_ok l _ _ hr h3; rwa [Nat.add_comm (5 * Q)] at this
    · have := walk_ok l _ _ hr h4
      rw [Nat.add_comm (5 * Q), show k + 1 + l.count 7 = k + (7 :: l).count 7 by simp; ring] at this; exact this

theorem cap16_lt (z : ℕ) : cap16 z < 65536 := by
  unfold cap16
  rw [show ∀ (b : Bool) (t e : ℕ), Bool.rec (motive := fun _ => ℕ) e t b = if b = true then t else e from fun b t e => by cases b <;> rfl, nble]
  split_ifs with h
  · have := of_decide_eq_true h; omega
  · norm_num
theorem cap16_le (z : ℕ) : cap16 z ≤ z := by
  unfold cap16
  rw [show ∀ (b : Bool) (t e : ℕ), Bool.rec (motive := fun _ => ℕ) e t b = if b = true then t else e from fun b t e => by cases b <;> rfl, nble]
  split_ifs with h
  · exact le_rfl
  · have : ¬z ≤ 65535 := fun k => h (decide_eq_true k)
    omega

/-- What the kernel check says about a word `l` with values `x`, `y`, `z` in the three tables. `b`: number of vertices of degree 7 -/
def Entry (C : Cls) (b : ℕ) (X Y Z : Gen.Cls) (l : List ℕ) : Prop :=
  let v := fun U : Gen.Cls => tabVal U.t 3 l.length (wnum l)
  let e := fun t j => tabVal4 t 3 l.length (wnum l) j
  X.B < v X ∨ Y.B < v Y ∨ Z.B < v Z ∨
    ((l.length = 7 → ∀ j < 4, e C.t0 j ≤ vec (b * v X) (v X) (v Y) (v Z) j) ∧
      (∀ j < 4, 0 < l.count 7 → e C.t1 j ≤ vec (if l.length = 7 then 0 else b * v X / l.count 7) (v X) (v Y) (v Z) j) ∧
      ∀ j < 4, e C.t2 j ≤ vec (if l.length = 7 ∨ l.count 7 ≠ 0 then 0 else v X) (v X) (v Y) (v Z) j)

theorem vec_mono {x x' a b c j n : ℕ} (h : n ≤ vec x a b c j) (le : x ≤ x') : n ≤ vec x' a b c j := by
  unfold vec at h ⊢; split_ifs at h ⊢ <;> omega

theorem word1_ok {b : ℕ} {l : List ℕ} (h4 : 4 ≤ l.length) (h7 : l.length ≤ 7)
    (h : word1 C b X Y Z (192 + 8 * l.length) (wnum l) (l.count 7) = true) : Entry C b X Y Z l := by
  unfold word1 at h
  simp only [force_eq] at h
  rw [show Nat.mul 8 (wnum l) = 8 * wnum l from rfl, ent3_eq _ h4 h7, ent3_eq _ h4 h7, ent3_eq _ h4 h7] at h
  unfold Entry
  set x := tabVal X.t 3 l.length (wnum l) with hx
  set y := tabVal Y.t 3 l.length (wnum l) with hy
  set z := tabVal Z.t 3 l.length (wnum l) with hz
  have x6 : x < 65536 := tabVal_lt _ _ _ _
  have y6 : y < 65536 := tabVal_lt _ _ _ _
  have z6 : z < 65536 := tabVal_lt _ _ _ _
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · exact Or.inl (Nat.ble_eq.mp h)
  · exact Or.inr (Or.inl (Nat.ble_eq.mp h))
  · exact Or.inr (Or.inr (Or.inl (Nat.ble_eq.mp h)))
  right; right; right
  have lt : ∀ t, ∀ j < 4, tabVal4 t 3 l.length (wnum l) j < 65536 := fun t j _ => tabVal4_lt _ _ _ _ _
  by_cases c : l.length = 7
  · have e : Nat.beq (192 + 8 * l.length) 248 = true := by rw [c]; rfl
    rw [e] at h
    have h : word7 C b x (Nat.add (Nat.add (Nat.shiftLeft x 32) (Nat.shiftLeft y 64)) (Nat.shiftLeft z 96)) (8 * wnum l) = true := h
    obtain ⟨h0, h⟩ := and_iff.mp h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rw [show (248 : ℕ) = 192 + 8 * l.length by rw [c], ent4_eq _ h4 h7] at h0 h1 h2
    refine ⟨fun _ j hj => ?_, fun j hj _ => ?_, fun j hj => ?_⟩
    · exact vec_mono (leq4_ok (lt _) (cap16_lt _) x6 y6 z6 h0 j hj) (cap16_le _)
    · rw [if_pos c]; exact leq4_ok (lt _) (by norm_num) x6 y6 z6 h1 j hj
    · rw [if_pos (Or.inl c)]; exact leq4_ok (lt _) (by norm_num) x6 y6 z6 h2 j hj
  · have e : Nat.beq (192 + 8 * l.length) 248 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
    rw [e] at h
    have h : wordS C b x (Nat.add (Nat.add (Nat.shiftLeft x 32) (Nat.shiftLeft y 64)) (Nat.shiftLeft z 96)) (192 + 8 * l.length) (8 * wnum l) (l.count 7) = true := h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rw [ent4_eq _ h4 h7] at h1 h2
    refine ⟨fun k => absurd k c, fun j hj k => ?_, fun j hj => ?_⟩
    · rw [if_neg c]
      have e : Nat.beq (l.count 7) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
      unfold wring at h1; rw [e] at h1
      exact vec_mono (leq4_ok (lt _) (cap16_lt _) x6 y6 z6 h1 j hj) (cap16_le _)
    · by_cases k : l.count 7 = 0
      · have e : Nat.beq (l.count 7) 0 = true := by rw [k]; rfl
        unfold woth at h2; rw [e] at h2
        rw [if_neg (by simp [c, k])]; exact leq4_ok (lt _) x6 x6 y6 z6 h2 j hj
      · have e : Nat.beq (l.count 7) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
        unfold woth at h2; rw [e] at h2
        rw [if_pos (Or.inr k)]; exact leq4_ok (lt _) (by norm_num) x6 y6 z6 h2 j hj

theorem der_ok {b : ℕ} (h : derOK C b X Y Z = true) : (C.c = pk fun j => 2147483647 - vec X.B X.B Y.B Z.B j) ∧ (∀ j < 4, vec X.B X.B Y.B Z.B j ≤ 2147483647) ∧
    ∀ l : List ℕ, 4 ≤ l.length → l.length ≤ 7 → (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → Entry C b X Y Z l := by
  obtain ⟨hB, h⟩ := and_iff.mp h
  obtain ⟨hX, hB⟩ := and_iff.mp hB
  obtain ⟨hY, hZ⟩ := and_iff.mp hB
  have hX := Nat.le_of_ble_eq_true hX; have hY := Nat.le_of_ble_eq_true hY; have hZ := Nat.le_of_ble_eq_true hZ
  obtain ⟨hc, h⟩ := and_iff.mp h
  obtain ⟨w4, h⟩ := and_iff.mp h
  obtain ⟨w5, h⟩ := and_iff.mp h
  obtain ⟨w6, w7⟩ := and_iff.mp h
  refine ⟨?_, fun j _ => by unfold vec; split_ifs <;> assumption, fun l h4 h7 hl => word1_ok h4 h7 ?_⟩
  · rw [Nat.eq_of_beq_eq_true hc]
    have := pk_vec (budg X.B) (budg X.B) (budg Y.B) (budg Z.B)
    rw [show pk (fun j => 2147483647 - vec X.B X.B Y.B Z.B j) = pk (vec (budg X.B) (budg X.B) (budg Y.B) (budg Z.B)) from packSum_congr _ _ fun j _ => by
      unfold vec budg; split_ifs <;> rfl, ← this]
    exact Nat.add_assoc _ _ _ |>.trans (Nat.add_assoc _ _ _) |>.trans (congrArg _ (Nat.add_assoc _ _ _).symm)
  · have key : ∀ h, l.length = h → walk (word1 C b X Y Z (192 + 8 * h)) h 0 0 = true → word1 C b X Y Z (192 + 8 * l.length) (wnum l) (l.count 7) = true := by
      rintro h rfl k
      have := walk_ok l 0 0 hl k
      rwa [zero_add] at this
    obtain e | e | e | e : l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 := by omega
    exacts [key 4 e w4, key 5 e w5, key 6 e w6, key 7 e w7]

/-! ## The slacks of the checker -/

theorem vec_le {x a b c x' a' b' c' j n : ℕ} (h : n ≤ vec x a b c j) (h0 : x ≤ x') (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') : n ≤ vec x' a' b' c' j := by
  unfold vec at h ⊢; split_ifs at h ⊢ <;> omega

theorem slk_of {b : ℕ} {v0 : Label} {sX sY sZ : Label → ℕ} (I : Ctx T z0 free0) (cap : Gen.Cap T) (d0 : deg T v0 = 7)
    (tab : tabChk4 C = true) (der : derOK C b X Y Z = true) (hX : Both T sX X.sl) (hY : Both T sY Y.sl) (hZ : Both T sZ Z.sl)
    (sumX : ∑ v, sX v ≤ X.B) (sumY : ∑ v, sY v ≤ Y.B) (sumZ : ∑ v, sZ v ≤ Z.B) (sumW : ∑ v, sW T sX b v0 v ≤ X.B) :
    Slk T (fun j v => vec (sW T sX b v0 v) (sX v) (sY v) (sZ v) j) v0 C := by
  obtain ⟨t0, t1, t2⟩ := tabChk4_ok tab
  obtain ⟨hc, hB, en⟩ := der_ok der
  have r := I.ht.toRegular
  have one : ∀ {s : Label → ℕ} {B : ℕ}, ∑ v, s v ≤ B → ∀ v, s v ≤ B := fun h v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans h
  have key : ∀ v u, T.edge v u → tabVal X.t 3 (deg T v) (wnum (T.word v u)) ≤ sX v ∧ tabVal Y.t 3 (deg T v) (wnum (T.word v u)) ≤ sY v ∧
      tabVal Z.t 3 (deg T v) (wnum (T.word v u)) ≤ sZ v ∧
      (deg T v = 7 → ∀ j < 4, tabVal4 C.t0 3 (deg T v) (wnum (T.word v u)) j ≤ vec (b * sX v) (sX v) (sY v) (sZ v) j) ∧
      (∀ j < 4, 0 < k7 T v → tabVal4 C.t1 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = 7 then 0 else b * sX v / k7 T v) (sX v) (sY v) (sZ v) j) ∧
      ∀ j < 4, tabVal4 C.t2 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = 7 ∨ k7 T v ≠ 0 then 0 else sX v) (sX v) (sY v) (sZ v) j := by
    intro v u e
    have fX : tabVal X.t 3 (deg T v) (wnum (T.word v u)) ≤ sX v := by rw [cap.deg]; exact hX.fw v u e
    have fY : tabVal Y.t 3 (deg T v) (wnum (T.word v u)) ≤ sY v := by rw [cap.deg]; exact hY.fw v u e
    have fZ : tabVal Z.t 3 (deg T v) (wnum (T.word v u)) ≤ sZ v := by rw [cap.deg]; exact hZ.fw v u e
    have E := en (T.word v u) (by rw [word_length cap]; exact (I.reg v).1) (by rw [word_length cap]; exact (I.reg v).2) (word_deg I cap v u)
    unfold Entry at E
    rw [word_length cap, word_count cap r e] at E
    dsimp only at E
    have := one sumX v; have := one sumY v; have := one sumZ v
    rcases E with E | E | E | ⟨E0, E1, E2⟩
    · omega
    · omega
    · omega
    refine ⟨fX, fY, fZ, fun d j hj => vec_le (E0 d j hj) (Nat.mul_le_mul_left _ fX) fX fY fZ, fun j hj k => vec_le (E1 j hj k) ?_ fX fY fZ,
      fun j hj => vec_le (E2 j hj) ?_ fX fY fZ⟩
    · split_ifs
      · exact le_rfl
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ fX)
    · split_ifs
      · exact le_rfl
      · exact fX
  refine ⟨d0, t0, t1, t2, ⟨_, hc, hB, fun j hj => ?_⟩, fun j hj u e => ?_, fun j hj v u e0 e => ?_, fun j hj v u e => ?_⟩
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    exacts [sumW, sumX, sumY, sumZ]
  · obtain ⟨-, -, -, k, -⟩ := key v0 u e
    have := k d0 j hj
    rw [d0] at this
    have w := letters_word cap v0 u
    rw [d0] at w
    rw [w]
    refine vec_le this ?_ le_rfl le_rfl le_rfl
    unfold sW; rw [if_pos rfl]
  · obtain ⟨-, -, -, -, k, -⟩ := key v u e
    have pos : 0 < k7 T v := card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩
    rw [letters_word cap]
    refine vec_le (k j hj pos) ?_ le_rfl le_rfl le_rfl
    unfold sW
    split_ifs
    all_goals first | exact Nat.zero_le _ | exact le_rfl | exact Nat.div_le_self _ _
  · obtain ⟨-, -, -, -, -, k⟩ := key v u e
    rw [letters_word cap]
    refine vec_le (k j hj) ?_ le_rfl le_rfl le_rfl
    by_cases c : deg T v = 7 ∨ k7 T v ≠ 0
    · rw [if_pos c]; exact Nat.zero_le _
    · rw [if_neg c]
      rw [not_or, not_not] at c
      have ne : v ≠ v0 := fun h => c.1 (h ▸ d0)
      have ed : ¬T.edge v v0 := fun e0 => (card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩ : 0 < k7 T v).ne' c.2
      unfold sW; rw [if_neg ne, if_neg c.1, if_neg ed, if_pos c.2]

/-! ## The roots -/

theorem cover7_ok {s : ℕ → Label → ℕ} {v0 u : Label} {R : List (List ℕ)} (ok : cover7 C N R = true) (I : Ctx T z0 free0) (cap : Gen.Cap T) (K : Slk T s v0 C)
    (e : T.edge v0 u) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) : ∃ r ∈ R, T.word v0 u ∈ imgs r := by
  set l := T.word v0 u with hl
  have len : l.length = 7 := (word_length cap v0 u).trans K.d0
  have hd := word_deg I cap v0 u
  obtain ⟨g, m⟩ := and_iff.mp ok
  have gr (r) (hr : r ∈ R) : r.length = 6 + 1 ∧ ∀ p ∈ r, 4 ≤ p ∧ p ≤ 7 := by
    obtain ⟨g1, g2⟩ := and_iff.mp (List.all_eq_true.mp g r hr)
    refine ⟨Nat.eq_of_beq_eq_true g1, fun p hp => ?_⟩
    have := and_iff.mp (List.all_eq_true.mp g2 p hp)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  obtain ⟨M, H, hM⟩ := marks_sound (h := 6) (P := fun i => ∃ r ∈ R, ∃ x ∈ imgs r, nm4 x = i) m
    (fun r hr => ⟨(gr r hr).1, (gr r hr).2, fun x hx => ⟨r, hr, x, hx, rfl⟩⟩) (by simp)
  have k := allw_sound l [] 0 0 (by rw [len]; exact H) hd
  rw [List.append_nil, excess_reverse, Bool.or_eq_true, Bool.or_eq_true] at k
  rcases k with k | k | k
  · have b : M.testBit (nm4 l) = true := by
      have := Nat.eq_of_beq_eq_true k
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]; exact this
    obtain ⟨r, hr, x, hx, e⟩ := hM _ b
    obtain ⟨x1, x2⟩ := mem_imgs hx
    have xl : ∀ p ∈ x, 4 ≤ p ∧ p ≤ 7 := fun p hp => (gr r hr).2 p (x2 p hp)
    obtain ⟨-, e⟩ := nm4_inj x l 0 0 (by rw [x1, len]; exact (gr r hr).1) xl hd e
    exact ⟨r, hr, e ▸ hx⟩
  · exfalso
    obtain ⟨B, hc, hB, sum⟩ := K.bud
    have w := letters_word cap v0 u
    rw [K.d0] at w
    have z := lanes_ok (β := fun j => tabVal4 C.t0 3 7 (wnum l) j) (fun j hj => by
      have := K.le0 j hj u e
      rw [w] at this
      exact this.trans ((single_le_sum (f := s j) (fun _ _ => Nat.zero_le _) (mem_univ v0)).trans (sum j hj))) hB hc
    rw [← ent4_eq C.t0 (by norm_num) le_rfl] at z
    have k : (!Nat.beq (Nat.land (Nat.add (ent4 C.t0 (192 + 8 * 7) (8 * wnum l)) C.c) H4) 0) = true := k
    rw [z] at k; exact absurd k (by decide)
  · have : excess N l = false := by
      rw [Bool.eq_false_iff]
      intro k
      exact absurd (not_excess I cap hN ⟨v0, u, e, rfl⟩) (by rw [← hl, k]; simp)
    rw [this] at k; exact absurd k (by simp)

/-- the search with further valid tables `D` -/
def SearchV (D : List Gen.Cls) (J : List ℕ → ℕ → Bool) (C0 : Gen.Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas) (s : Label → ℕ), Input T s C0 N → (∀ E ∈ D, Valid T E) → Never J T → Never J (Gen.flip T) → False

/-- **The search of a class from a vertex of degree 7** -/
theorem roots_ok {D : List Gen.Cls} {J : List ℕ → ℕ → Bool} {R : List (List ℕ)} (tab : tabChk4 C = true) (der : derOK C (cn N 7) X Y Z = true)
    (hY : Y ∈ X :: D) (hZ : Z ∈ X :: D) (cl : Shuts C J N R) (cm : cover7 C N R = true) (n0 : 0 < cn N 7) : SearchV D J X N := by
  intro T s I val no no2
  have cap := I.cap
  have I0 : Ctx T z0 free0 := ⟨I.sphere, I.pure, I.conn, I.ctx.reg, by simp [z0]⟩
  have val : ∀ E ∈ X :: D, Valid T E := fun E hE => (List.mem_cons.mp hE).elim (fun e => e ▸ ⟨s, I.both, I.sum⟩) (val E)
  obtain ⟨sY, bY, sumY⟩ := val Y hY
  obtain ⟨sZ, bZ, sumZ⟩ := val Z hZ
  obtain ⟨v0, d0, sumW⟩ := pick (T := T) s (I.cnt 7 (by norm_num) le_rfl) n0
  have K := slk_of I0 cap d0 tab der I.both bY bZ I.sum sumY sumZ (sumW.trans I.sum)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v0).card by rw [← cap.deg]; omega)
  have e : T.edge v0 u := mem_nbr.mp hu
  obtain ⟨r, hr, h⟩ := cover7_ok cm I0 cap K e I.cnt
  rcases Has.imgs I0 h ⟨u, e, rfl⟩ with h | h
  · exact cl r hr T _ v0 I0 cap K I.cnt no h
  · have I1 : ∀ s', Ctx T s' ⟨∑ v, s' v, .row 0⟩ := fun s' => ⟨I.sphere, I.pure, I.conn, I.ctx.reg, le_rfl⟩
    have K2 := slk_of (T := Gen.flip T) I0.flip I.flip.cap d0 tab der (Both.flip I.ctx I.both) (Both.flip (I1 _) bY) (Both.flip (I1 _) bZ) I.sum sumY sumZ
      (show ∑ v, sW T s (cn N 7) v0 v ≤ X.B from sumW.trans I.sum)
    exact cl r hr (Gen.flip T) _ v0 I0.flip I.flip.cap K2 I.flip.cnt no2 h

/-! ## The class -/

theorem flip2 (T : Atlas) (s : Label → ℕ) {C : Gen.Cls} {N : List ℕ} (I : Input T s C N) {H : ℕ → ℕ → Bool} {D : List Gen.Cls} {HH nH : ℕ}
    (h : SearchV D (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) C N) (good : goodHulls HH nH 0 = true) (val : ∀ E ∈ D, Valid T E)
    (no : ∀ F D, H F D = true → darts 38 F 0 = true → ¬Fit T F ∧ ¬Fit (Gen.flip T) F) : ∃ k < nH, Fit T (hullAt HH k) ∨ Fit (Gen.flip T) (hullAt HH k) := by
  have s1 := sumJ_ok I.cap I.sphere.toRegular I.ctx.reg val
  have s2 := sumJ_ok (T := Gen.flip T) I.flip.cap I.flip.sphere.toRegular I.flip.ctx.reg fun C hC => Valid.flip I (val C hC)
  exact list_ok good I.ctx fun a b => h T s I val (s1.or ((nineJ_ok fun F D e g => (no F D e g).1).or a)) (s2.or ((nineJ_ok fun F D e g => (no F D e g).2).or b))

/-- **A searched class**; the same form as `T21.Gen.search_nine` -/
theorem search_nine (h07 : Known) {H : ℕ → ℕ → Bool} {HH nH n5 n6 a b B : ℕ} {n K : ℕ → ℕ} {C : T21.Cls.CD} {O : List ℕ} {t : Tr} {D : List Gen.Cls}
    (h : SearchV D (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) ⟨B, t⟩ [a, n5, n6, b]) (good : goodHulls HH nH 0 = true)
    (S : Slack C O n K a b B t) (e1 : n5 = n 1) (e2 : n6 = n 2) (no : None9 H)
    (val : ∀ E ∈ D, ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b → Valid A.atlas E) :
    Among HH nH a b := fun Y hY A h7 ha hb => by
  subst e1 e2
  exact flip2 _ _ (S.input h07 hY A h7 ha hb) h good (fun E hE => val E hE Y hY A h7 ha hb) (no Y hY A (fun v => (h7 v).trans (by norm_num)))

end T21.GenW
#print axioms T21.GenW.roots_ok
#print axioms T21.GenW.search_nine
