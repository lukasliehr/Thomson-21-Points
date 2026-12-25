import T21.HullCertBits
import T21.HullCertTab

/-! # Numbers with equal lanes, and the arithmetic of the compact test in lanes -/
namespace T21.HC9
open Finset
open T21.HC1 (bt bt_lt test_bt bt_bt)

/-- the number with the lanes `a 0, ..., a (n-1)` of `w` bits -/
def la (w : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => la w a n + a n * 2 ^ (w * n)
/-- `t` in front of the lanes `a` -/
def tl (t : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => t
  | i + 1 => a i

section lanes
variable {w : ℕ} {a b : ℕ → ℕ}
theorem la_sum (w : ℕ) (a : ℕ → ℕ) : ∀ n, la w a n = ∑ i ∈ range n, a i * 2 ^ (w * i)
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← la_sum w a n]; rfl
theorem la_congr {n : ℕ} (h : ∀ i < n, a i = b i) : la w a n = la w b n := by
  rw [la_sum, la_sum]; exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem la_add (w : ℕ) (a b : ℕ → ℕ) (n : ℕ) : la w a n + la w b n = la w (fun i => a i + b i) n := by
  simp only [la_sum, ← sum_add_distrib, add_mul]
theorem la_mul (w c : ℕ) (a : ℕ → ℕ) (n : ℕ) : c * la w a n = la w (fun i => c * a i) n := by
  simp only [la_sum, mul_sum, mul_assoc]
theorem la_sub {n : ℕ} (h : ∀ i < n, b i ≤ a i) : la w a n - la w b n = la w (fun i => a i - b i) n := by
  have : la w (fun i => a i - b i) n + la w b n = la w a n := by
    rw [la_add]; exact la_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega
theorem la_zero (w n : ℕ) : la w (fun _ => 0) n = 0 := by simp [la_sum]
theorem la_cons (w : ℕ) (a : ℕ → ℕ) (n : ℕ) : la w a (n + 1) = a 0 + 2 ^ w * la w (fun i => a (i + 1)) n := by
  rw [la_sum, sum_range_succ', la_sum, mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by rw [mul_add, pow_add, mul_one]; ring
theorem la_tl (w t : ℕ) (a : ℕ → ℕ) (n : ℕ) : la w (tl t a) (n + 1) = t + 2 ^ w * la w a n := la_cons w (tl t a) n
theorem la_lt : ∀ {n : ℕ}, (∀ i < n, a i < 2 ^ w) → la w a n < 2 ^ (w * n)
  | 0, _ => by simp [la]
  | n + 1, h => by
    have h1 := la_lt (n := n) fun i hi => h i (by omega)
    have h2 : a n + 1 ≤ 2 ^ w := h n (by omega)
    calc la w a (n + 1) < 2 ^ (w * n) + a n * 2 ^ (w * n) := Nat.add_lt_add_right h1 _
      _ = (a n + 1) * 2 ^ (w * n) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (w * (n + 1)) := by rw [mul_add, mul_one, pow_add, mul_comm]
theorem la_le {n : ℕ} (h : ∀ i < n, a i ≤ b i) : la w a n ≤ la w b n := by
  rw [la_sum, la_sum]; exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))
theorem bt_high (r X w u : ℕ) {k : ℕ} (h : r < 2 ^ k) : bt (r + 2 ^ k * X) (k + w) u = bt X w u := by
  rw [bt, bt, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
theorem bt_low (r X : ℕ) {k : ℕ} (h : r < 2 ^ k) : bt (r + 2 ^ k * X) 0 k = r := by
  rw [bt, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem la_bt : ∀ {i n : ℕ} {a : ℕ → ℕ}, (∀ j < n, a j < 2 ^ w) → i < n → ∀ X, bt (la w a n + 2 ^ (w * n) * X) (w * i) w = a i
  | _, 0, _, _, h, _ => absurd h (by omega)
  | 0, n + 1, a, h, _, X => by
    rw [la_cons, mul_add, mul_one, Nat.add_comm (w * n), pow_add, mul_assoc, add_assoc, ← mul_add, mul_zero]
    exact bt_low _ _ (h 0 (by omega))
  | i + 1, n + 1, a, h, hi, X => by
    rw [la_cons, show w * (n + 1) = w + w * n by ring, pow_add, mul_assoc, add_assoc, ← mul_add, show w * (i + 1) = w + w * i by ring, bt_high _ _ _ _ (h 0 (by omega))]
    exact la_bt (a := fun j => a (j + 1)) (fun j hj => h (j + 1) (by omega)) (by omega) X
theorem la_bt' {i n : ℕ} (h : ∀ j < n, a j < 2 ^ w) (hi : i < n) : bt (la w a n) (w * i) w = a i := by
  have := la_bt h hi 0; rwa [mul_zero, add_zero] at this
theorem bt_mod (V s : ℕ) {u w : ℕ} (h : u ≤ w) : bt V s u = bt V s w % 2 ^ u := by
  rw [bt, bt, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]
/-- the first `u` bits of a lane -/
theorem la_part {i n u : ℕ} (h : ∀ j < n, a j < 2 ^ w) (hi : i < n) (hu : u ≤ w) : bt (la w a n) (w * i) u = a i % 2 ^ u := by
  rw [bt_mod _ _ hu, la_bt' h hi]
theorem la_split (w V : ℕ) : ∀ n, V = la w (fun i => bt V (w * i) w) n + 2 ^ (w * n) * (V / 2 ^ (w * n))
  | 0 => by simp [la]
  | n + 1 => by
    have h := la_split w V n
    have e : V / 2 ^ (w * n) = bt V (w * n) w + 2 ^ w * (V / 2 ^ (w * (n + 1))) := by
      rw [bt, mul_add, mul_one, pow_add, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ _).symm
    conv_lhs => rw [h, e]
    show _ = la w _ n + bt V (w * n) w * 2 ^ (w * n) + _
    rw [mul_add w n 1, mul_one, pow_add]; ring
theorem la_of {V n : ℕ} (h : V < 2 ^ (w * n)) : V = la w (fun i => bt V (w * i) w) n := by
  have := la_split w V n; rwa [Nat.div_eq_of_lt h, mul_zero, add_zero] at this
theorem la_ext {n : ℕ} (ha : ∀ i < n, a i < 2 ^ w) (hb : ∀ i < n, b i < 2 ^ w) (e : la w a n = la w b n) {i : ℕ} (hi : i < n) : a i = b i := by
  rw [← la_bt' ha hi, e, la_bt' hb hi]
theorem and_split {r s k : ℕ} (hr : r < 2 ^ k) (hs : s < 2 ^ k) (X Y : ℕ) : (r + 2 ^ k * X) &&& (s + 2 ^ k * Y) = (r &&& s) + 2 ^ k * (X &&& Y) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, add_comm r, add_comm s, add_comm (r &&& s), Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hs,
    Nat.testBit_two_pow_mul_add _ (lt_of_le_of_lt Nat.and_le_left hr)]
  split <;> rw [Nat.testBit_and]
/-- a mask in lanes takes the lanes one by one -/
theorem la_and : ∀ {n : ℕ} {a m : ℕ → ℕ} (X : ℕ), (∀ i < n, a i < 2 ^ w) → (∀ i < n, m i < 2 ^ w) →
    (la w a n + 2 ^ (w * n) * X) &&& la w m n = la w (fun i => a i &&& m i) n
  | 0, _, _, X, _, _ => by simp [la]
  | n + 1, a, m, X, ha, hm => by
    rw [la_cons, la_cons, la_cons, show w * (n + 1) = w + w * n by ring, pow_add, mul_assoc, add_assoc, ← mul_add,
      and_split (ha 0 (by omega)) (hm 0 (by omega)), la_and X (fun i hi => ha (i + 1) (by omega)) (fun i hi => hm (i + 1) (by omega))]
theorem la_and' {n : ℕ} {m : ℕ → ℕ} (ha : ∀ i < n, a i < 2 ^ w) (hm : ∀ i < n, m i < 2 ^ w) : la w a n &&& la w m n = la w (fun i => a i &&& m i) n := by
  have := la_and 0 ha hm; rwa [mul_zero, add_zero] at this
theorem and_la (V : ℕ) {n : ℕ} {m : ℕ → ℕ} (hm : ∀ i < n, m i < 2 ^ w) : V &&& la w m n = la w (fun i => bt V (w * i) w &&& m i) n := by
  conv_lhs => rw [la_split w V n]
  exact la_and _ (fun i _ => bt_lt _ _ _) hm
theorem la_div {k n : ℕ} (h : ∀ i < n, 2 ^ k ∣ a i) : la w a n / 2 ^ k = la w (fun i => a i / 2 ^ k) n := by
  rw [← la_congr fun i hi => Nat.mul_div_cancel' (h i hi), ← la_mul, Nat.mul_div_cancel_left _ (by positivity)]
theorem la_div' {k n : ℕ} (h : ∀ i < n, a i = 2 ^ k * b i) : la w a n / 2 ^ k = la w b n := by
  rw [la_congr h, ← la_mul, Nat.mul_div_cancel_left _ (by positivity)]
theorem and_hi {r k : ℕ} (hr : r < 2 ^ k) (X Y : ℕ) : (r + 2 ^ k * X) &&& (2 ^ k * Y) = 2 ^ k * (X &&& Y) := by
  have := and_split hr (by positivity : 0 < 2 ^ k) X Y
  rwa [zero_add, Nat.and_zero, zero_add] at this
/-- the sum of the lanes modulo `2^w - 1` -/
theorem la_mod (w : ℕ) (a : ℕ → ℕ) (n : ℕ) : la w a n % (2 ^ w - 1) = (∑ i ∈ range n, a i) % (2 ^ w - 1) := by
  have h : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr dvd_rfl).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := (h.pow n).mul_left (a n)
    rw [one_pow, mul_one, ← pow_mul] at t
    rw [sum_range_succ]
    exact Nat.ModEq.add ih t
theorem la_regroup (f : ℕ → ℕ) : ∀ n, la 8 f (3 * n) = la 24 (fun i => f (3 * i) + 2 ^ 8 * f (3 * i + 1) + 2 ^ 16 * f (3 * i + 2)) n
  | 0 => rfl
  | n + 1 => by
    show la 8 f (3 * n) + f (3 * n) * 2 ^ (8 * (3 * n)) + f (3 * n + 1) * 2 ^ (8 * (3 * n + 1)) + f (3 * n + 2) * 2 ^ (8 * (3 * n + 2)) = la 24 _ n + _ * 2 ^ (24 * n)
    rw [la_regroup f n, show 8 * (3 * n + 1) = 24 * n + 8 by ring, show 8 * (3 * n + 2) = 24 * n + 16 by ring, show 8 * (3 * n) = 24 * n by ring, pow_add, pow_add]
    ring
end lanes

/-! ### The tag -/
theorem tag_eq (D A : ℕ) : tag D A = D % 65521 + 2 ^ 24 * A := by
  show A <<< 24 + D % 65521 = _; rw [Nat.shiftLeft_eq]; ring
theorem tag_lt (D : ℕ) : D % 65521 < 65521 := Nat.mod_lt _ (by norm_num)
theorem tag_la (D : ℕ) (a : ℕ → ℕ) (n : ℕ) : tag D (la 24 a n) = la 24 (tl (D % 65521) a) (n + 1) := by rw [tag_eq, la_tl]
theorem tag_bt (D A i s u : ℕ) : bt (tag D A) (24 * (i + 1) + s) u = bt A (24 * i + s) u := by
  rw [tag_eq, show 24 * (i + 1) + s = 24 + (24 * i + s) by ring]
  exact bt_high _ _ _ _ ((tag_lt D).trans (by norm_num))
theorem tl_lt {t u n : ℕ} {a : ℕ → ℕ} (h0 : t < u) (h : ∀ i < n, a i < u) : ∀ i < n + 1, tl t a i < u
  | 0, _ => h0
  | i + 1, hi => h i (by omega)

/-! ### Places of the edges -/
theorem c256 : (8863311988776343766221405031466191260773973520988998824034691450970501702221759532468102211816182546327258271353099862226564928955997200416105000627949243219348210298595207094518884152311916708883084563095552135477001091700129491623950095056591085487144589286446790559838240768 : ℕ) = la 24 (tl 0 fun _ => 256) 39 := by decide +kernel
theorem pos_lane : ∀ x < 512, x &&& ((x &&& 256) - (x &&& 256) / 2 ^ 8) = x - 256 := by decide +kernel
theorem and256 : ∀ x < 512, x &&& 256 = 0 ∨ x &&& 256 = 256 := by decide +kernel
theorem pos_la {b c : ℕ → ℕ} {t : ℕ} (hb : ∀ i < 38, b i < 256) (hc : ∀ i < 38, c i < 256) :
    pos (la 24 (tl t b) 39) (la 24 (tl t c) 39) = la 24 (tl 0 fun i => b i - c i) 39 := by
  have Z : la 24 (tl t b) 39 + 8863311988776343766221405031466191260773973520988998824034691450970501702221759532468102211816182546327258271353099862226564928955997200416105000627949243219348210298595207094518884152311916708883084563095552135477001091700129491623950095056591085487144589286446790559838240768 - la 24 (tl t c) 39 = la 24 (tl 0 fun i => b i + 256 - c i) 39 := by
    rw [c256, la_add, la_sub]
    · refine la_congr fun i _ => ?_
      rcases i with _ | i
      · simp only [tl]; omega
      · simp only [tl]
    · intro i hi; rcases i with _ | i
      · simp only [tl]; omega
      · have := hc i (by omega); simp only [tl]; omega
  have sm : ∀ i < 39, tl 0 (fun i => b i + 256 - c i) i < 512 := tl_lt (n := 38) (by norm_num) fun i hi => by have := hb i hi; omega
  have sm' : ∀ i < 39, tl 0 (fun i => b i + 256 - c i) i < 2 ^ 24 := fun i hi => (sm i hi).trans (by norm_num)
  show (la 24 (tl t b) 39 + 8863311988776343766221405031466191260773973520988998824034691450970501702221759532468102211816182546327258271353099862226564928955997200416105000627949243219348210298595207094518884152311916708883084563095552135477001091700129491623950095056591085487144589286446790559838240768 - la 24 (tl t c) 39) &&& (((la 24 (tl t b) 39 + 8863311988776343766221405031466191260773973520988998824034691450970501702221759532468102211816182546327258271353099862226564928955997200416105000627949243219348210298595207094518884152311916708883084563095552135477001091700129491623950095056591085487144589286446790559838240768 - la 24 (tl t c) 39) &&& 8863311988776343766221405031466191260773973520988998824034691450970501702221759532468102211816182546327258271353099862226564928955997200416105000627949243219348210298595207094518884152311916708883084563095552135477001091700129491623950095056591085487144589286446790559838240768) -
    ((la 24 (tl t b) 39 + 8863311988776343766221405031466191260773973520988998824034691450970501702221759532468102211816182546327258271353099862226564928955997200416105000627949243219348210298595207094518884152311916708883084563095552135477001091700129491623950095056591085487144589286446790559838240768 - la 24 (tl t c) 39) &&& 8863311988776343766221405031466191260773973520988998824034691450970501702221759532468102211816182546327258271353099862226564928955997200416105000627949243219348210298595207094518884152311916708883084563095552135477001091700129491623950095056591085487144589286446790559838240768) >>> 8) = _
  rw [Z, c256, la_and' sm' (tl_lt (n := 38) (by norm_num) fun i _ => by norm_num)]
  have M : la 24 (fun i => tl 0 (fun i => b i + 256 - c i) i &&& tl 0 (fun _ => 256) i) 39 = la 24 (fun i => tl 0 (fun i => b i + 256 - c i) i &&& 256) 39 :=
    la_congr fun i _ => by
      rcases i with _ | i
      · simp only [tl, Nat.zero_and]
      · simp only [tl]
  have le (x : ℕ) : x &&& 256 ≤ 256 := Nat.and_le_right
  rw [M, Nat.shiftRight_eq_div_pow, la_div, la_sub, la_and' sm']
  · refine la_congr fun i hi => (pos_lane _ (sm i hi)).trans ?_
    rcases i with _ | i
    · simp only [tl]
    · simp only [tl]; omega
  · intro i hi; have := le (tl 0 (fun i => b i + 256 - c i) i); omega
  · intro i _; exact Nat.div_le_self _ _
  · intro i hi; rcases and256 _ (sm i hi) with h | h <;> rw [h] <;> norm_num

/-- place of an edge from `8 b` and `8 c` -/
def ad (b c : ℕ) : ℕ := 128 * b + 4 * c - 124 * (b - c)
theorem addr_la {b c : ℕ → ℕ} {t : ℕ} (ht : t < 65521) (hb : ∀ i < 38, b i < 256) (hc : ∀ i < 38, c i < 256) :
    addr (la 24 (tl t b) 39) (la 24 (tl t c) 39) = la 24 (tl (132 * t) fun i => ad (b i) (c i)) 39 := by
  show 128 * la 24 (tl t b) 39 + 4 * la 24 (tl t c) 39 - 124 * pos (la 24 (tl t b) 39) (la 24 (tl t c) 39) = _
  rw [pos_la hb hc, la_mul, la_mul, la_mul, la_add, la_sub]
  · refine la_congr fun i _ => ?_
    rcases i with _ | i
    · simp only [tl]; omega
    · rfl
  · intro i _; rcases i with _ | i
    · simp [tl]
    · simp only [tl]; omega
/-- the place that the program reads -/
theorem addr_bt {b c : ℕ → ℕ} {t : ℕ} (ht : t < 65521) (hb : ∀ i < 38, b i ≤ 168) (hc : ∀ i < 38, c i ≤ 168) {i : ℕ} (hi : i < 38) :
    bt (addr (la 24 (tl t b) 39) (la 24 (tl t c) 39)) (24 * (i + 1)) 16 = ad (b i) (c i) := by
  have s (j : ℕ) (hj : j < 38) : ad (b j) (c j) < 65536 := by have := hb j hj; have := hc j hj; unfold ad; omega
  rw [addr_la ht (fun i hi => (hb i hi).trans_lt (by norm_num)) (fun i hi => (hc i hi).trans_lt (by norm_num)),
    la_part (tl_lt (n := 38) (by omega) fun j hj => (s j hj).trans (by norm_num)) (by omega) (by norm_num)]
  exact Nat.mod_eq_of_lt (s i hi)

/-! ### Labels of the corners -/
theorem c8 : (418994022784696050455422215085122688985263748920589307535245306339937601073789648482987258137737965705079861160799119438477298867047352213348628182335496 : ℕ) = la 24 (fun _ => 8) 22 := by decide +kernel
/-- lanes of `steps` -/
def gg (r : ℕ → ℕ) (i : ℕ) : ℕ := (if i < 21 then r i else 0) + 8 - tl 0 r i
theorem steps_la {r : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) : steps (la 24 r 21) = la 24 (gg r) 22 := by
  show la 24 r 21 + 418994022784696050455422215085122688985263748920589307535245306339937601073789648482987258137737965705079861160799119438477298867047352213348628182335496 - la 24 r 21 <<< 24 = _
  have e1 : la 24 r 21 = la 24 (fun i => if i < 21 then r i else 0) 22 := by
    show _ = la 24 (fun i => if i < 21 then r i else 0) 21 + _ * _
    simp only [lt_irrefl, if_false, zero_mul, add_zero]; exact la_congr fun i hi => by simp only [if_pos hi]
  have e2 : la 24 r 21 <<< 24 = la 24 (tl 0 r) 22 := by rw [Nat.shiftLeft_eq, la_tl]; ring
  rw [e2, e1, c8, la_add, la_sub]
  · rfl
  · intro i hi; rcases i with _ | i
    · simp [tl]
    · have := hr i (by omega); simp only [tl]; omega
theorem gg_le {r : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) (i : ℕ) : gg r i ≤ 16 := by
  unfold gg; split
  · have := hr i (by assumption); omega
  · omega
theorem gg_bt {r : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) (D : ℕ) {v : ℕ} (hv : v < 22) : bt (tag D (steps (la 24 r 21))) (24 * (v + 1)) 5 = gg r v := by
  have g := gg_le hr
  rw [steps_la hr, tag_la, la_part (tl_lt (n := 22) ((tag_lt D).trans (by norm_num)) fun i _ => (g i).trans_lt (by norm_num)) (by omega) (by norm_num)]
  exact Nat.mod_eq_of_lt ((g v).trans_lt (by norm_num))
theorem gg_sum {r : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) : ∀ y < 21, ∑ v ∈ range (y + 1), gg r v = r y + 8 * (y + 1)
  | 0, _ => by simp [gg, tl]
  | y + 1, h => by
    rw [sum_range_succ, gg_sum hr y (by omega), gg, if_pos h]
    have := hr y (by omega); simp only [tl]; omega
theorem gg_sum' {r : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) {y : ℕ} (h1 : 1 ≤ y) (h2 : y ≤ 21) : ∑ v ∈ range 21, gg r v * (if v < y then 128 else 0) = 128 * (r (y - 1) + 8 * y) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← gg_sum hr z (by omega), mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · have := mem_range.mp hv; exact mem_range.mpr (by omega)
  · have := mem_sdiff.mp hv
    rw [if_neg fun h => this.2 (mem_range.mpr h), mul_zero]
  · rw [if_pos (mem_range.mp hv)]; ring

theorem c127 : (17243268313130916130542201562057575314713865300416133448708275272157085535296490547433164622727037984960405514060072927480794738301039748705470266496288217373560940293195949976087892432510470476815986306822788675659957404465130692018812446090253944393916615119959599989358463 : ℕ) = la 8 (fun _ => 127) 114 := by decide +kernel
theorem cO64 : (2504583917847491528353095169301130749574840797409201620709078892470226687835562749220339407677033036661135619569182739129690902573670392044849156766475082566676085550369989868571027728871357474111564996699035512462219056257406582448801700729032839727067759569412713464021783137360651017519104 : ℕ) = 2 ^ 64 * la 8 (fun _ => 1) 114 := by decide +kernel
theorem cT64 : (320586741484478915629196181670544735945579622068377807450762098236189016042952031900203444182660228692625359304855390608600435529429810181740692066108810568534538950447358703177091549295533756686280319577476545595164039200948042553446617693316203485064673224884827323394788241582163330242445312 : ℕ) = 2 ^ 64 * la 8 (fun _ => 128) 114 := by decide +kernel
theorem tagY_eq {y : ℕ → ℕ} (D : ℕ) : ∃ t < 2 ^ 64, tagY D (la 8 (fun j => 8 * y j) 114) = t + 2 ^ 64 * la 8 (fun j => y j + 127) 114 := by
  refine ⟨D % 18446744073709551557, (Nat.mod_lt _ (by norm_num)).trans (by norm_num), ?_⟩
  show (la 8 (fun j => 8 * y j) 114 >>> 3 + 17243268313130916130542201562057575314713865300416133448708275272157085535296490547433164622727037984960405514060072927480794738301039748705470266496288217373560940293195949976087892432510470476815986306822788675659957404465130692018812446090253944393916615119959599989358463) <<< 64 + D % 18446744073709551557 = _
  rw [← la_mul 8 8 y, c127, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show 8 * la 8 y 114 / 2 ^ 3 = la 8 y 114 by omega, la_add]; ring
theorem byte_lane : ∀ y < 22, ∀ v < 21, (y + 127 - v) &&& 128 = if v < y then 128 else 0 := by decide +kernel
set_option maxRecDepth 4000 in
theorem climb_la {y : ℕ → ℕ} (hy : ∀ j < 114, y j ≤ 21) {G t : ℕ} (ht : t < 2 ^ 64) {g : ℕ → ℕ} (hg : ∀ v < 21, bt G (24 * (v + 1)) 5 = g v) :
    ∀ n ≤ 21, climb G (t + 2 ^ 64 * la 8 (fun j => y j + 127) 114) n = 2 ^ 64 * la 8 (fun j => ∑ v ∈ range n, g v * (if v < y j then 128 else 0)) 114
  | 0, _ => by simp only [range_zero, sum_empty, la_zero]; rfl
  | n + 1, hn => by
    show climb G _ n + Nat.land (Nat.shiftRight G (24 * (n + 1))) 31 * ((t + 2 ^ 64 * la 8 (fun j => y j + 127) 114 - n * 2504583917847491528353095169301130749574840797409201620709078892470226687835562749220339407677033036661135619569182739129690902573670392044849156766475082566676085550369989868571027728871357474111564996699035512462219056257406582448801700729032839727067759569412713464021783137360651017519104) &&& 320586741484478915629196181670544735945579622068377807450762098236189016042952031900203444182660228692625359304855390608600435529429810181740692066108810568534538950447358703177091549295533756686280319577476545595164039200948042553446617693316203485064673224884827323394788241582163330242445312) = _
    rw [climb_la hy ht hg n (by omega), HC1.fld_eq G _ 5 (by norm_num : 31 = 2 ^ 5 - 1), hg n (by omega), cO64, cT64]
    have e : t + 2 ^ 64 * la 8 (fun j => y j + 127) 114 - n * (2 ^ 64 * la 8 (fun _ => 1) 114) = t + 2 ^ 64 * la 8 (fun j => y j + 127 - n) 114 := by
      have a : la 8 (fun j => y j + 127) 114 = la 8 (fun j => y j + 127 - n) 114 + n * la 8 (fun _ => 1) 114 := by
        rw [la_mul, la_add]; exact la_congr fun j _ => by omega
      rw [a, mul_add, ← add_assoc, show n * (2 ^ 64 * la 8 (fun _ => 1) 114) = 2 ^ 64 * (n * la 8 (fun _ => 1) 114) by ring, Nat.add_sub_cancel]
    have f : (t + 2 ^ 64 * la 8 (fun j => y j + 127 - n) 114) &&& (2 ^ 64 * la 8 (fun _ => 128) 114) = 2 ^ 64 * la 8 (fun j => if n < y j then 128 else 0) 114 := by
      rw [and_hi ht, la_and' (fun j hj => by have := hy j hj; show _ < 256; omega) (fun _ _ => by norm_num)]
      congr 1; exact la_congr fun j hj => byte_lane _ (by have := hy j hj; omega) _ (by omega)
    rw [e, f, show g n * (2 ^ 64 * la 8 (fun j => if n < y j then 128 else 0) 114) = 2 ^ 64 * (g n * la 8 (fun j => if n < y j then 128 else 0) 114) by ring,
      ← mul_add, la_mul 8 (g n), la_add]
    congr 1; exact la_congr fun j _ => by rw [sum_range_succ]
set_option maxRecDepth 4000 in
theorem corners_la {r y : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) (hy : ∀ j < 114, 1 ≤ y j ∧ y j ≤ 21) (D : ℕ) :
    corners (la 8 (fun j => 8 * y j) 114) (tag D (steps (la 24 r 21))) (tagY D (la 8 (fun j => 8 * y j) 114)) = la 8 (fun j => r (y j - 1)) 114 := by
  obtain ⟨t, ht, e⟩ := tagY_eq (y := y) D
  show climb _ _ 21 >>> 71 - _ = _
  rw [e, climb_la (fun j hj => (hy j hj).2) ht (fun v hv => gg_bt hr D (by omega)) 21 le_rfl,
    la_congr fun j hj => gg_sum' hr (hy j hj).1 (hy j hj).2, ← la_mul, Nat.shiftRight_eq_div_pow,
    show ∀ x, 2 ^ 64 * (128 * x) / 2 ^ 71 = x from fun x => by omega, la_sub fun j _ => by omega]
  exact la_congr fun j _ => by omega

/-! ### Keys -/
theorem cM3 : (6190951905755566269779627931862737467121780049746622441360744264189038683349564344949160384817176414416584841455169857172224388194268476508631138569639932750268986191550647207432578424209670658840158416257858370996779593429618625638971637275482820454387405854496260099 : ℕ) = la 24 (fun _ => 3) 38 := by decide +kernel
theorem cM12 : (24763807623022265079118511727450949868487120198986489765442977056756154733398257379796641539268705657666339365820679428688897552777073906034524554278559731001075944766202588829730313696838682635360633665031433483987118373718474502555886549101931281817549623417985040396 : ℕ) = la 24 (fun _ => 12) 38 := by decide +kernel
theorem cM48 : (99055230492089060316474046909803799473948480795945959061771908227024618933593029519186566157074822630665357463282717714755590211108295624138098217114238924004303779064810355318921254787354730541442534660125733935948473494873898010223546196407725127270198493671940161584 : ℕ) = la 24 (fun _ => 48) 38 := by decide +kernel
/-- the colour behind the side opposite to the corner `x` -/
def oo (D x : ℕ) : ℕ := bt D (24 * (x / 3) + 2 * (x % 3)) 2
theorem oo_lt (D x : ℕ) : oo D x < 4 := bt_lt _ _ 2
theorem and_field (x s w : ℕ) : x &&& (2 ^ s * (2 ^ w - 1)) = 2 ^ s * bt x s w := by
  have h : x % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have := and_split h (by positivity : 0 < 2 ^ s) (x / 2 ^ s) (2 ^ w - 1)
  rw [Nat.mod_add_div, zero_add, Nat.and_zero, zero_add, Nat.and_two_pow_sub_one_eq_mod] at this
  exact this
theorem mask_o (D i : ℕ) : bt D (24 * i) 24 &&& 3 = oo D (3 * i) ∧ bt D (24 * i) 24 &&& 12 = 4 * oo D (3 * i + 1) ∧ bt D (24 * i) 24 &&& 48 = 16 * oo D (3 * i + 2) := by
  have h (s : ℕ) (hs : s + 2 ≤ 24) := and_field (bt D (24 * i) 24) s 2
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by norm_num); rw [bt_bt _ _ _ _ _ (by norm_num)] at this
    rw [oo, show 3 * i / 3 = i by omega, show 3 * i % 3 = 0 by omega]; simpa using this
  · have := h 2 (by norm_num); rw [bt_bt _ _ _ _ _ (by norm_num)] at this
    rw [oo, show (3 * i + 1) / 3 = i by omega, show (3 * i + 1) % 3 = 1 by omega]; simpa using this
  · have := h 4 (by norm_num); rw [bt_bt _ _ _ _ _ (by norm_num)] at this
    rw [oo, show (3 * i + 2) / 3 = i by omega, show (3 * i + 2) % 3 = 2 by omega]; simpa using this
theorem keys_la (R : ℕ → ℕ) (D : ℕ) : keys (la 8 R 114) D = la 24 (fun i => (R (3 * i) + 16 * oo D (3 * i)) + 2 ^ 8 * (R (3 * i + 1) + 16 * oo D (3 * i + 1)) +
    2 ^ 16 * (R (3 * i + 2) + 16 * oo D (3 * i + 2))) 38 := by
  show la 8 R 114 + (16 * (D &&& 6190951905755566269779627931862737467121780049746622441360744264189038683349564344949160384817176414416584841455169857172224388194268476508631138569639932750268986191550647207432578424209670658840158416257858370996779593429618625638971637275482820454387405854496260099) + (1024 * (D &&& 24763807623022265079118511727450949868487120198986489765442977056756154733398257379796641539268705657666339365820679428688897552777073906034524554278559731001075944766202588829730313696838682635360633665031433483987118373718474502555886549101931281817549623417985040396) + 65536 * (D &&& 99055230492089060316474046909803799473948480795945959061771908227024618933593029519186566157074822630665357463282717714755590211108295624138098217114238924004303779064810355318921254787354730541442534660125733935948473494873898010223546196407725127270198493671940161584))) = _
  rw [cM3, cM12, cM48, and_la D fun _ _ => by norm_num, and_la D fun _ _ => by norm_num, and_la D fun _ _ => by norm_num,
    show 114 = 3 * 38 from rfl, la_regroup, la_mul, la_mul, la_mul, la_add, la_add, la_add]
  refine la_congr fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := mask_o D i
  rw [h1, h2, h3]; ring

/-! ### Weights -/
theorem c15 : (785613792721305094603916653284605041847369529226104951628584949387383002013355590905601109008258685697024739676498348947144935375713785400028677841879040 : ℕ) = la 24 (tl 0 fun _ => 15) 22 := by decide +kernel
theorem c1 : (52374252848087006306927776885640336123157968615073663441905663292492200134223706060373407267217245713134982645099889929809662358380919026668578522791936 : ℕ) = la 24 (tl 0 fun _ => 1) 22 := by decide +kernel
theorem c16 : (837988045569392100910844430170245377970527497841178615070490612679875202147579296965974516275475931410159722321598238876954597734094704426697256364670976 : ℕ) = la 24 (tl 0 fun _ => 16) 22 := by decide +kernel
theorem weigh_lane : ∀ r < 9, ∀ k < 8, (r + 15 - k) &&& 16 = 16 * if k < r then 1 else 0 := by decide +kernel
/-- weight of the label `r` minus the weight of the label 0 -/
def ww (dl r : ℕ) : ℕ := ∑ k ∈ range 8, bt dl (32 * k) 32 * if k < r then 1 else 0
theorem weigh_la {r : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) {t : ℕ} (ht : t < 65521) (dl : ℕ) :
    ∀ n ≤ 8, weigh dl (la 24 (tl t r) 22) n = la 24 (tl 0 fun i => ∑ k ∈ range n, bt dl (32 * k) 32 * if k < r i then 1 else 0) 22
  | 0, _ => (la_zero 24 22).symm.trans (la_congr fun i _ => by
      rcases i with _ | i
      · rfl
      · rfl)
  | n + 1, hn => by
    show weigh dl _ n + Nat.land (Nat.shiftRight dl (32 * n)) 4294967295 * (((la 24 (tl t r) 22 + 785613792721305094603916653284605041847369529226104951628584949387383002013355590905601109008258685697024739676498348947144935375713785400028677841879040 - n * 52374252848087006306927776885640336123157968615073663441905663292492200134223706060373407267217245713134982645099889929809662358380919026668578522791936) &&& 837988045569392100910844430170245377970527497841178615070490612679875202147579296965974516275475931410159722321598238876954597734094704426697256364670976) >>> 4) = _
    have s1 : ∀ i < 22, tl t r i + tl 0 (fun _ => 15) i - n * tl 0 (fun _ => 1) i < 2 ^ 24 := fun i hi => by
      rcases i with _ | i
      · simp only [tl]; omega
      · have := hr i (by omega); simp only [tl]; omega
    have s2 : ∀ i < 22, (tl t r i + tl 0 (fun _ => 15) i - n * tl 0 (fun _ => 1) i) &&& tl 0 (fun _ => 16) i = 2 ^ 4 * tl 0 (fun i => if n < r i then 1 else 0) i := fun i hi => by
      rcases i with _ | i
      · simp only [tl, Nat.and_zero, mul_zero]
      · simp only [tl, mul_one]; exact weigh_lane _ (by have := hr i (by omega); omega) _ (by omega)
    have s3 : ∀ i < 22, n * tl 0 (fun _ => 1) i ≤ tl t r i + tl 0 (fun _ => 15) i := fun i _ => by
      rcases i with _ | i
      · simp only [tl]; omega
      · simp only [tl]; omega
    rw [weigh_la hr ht dl n (by omega), HC1.fld_eq dl _ 32 (by norm_num : 4294967295 = 2 ^ 32 - 1), c15, c1, c16, la_mul, la_add, la_sub s3,
      la_and' s1 (tl_lt (n := 21) (by norm_num) fun _ _ => by norm_num), Nat.shiftRight_eq_div_pow, la_div' s2, la_mul, la_add]
    exact la_congr fun i _ => by
      rcases i with _ | i
      · rfl
      · simp only [tl]; rw [sum_range_succ]
theorem weigh_eq {r : ℕ → ℕ} (hr : ∀ i < 21, r i ≤ 8) {t : ℕ} (ht : t < 65521) {dl : ℕ} (hd : ∀ r ≤ 8, ww dl r < 798915) :
    weigh dl (la 24 (tl t r) 22) 8 % 16777215 = ∑ i ∈ range 21, ww dl (r i) := by
  rw [weigh_la hr ht dl 8 le_rfl, show 16777215 = 2 ^ 24 - 1 by norm_num, la_mod, sum_range_succ']
  simp only [tl, add_zero]
  apply Nat.mod_eq_of_lt
  calc ∑ i ∈ range 21, ww dl (r i) ≤ ∑ i ∈ range 21, 798914 := sum_le_sum fun i hi => Nat.le_of_lt_succ (hd _ (hr i (mem_range.mp hi)))
    _ < _ := by simp
end T21.HC9
