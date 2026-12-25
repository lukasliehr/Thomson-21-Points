import T21.GenBank
import T21.GenKernel

/-! # The packed form of a state

`Enc w V`: the number `w` holds the data `V`. The lemmas say how the numbers added in `T21/GenKernel.lean` change `V`. -/

namespace T21.Gen

/-! ## Bytes -/

def byt (w k : ℕ) : ℕ := w / 256 ^ k % 256

theorem pow8 (k : ℕ) : 2 ^ (8 * k) = 256 ^ k := by rw [pow_mul]; norm_num
theorem land255 (x : ℕ) : Nat.land x 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
theorem shr (w k : ℕ) : Nat.shiftRight w (8 * k) = w / 256 ^ k := by
  rw [← pow8]; exact Nat.shiftRight_eq_div_pow w (8 * k)
theorem shl (z k : ℕ) : Nat.shiftLeft z (8 * k) = z * 256 ^ k := by
  rw [← pow8]; exact Nat.shiftLeft_eq z (8 * k)
theorem by_eq (w k : ℕ) : Nat.land (Nat.shiftRight w (8 * k)) 255 = byt w k := by rw [shr, land255, byt]
theorem byt_lt (w k : ℕ) : byt w k < 256 := Nat.mod_lt _ (by norm_num)

theorem byt_add {w z k : ℕ} (h : byt w k + z < 256) (j : ℕ) :
    byt (w + z * 256 ^ k) j = byt w j + if j = k then z else 0 := by
  have p : ∀ i, 0 < 256 ^ i := fun i => pow_pos (by norm_num) i
  have hk : (w + z * 256 ^ k) / 256 ^ k = w / 256 ^ k + z := Nat.add_mul_div_right _ _ (p k)
  rcases lt_trichotomy j k with l | rfl | l
  · obtain ⟨i, rfl⟩ : ∃ i, k = j + 1 + i := ⟨k - j - 1, by omega⟩
    rw [if_neg (by omega), add_zero]
    unfold byt
    rw [show z * 256 ^ (j + 1 + i) = z * 256 ^ i * 256 * 256 ^ j by ring, Nat.add_mul_div_right _ _ (p j), Nat.add_mul_mod_self_right]
  · rw [if_pos rfl]; unfold byt at h ⊢; rw [hk]; omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = k + 1 + i := ⟨j - k - 1, by omega⟩
    rw [if_neg (by omega), add_zero]
    unfold byt at h ⊢
    have e : ∀ u, u / 256 ^ (k + 1 + i) = u / 256 ^ k / 256 / 256 ^ i := fun u => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
    rw [e, e, hk]
    congr 2
    omega

theorem byt_sub {w z k : ℕ} (h : z ≤ byt w k) (j : ℕ) :
    byt (w - z * 256 ^ k) j = byt w j - if j = k then z else 0 := by
  have p : 0 < 256 ^ k := pow_pos (by norm_num) k
  have le : z * 256 ^ k ≤ w := by
    refine le_trans (Nat.mul_le_mul_right _ (h.trans (Nat.mod_le _ _))) (Nat.div_mul_le_self _ _)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [Nat.add_sub_cancel]
  have hk : byt (v + z * 256 ^ k) k = (v / 256 ^ k + z) % 256 := by rw [byt, Nat.add_mul_div_right _ _ p]
  have : byt v k + z < 256 := by
    rw [hk] at h; unfold byt; omega
  rw [byt_add this]; omega

/-- three additions at different places -/
theorem byt_add3 {w x y z i j k : ℕ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hi : byt w i + x < 256) (hj : byt w j + y < 256)
    (hk : byt w k + z < 256) (n : ℕ) : byt (w + x * 256 ^ i + y * 256 ^ j + z * 256 ^ k) n =
      byt w n + (if n = i then x else 0) + (if n = j then y else 0) + (if n = k then z else 0) := by
  have h1 := byt_add hi
  have h2 := byt_add (w := w + x * 256 ^ i) (z := y) (k := j) (by rw [h1, if_neg ij.symm]; exact hj)
  rw [byt_add (by rw [h2, h1, if_neg ik.symm, if_neg jk.symm]; exact hk), h2, h1]

/-! ## The state -/

def code (h : ℕ) : ℕ := if h = 0 then 0 else 192 + 8 * h
/-- the byte that counts the vertices of degree `h` -/
def cnt (h : ℕ) : ℕ := if h = 4 then 0 else 24 + h
theorem cnt_or {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) : h = 4 ∧ cnt h = 0 ∨ 5 ≤ h ∧ cnt h = 24 + h := by
  unfold cnt; split_ifs <;> omega

structure Enc (w : ℕ) (V : View) : Prop where
  n : byt w 704 = 8 * V.n
  n28 : V.n ≤ 21
  n1 : 1 ≤ V.n
  blank : V.Blank
  lab7 : ∀ x, 1 ≤ x → x ≤ 28 → V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7
  lab : ∀ x, 1 ≤ x → x ≤ 28 → byt w x = code (V.lab x)
  q : ∀ h, 4 ≤ h → h ≤ 7 → byt w (cnt h) = 255 - V.q h
  q28 : ∀ h, V.q h ≤ 21
  third : ∀ x y, x ≤ 31 → 1 ≤ y → y ≤ 21 → byt w (32 * y + x) = 8 * V.τ x y
  kn : ∀ x, 1 ≤ x → x ≤ 28 → byt w (704 + x) = if x ≤ V.n then 192 + 8 * V.kn x else 0
  rm : ∀ x, 1 ≤ x → x ≤ 28 → byt w (736 + x) = if x ≤ V.n then 255 - 8 * V.rm x else 0
  rm7 : ∀ x, 1 ≤ x → x ≤ V.n → V.rm x ≤ 7
  mark : ∀ x, 1 ≤ x → x ≤ 28 → byt w (768 + x) = V.mark x
  mark1 : byt w 768 ≠ 0 ∧ ∀ x, 29 ≤ x → x ≤ 31 → byt w (768 + x) ≠ 0
  occ : ∀ x, 1 ≤ x → x ≤ 28 → byt w (800 + x) = if x ≤ V.n then V.occ x else 0

variable {w : ℕ} {V : View} {a b c x y h e1 e2 o r : ℕ}

theorem Enc.one_mark (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h : V.mark x = 0) :
    Enc (w + 1 * 256 ^ (768 + x)) { V with mark := Function.update V.mark x 1 } := by
  have n28 := E.n28
  have k := byt_add (w := w) (z := 1) (k := 768 + x) (by rw [E.mark x x1 (by omega), h]; norm_num)
  have m := E.mark1
  constructor
  · rw [k, if_neg (by omega), add_zero]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy; change V.n < y at hy; obtain ⟨h1, h2, h3⟩ := E.blank y hy
    exact ⟨h1, h2, by simp only [Function.update_of_ne (show y ≠ x by omega)]; exact h3⟩
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h1 h2 h3; rw [k, if_neg (by omega), add_zero]; exact E.third y z h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.rm y h1 h2
  · exact E.rm7
  · intro y h1 h2; rw [k, E.mark y h1 h2]
    by_cases e : y = x
    · subst e; simp [h]
    · rw [if_neg (show 768 + y ≠ 768 + x by omega), add_zero]; simp [e]
  · refine ⟨?_, fun y h1 h2 => ?_⟩
    · rw [k]; omega
    · rw [k]; have := m.2 y h1 h2; omega
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.occ y h1 h2

theorem Enc.one_occ (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h : 1 ≤ V.occ x) :
    Enc (w - 1 * 256 ^ (800 + x)) { V with occ := Function.update V.occ x (V.occ x - 1) } := by
  have n28 := E.n28
  have k := byt_sub (w := w) (z := 1) (k := 800 + x) (by rw [E.occ x x1 (by omega), if_pos x28]; exact h)
  constructor
  · rw [k, if_neg (by omega), tsub_zero]; exact E.n
  · exact E.n28
  · exact E.n1
  · exact E.blank
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h1 h2 h3; rw [k, if_neg (by omega), tsub_zero]; exact E.third y z h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.rm y h1 h2
  · exact E.rm7
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.mark y h1 h2
  · refine ⟨?_, fun y h1 h2 => ?_⟩
    · rw [k, if_neg (by omega), tsub_zero]; exact E.mark1.1
    · rw [k, if_neg (by omega), tsub_zero]; exact E.mark1.2 y h1 h2
  · intro y h1 h2; rw [k, E.occ y h1 h2]
    by_cases e : y = x
    · subst e; simp [x28]
    · rw [if_neg (show 800 + y ≠ 800 + x by omega), tsub_zero]; simp [e]

/-- `x` gets the final degree `h`, and its room becomes `r`, which is not larger than before. -/
theorem Enc.label (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h0 : V.lab x = 0) (h4 : 4 ≤ h) (h7 : h ≤ 7) (q1 : 1 ≤ V.q h)
    (hr : r ≤ V.rm x) : Enc (w + (192 + 8 * h) * 256 ^ x + 1 * 256 ^ cnt h + (8 * (V.rm x - r)) * 256 ^ (736 + x))
      { V with lab := Function.update V.lab x h, q := Function.update V.q h (V.q h - 1), rm := Function.update V.rm x r } := by
  have n28 := E.n28
  have r7 := E.rm7 x x1 x28
  have q28 := E.q28 h
  have ch := cnt_or h4 h7
  have k := byt_add3 (w := w) (x := 192 + 8 * h) (y := 1) (z := 8 * (V.rm x - r)) (i := x) (j := cnt h) (k := 736 + x)
    (by omega) (by omega) (by omega) (by rw [E.lab x x1 (by omega), h0]; simp [code]; omega) (by rw [E.q h h4 h7]; omega)
    (by rw [E.rm x x1 (by omega), if_pos x28]; omega)
  have m := E.mark1
  constructor
  · rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy; change V.n < y at hy; obtain ⟨h1, h2, h3⟩ := E.blank y hy
    exact ⟨by simp only [Function.update_of_ne (show y ≠ x by omega)]; exact h1, h2, h3⟩
  · intro y h1 h2
    by_cases e : y = x
    · subst e; simp only [Function.update_self]; exact Or.inr ⟨h4, h7⟩
    · simp only [Function.update_of_ne e]; exact E.lab7 y h1 h2
  · intro y h1 h2; rw [k, E.lab y h1 h2, if_neg (show y ≠ cnt h by omega), if_neg (show y ≠ 736 + x by omega)]
    by_cases e : y = x
    · subst e; simp [h0, code]; omega
    · simp [e]
  · intro g h1 h2; have cg := cnt_or h1 h2; rw [k, E.q g h1 h2, if_neg (show cnt g ≠ x by omega), if_neg (show cnt g ≠ 736 + x by omega)]
    by_cases e : g = h
    · subst e; simp; omega
    · rw [if_neg (by omega)]; simp [e]
  · intro g
    by_cases e : g = h
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.q28 g
  · intro y z h1 h2 h3; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.third y z h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, E.rm y h1 h2, if_neg (show 736 + y ≠ x by omega), if_neg (show 736 + y ≠ cnt h by omega)]
    by_cases e : y = x
    · subst e; simp [x28]; omega
    · rw [if_neg (show 736 + y ≠ 736 + x by omega)]; simp [e]
  · intro y h1 h2
    by_cases e : y = x
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.rm7 y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.mark y h1 h2
  · refine ⟨?_, fun y h1 h2 => ?_⟩
    · rw [k]; omega
    · rw [k]; have := m.2 y h1 h2; omega
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.occ y h1 h2

/-- a new label with room for `r` neighbours -/
theorem Enc.new (E : Enc w V) (n27 : V.n < 21) (hr : r ≤ 7) :
    Enc (w + 8 * 256 ^ 704 + 192 * 256 ^ (704 + (V.n + 1)) + (255 - 8 * r) * 256 ^ (736 + (V.n + 1)))
      { V.new r with occ := Function.update V.occ (V.n + 1) 0 } := by
  have hn := E.n
  have k := byt_add3 (w := w) (x := 8) (y := 192) (z := 255 - 8 * r) (i := 704) (j := 704 + (V.n + 1)) (k := 736 + (V.n + 1))
    (by omega) (by omega) (by omega) (by rw [E.n]; omega) (by rw [E.kn _ (by omega) (by omega), if_neg (by omega)]; omega)
    (by rw [E.rm _ (by omega) (by omega), if_neg (by omega)]; omega)
  have m := E.mark1
  obtain ⟨b1, b2, b3⟩ := E.blank (V.n + 1) (by omega)
  constructor
  · rw [k, if_pos rfl, if_neg (by omega), if_neg (by omega), hn]; simp only [View.new]; omega
  · simp only [View.new]; omega
  · simp only [View.new]; omega
  · intro y hy; simp only [View.new] at hy; exact E.blank y (by omega)
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h1 h2 h3; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.third y z h1 h2 h3
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 192 + 8 * V.kn y else 0
    rw [k, E.kn y h1 h2, if_neg (show 704 + y ≠ 704 by omega), if_neg (show 704 + y ≠ 736 + (V.n + 1) by omega)]
    by_cases e : y = V.n + 1
    · subst e; simp [b2]
    · rw [if_neg (show 704 + y ≠ 704 + (V.n + 1) by omega)]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 255 - 8 * Function.update V.rm (V.n + 1) r y else 0
    rw [k, E.rm y h1 h2, if_neg (show 736 + y ≠ 704 by omega), if_neg (show 736 + y ≠ 704 + (V.n + 1) by omega)]
    by_cases e : y = V.n + 1
    · subst e; simp
    · rw [if_neg (show 736 + y ≠ 736 + (V.n + 1) by omega), Function.update_of_ne e]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]
  · intro y h1 h2
    simp only [View.new] at h2 ⊢
    by_cases e : y = V.n + 1
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.rm7 y h1 (by omega)
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.mark y h1 h2
  · refine ⟨?_, fun y h1 h2 => ?_⟩
    · rw [k]; omega
    · rw [k]; have := m.2 y h1 h2; omega
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then Function.update V.occ (V.n + 1) 0 y else 0
    rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega), E.occ y h1 h2]
    by_cases e : y = V.n + 1
    · subst e; simp
    · rw [Function.update_of_ne e]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]

/-- One more face -/
theorem Enc.face (E : Enc w V) (ia : V.id a) (ib : V.id b) (ic : V.id c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (t1 : V.τ a b = 0) (t2 : V.τ b c = 0) (t3 : V.τ c a = 0) (hk : ∀ x, V.id x → V.kn x + inc a b c e1 e2 x ≤ 7)
    (hr : ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x) (ho : V.occ c + o < 256) :
    Enc (w + (8 * c) * 256 ^ (32 * b + a) + (8 * a) * 256 ^ (32 * c + b) + (8 * b) * 256 ^ (32 * a + c)
        + (8 * e2) * 256 ^ (704 + a) + (8 * e1) * 256 ^ (704 + b) + (8 * (e1 + e2)) * 256 ^ (704 + c)
        + (8 * e2) * 256 ^ (736 + a) + (8 * e1) * 256 ^ (736 + b) + (8 * (e1 + e2)) * 256 ^ (736 + c)
        + o * 256 ^ (800 + c)) (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) := by
  have n28 := E.n28
  obtain ⟨a1, a2⟩ := ia
  obtain ⟨b1, b2⟩ := ib
  obtain ⟨c1, c2⟩ := ic
  have ka := hk a ⟨a1, a2⟩; have kb := hk b ⟨b1, b2⟩; have kc := hk c ⟨c1, c2⟩
  have ra := hr a ⟨a1, a2⟩; have rb := hr b ⟨b1, b2⟩; have rc := hr c ⟨c1, c2⟩
  have za := E.rm7 a a1 a2; have zb := E.rm7 b b1 b2; have zc := E.rm7 c c1 c2
  simp only [inc, if_true, ab, ab.symm, ac, ac.symm, bc, bc.symm, if_false, zero_add, add_zero] at ka kb kc ra rb rc
  have k1 := byt_add3 (w := w) (x := 8 * c) (y := 8 * a) (z := 8 * b) (i := 32 * b + a) (j := 32 * c + b) (k := 32 * a + c)
    (by omega) (by omega) (by omega) (by rw [E.third a b (by omega) b1 (by omega), t1]; omega)
    (by rw [E.third b c (by omega) c1 (by omega), t2]; omega) (by rw [E.third c a (by omega) a1 (by omega), t3]; omega)
  set w1 := w + (8 * c) * 256 ^ (32 * b + a) + (8 * a) * 256 ^ (32 * c + b) + (8 * b) * 256 ^ (32 * a + c)
  have l1 : ∀ j, 701 ≤ j → byt w1 j = byt w j := fun j hj => by
    rw [k1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  have k2 := byt_add3 (w := w1) (x := 8 * e2) (y := 8 * e1) (z := 8 * (e1 + e2)) (i := 704 + a) (j := 704 + b) (k := 704 + c)
    (by omega) (by omega) (by omega) (by rw [l1 _ (by omega), E.kn a a1 (by omega), if_pos a2]; omega)
    (by rw [l1 _ (by omega), E.kn b b1 (by omega), if_pos b2]; omega) (by rw [l1 _ (by omega), E.kn c c1 (by omega), if_pos c2]; omega)
  set w2 := w1 + (8 * e2) * 256 ^ (704 + a) + (8 * e1) * 256 ^ (704 + b) + (8 * (e1 + e2)) * 256 ^ (704 + c)
  have l2 : ∀ j, 733 ≤ j → byt w2 j = byt w j := fun j hj => by
    rw [k2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact l1 j (by omega)
  have k3 := byt_add3 (w := w2) (x := 8 * e2) (y := 8 * e1) (z := 8 * (e1 + e2)) (i := 736 + a) (j := 736 + b) (k := 736 + c)
    (by omega) (by omega) (by omega) (by rw [l2 _ (by omega), E.rm a a1 (by omega), if_pos a2]; omega)
    (by rw [l2 _ (by omega), E.rm b b1 (by omega), if_pos b2]; omega) (by rw [l2 _ (by omega), E.rm c c1 (by omega), if_pos c2]; omega)
  set w3 := w2 + (8 * e2) * 256 ^ (736 + a) + (8 * e1) * 256 ^ (736 + b) + (8 * (e1 + e2)) * 256 ^ (736 + c)
  have l3 : ∀ j, 765 ≤ j → byt w3 j = byt w j := fun j hj => by
    rw [k3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact l2 j (by omega)
  have k4 := byt_add (w := w3) (z := o) (k := 800 + c) (by rw [l3 _ (by omega), E.occ c c1 (by omega), if_pos c2]; exact ho)
  have low : ∀ j, j < 704 → byt (w3 + o * 256 ^ (800 + c)) j = byt w1 j := fun j hj => by
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  have low32 : ∀ j, j < 32 → byt (w3 + o * 256 ^ (800 + c)) j = byt w j := fun j hj => by
    rw [low j (by omega), k1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  constructor
  · rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega), l1 _ (by omega)]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := E.blank y hy
    replace hy : V.n < y := hy
    refine ⟨h1, ?_, h3⟩
    simp only [View.face, inc, h2, if_neg (show y ≠ a by omega), if_neg (show y ≠ b by omega), if_neg (show y ≠ c by omega)]
  · exact E.lab7
  · intro y h1 h2; rw [low32 _ (by omega)]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [low32 _ (by omega)]; exact E.q y h1 h2
  · exact E.q28
  · intro x y h1 h2 h3
    rw [low _ (by omega), k1, E.third x y h1 h2 h3]
    simp only [View.face, tri]
    by_cases p1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := p1
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), t1]; simp
    by_cases p2 : x = b ∧ y = c
    · obtain ⟨rfl, rfl⟩ := p2
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), t2, if_neg p1]; simp
    by_cases p3 : x = c ∧ y = a
    · obtain ⟨rfl, rfl⟩ := p3
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, t3, if_neg p1, if_neg p2]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg p1, if_neg p2, if_neg p3]; rfl
  · intro y h1 h2
    show _ = if y ≤ V.n then 192 + 8 * (V.kn y + ((if y = a then e2 else 0) + (if y = b then e1 else 0) + (if y = c then e1 + e2 else 0))) else 0
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, l1 _ (by omega), E.kn y h1 h2]
    simp only [Nat.add_left_cancel_iff]
    by_cases l : y ≤ V.n
    · simp only [if_pos l]; split_ifs <;> omega
    · rw [if_neg l, if_neg l, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro y h1 h2
    show _ = if y ≤ V.n then 255 - 8 * (V.rm y - ((if y = a then e2 else 0) + (if y = b then e1 else 0) + (if y = c then e1 + e2 else 0))) else 0
    rw [k4, if_neg (by omega), k3, l2 _ (by omega), E.rm y h1 h2]
    simp only [Nat.add_left_cancel_iff]
    by_cases l : y ≤ V.n
    · have k := hr y ⟨h1, l⟩
      have := E.rm7 y h1 l
      simp only [inc] at k
      simp only [if_pos l]
      by_cases e : y = a
      · subst e; simp only [if_true, if_neg ab, if_neg ac]; omega
      by_cases e : y = b
      · subst e; simp only [if_true, if_neg ab.symm, if_neg bc]; omega
      by_cases e : y = c
      · subst e; simp only [if_true, if_neg ac.symm, if_neg bc.symm]; omega
      · simp only [if_neg ‹y ≠ a›, if_neg ‹y ≠ b›, if_neg e]; rfl
    · rw [if_neg l, if_neg l, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro y h1 h2
    have := E.rm7 y h1 h2
    simp only [View.face]; omega
  · intro y h1 h2; rw [k4, if_neg (by omega), l3 _ (by omega)]; exact E.mark y h1 h2
  · refine ⟨?_, fun y h1 h2 => ?_⟩
    · rw [k4, if_neg (by omega), l3 _ (by omega)]; exact E.mark1.1
    · rw [k4, if_neg (by omega), l3 _ (by omega)]; exact E.mark1.2 y h1 h2
  · intro y h1 h2
    show _ = if y ≤ V.n then Function.update V.occ c (V.occ c + o) y else 0
    rw [k4, l3 _ (by omega), E.occ y h1 h2]
    by_cases e : y = c
    · subst e; simp [c2]
    · rw [if_neg (show 800 + y ≠ 800 + c by omega), Function.update_of_ne e]; rfl

end T21.Gen
