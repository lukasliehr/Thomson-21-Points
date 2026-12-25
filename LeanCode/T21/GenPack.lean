import T21.GenBytes

/-! # Holes as numbers, and words as numbers -/

namespace T21.Gen

theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact iff_of_eq Nat.ble_eq

/-- the bytes `8 x` of the entries -/
def enc : List ℕ → ℕ
  | [] => 0
  | x :: l => 8 * x + 256 * enc l
def hole (l : List ℕ) : ℕ := 8 * l.length + 256 * enc l

variable {l m : List ℕ} {x k : ℕ}

theorem enc_append (l m : List ℕ) : enc (l ++ m) = enc l + 256 ^ l.length * enc m := by
  induction l with
  | nil => simp [enc]
  | cons x l ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem enc_lt (h : ∀ x ∈ l, x < 32) : enc l < 256 ^ l.length := by
  induction l with
  | nil => simp [enc]
  | cons x l ih =>
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp only [enc, List.length_cons, pow_succ]; omega
theorem enc_div (h : ∀ x ∈ l, x < 32) : enc (l ++ m) / 256 ^ l.length = enc m := by
  rw [enc_append, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) _), Nat.div_eq_of_lt (enc_lt h), zero_add]
theorem enc_mod (h : ∀ x ∈ l, x < 32) : enc (l ++ m) % 256 ^ l.length = enc l := by
  rw [enc_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (enc_lt h)]
theorem enc_byt (h : ∀ y ∈ l, y < 32) (hx : x < 32) : byt (enc (l ++ x :: m)) l.length = 8 * x := by
  rw [byt, enc_div h, enc]; omega
theorem hole_mod (h : l.length < 32) : hole l % 256 = 8 * l.length := by rw [hole]; omega
theorem hole_div (h : l.length < 32) : hole l / 256 = enc l := by rw [hole]; omega

/-- Turning a hole -/
theorem rot_eq (h : ∀ x ∈ l, x < 32) (j : ℕ) :
    rot (8 * j) (enc l) (8 * l.length) = enc (l.drop j ++ l.take j) := by
  have ht : ∀ x ∈ l.take j, x < 32 := fun x hx => h x (List.mem_of_mem_take hx)
  unfold rot
  show Nat.shiftRight _ _ + Nat.shiftLeft (enc l % Nat.shiftLeft 1 (8 * j)) (8 * l.length - 8 * j) = _
  rw [shl, one_mul, shr, ← Nat.mul_sub, shl]
  rcases le_total j l.length with le | le
  · have len : (l.take j).length = j := by simp [le]
    have e1 : enc l / 256 ^ j = enc (l.drop j) := by
      conv_lhs => rw [← List.take_append_drop j l]
      have := enc_div (m := l.drop j) ht; rwa [len] at this
    have e2 : enc l % 256 ^ j = enc (l.take j) := by
      conv_lhs => rw [← List.take_append_drop j l]
      have := enc_mod (m := l.drop j) ht; rwa [len] at this
    rw [e1, e2, enc_append, List.length_drop, mul_comm]
  · have lt : enc l < 256 ^ j := (enc_lt h).trans_le (Nat.pow_le_pow_right (by norm_num) le)
    rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, List.drop_eq_nil_of_le le, List.take_of_length_le le, Nat.sub_eq_zero_of_le le]
    simp

theorem nth_del (hs : List ℕ) (i : ℕ) : (nth i hs = 0 ∧ hs.length ≤ i) ∨ ∃ s t, hs = s ++ nth i hs :: t ∧ del i hs = s ++ t := by
  induction i generalizing hs with
  | zero =>
    cases hs with
    | nil => exact Or.inl ⟨rfl, le_rfl⟩
    | cons H hs => exact Or.inr ⟨[], hs, rfl, rfl⟩
  | succ i ih =>
    cases hs with
    | nil => exact Or.inl ⟨rfl, Nat.zero_le _⟩
    | cons H hs =>
      rcases ih hs with ⟨h1, h2⟩ | ⟨s, t, h1, h2⟩
      · exact Or.inl ⟨h1, Nat.succ_le_succ h2⟩
      · refine Or.inr ⟨H :: s, t, ?_, ?_⟩
        · show H :: hs = H :: (s ++ nth i hs :: t); rw [← h1]
        · show H :: del i hs = _; rw [h2]; rfl

/-! ## The word of a star -/

/-- The number of a word, digits `h - 3`, first letter highest -/
def wnum (ps : List ℕ) : ℕ := ps.foldl (fun a p => p - 3 + 5 * a) 0

theorem low_eq (w : ℕ) : Nat.land w low = w % 256 ^ 32 := by
  rw [show (256 : ℕ) ^ 32 = 2 ^ 256 by norm_num, ← Nat.and_two_pow_sub_one_eq_mod]
  rfl
theorem byt_low {w j : ℕ} (h : j < 32) : byt (w % 256 ^ 32) j = byt w j := by
  obtain ⟨i, hi⟩ : ∃ i, 32 = j + 1 + i := ⟨32 - j - 1, by omega⟩
  unfold byt
  rw [hi, show 256 ^ (j + 1 + i) = 256 ^ j * (256 * 256 ^ i) by ring, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
theorem byt_div (w i j : ℕ) : byt (w / 256 ^ i) j = byt w (i + j) := by
  unfold byt; rw [Nat.div_div_eq_div_mul, pow_add]
theorem land56 (y : ℕ) : Nat.land y 56 = Nat.land (y % 256) 56 := by
  rw [← land255]
  show y &&& 56 = y &&& 255 &&& 56
  rw [Nat.and_assoc]; rfl
theorem dig_eq {L x h : ℕ} (hb : byt L x = code h) (h7 : h = 0 ∨ 4 ≤ h ∧ h ≤ 7) : dig L (8 * x) = 8 * (h - 3) := by
  show Nat.land (Nat.shiftRight L (8 * x)) 56 - 24 = _
  rw [land56, shr, ← byt, hb]
  rcases h7 with rfl | ⟨h4, h7⟩
  · rfl
  · interval_cases h <;> rfl

variable {w : ℕ} {V : View}

theorem Enc.walk_le (E : Enc w V) (ht : ∀ a b, V.τ a b ≤ 28) (v : ℕ) : ∀ n y, y ≤ 28 → V.walk v n y ≤ 28
  | 0, _, h => h
  | n + 1, y, _ => E.walk_le ht v n _ (ht y v)

theorem Enc.row_eq (E : Enc w V) {v : ℕ} (v1 : 1 ≤ v) (v28 : v ≤ 21) {y : ℕ} (hy : y ≤ 31) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * v))) low) (8 * y)) 255 = 8 * V.τ y v := by
  rw [by_eq, low_eq, byt_low (by omega), show Nat.mul 32 (8 * v) = 8 * (32 * v) by show 32 * (8 * v) = _; ring, shr, byt_div]
  exact E.third y v hy v1 v28

/-- A walk that has ended -/
theorem wrd_zero (E : Enc w V) (t0 : ∀ b, V.τ 0 b = 0) {v : ℕ} (v1 : 1 ≤ v) (v28 : v ≤ 21) (K : ℕ → ℕ) (n : ℕ) : ∀ a,
    Gen.wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * v))) low) K n 0 a = 0 := by
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    show Gen.wrd _ _ K n (Nat.land (Nat.shiftRight _ (8 * 0)) 255) _ = 0
    rw [E.row_eq v1 v28 (by omega), t0]; exact ih _

theorem Enc.word_val (E : Enc w V) (ht : ∀ a b, V.τ a b ≤ 28) (t0 : ∀ b, V.τ 0 b = 0) {v : ℕ} (v1 : 1 ≤ v) (v28 : v ≤ 21) (K : ℕ → ℕ) (n : ℕ) :
    ∀ y a, y ≤ 28 → Gen.wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * v))) low) K n (8 * y) (8 * a) =
      if V.walk v n y = 0 then 0 else K (8 * (V.word v (n + 1) y).foldl (fun a p => p - 3 + 5 * a) a) := by
  have row := fun (y : ℕ) (hy : y ≤ 28) => E.row_eq v1 v28 (y := y) (by omega)
  have dg : ∀ y, 1 ≤ y → y ≤ 28 → dig (Nat.land w low) (8 * y) = 8 * (V.lab y - 3) := fun y h1 h2 =>
    dig_eq (by rw [low_eq, byt_low (by omega)]; exact E.lab y h1 h2) (E.lab7 y h1 h2)
  have w0 : ∀ n, V.walk v n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [View.walk, t0, ih]
  induction n with
  | zero =>
    intro y a hy
    show @Bool.rec (fun _ => ℕ) (K (dig (Nat.land w low) (8 * y) + 5 * (8 * a))) 0 (Nat.beq (8 * y) 0) = _
    by_cases y0 : y = 0
    · subst y0; rfl
    · have : Nat.beq (8 * y) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
      rw [this, View.walk, if_neg y0]
      show K (dig (Nat.land w low) (8 * y) + 5 * (8 * a)) = _
      rw [dg y (by omega) hy]
      simp only [View.word, List.foldl_cons, List.foldl_nil]
      congr 1; ring
  | succ n ih =>
    intro y a hy
    show Gen.wrd _ _ K n (Nat.land (Nat.shiftRight _ (8 * y)) 255) (dig _ (8 * y) + 5 * (8 * a)) = _
    rw [row y hy, View.walk]
    by_cases y0 : y = 0
    · subst y0
      rw [t0, w0, if_pos rfl]
      exact wrd_zero E t0 v1 v28 K n _
    · rw [dg y (by omega) hy, show 8 * (V.lab y - 3) + 5 * (8 * a) = 8 * (V.lab y - 3 + 5 * a) by ring, ih _ _ (ht y v)]
      simp only [View.word, List.foldl_cons]

end T21.Gen
