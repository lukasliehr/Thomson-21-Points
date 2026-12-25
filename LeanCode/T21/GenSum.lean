import T21.GenInterface

/-! # Further slack tables as a test for finished states

`sumJ D [k, U] w`: the slacks of the 21 stars of the state `w` in the table `k` of the list `D` have a sum above its budget. The table
needs only the entries for known words. -/

noncomputable section
open Finset
namespace T21.Gen
open Hull27 Hull27.Atlas

variable {T : Atlas} {s : Label → ℕ} {C C0 : Cls} {w : ℕ} {φ : ℕ → Label} {x y : ℕ} {N : List ℕ}

/-- A further table is valid for `T`. -/
def Valid (T : Atlas) (C : Cls) : Prop := ∃ s : Label → ℕ, Both T s C.sl ∧ ∑ v, s v ≤ C.B

theorem ent3_eq (t : Tr) {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) : ent3 t (192 + 8 * h) (8 * i) = tabVal t 3 h i := by
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold ent3 tabVal
  rw [eh]
  show Nat.land (Nat.shiftRight (t.get (h % 4 + 12 + 16 * (8 * i / 25000))) (2 * (8 * i % 25000))) 65535 = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 2 * (8 * i % 25000) = 8 * (2 * (i % 3125)) by omega, shr]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem Shape.code (F : Shape T w φ) (hy : lb y) : byt (Nat.land (Nat.shiftRight w 5632) low) y = 192 + 8 * Gen.deg T (φ y) := by
  rw [low_eq, byt_low (by have := hy.2; omega), show 5632 = 8 * 704 by norm_num, shr, byt_div]; exact F.deg y hy
theorem row_byt (w x : ℕ) (hy : y ≤ 31) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * x))) low) (8 * y)) 255 = byt w (32 * x + y) := by
  rw [by_eq, low_eq, byt_low (by omega), show Nat.mul 32 (8 * x) = 8 * (32 * x) by show 32 * (8 * x) = _; ring, shr, byt_div]

/-- A walk around `x` ends with 0 or reads the word of `x`. -/
theorem Shape.wrd_eq (F : Shape T w φ) (r : T.Regular) (reg : ∀ v, 4 ≤ Gen.deg T v ∧ Gen.deg T v ≤ 7) (hx : lb x) (K : ℕ → ℕ) (n : ℕ) :
    ∀ y a, (y = 0 ∨ lb y ∨ 1 ≤ n ∧ y ≤ 31) →
    Gen.wrd (Nat.land (Nat.shiftRight w 5632) low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * x))) low) K n (8 * y) (8 * a) = 0 ∨
    (lb y ∧ (1 ≤ n → T.edge (φ x) (φ y)) ∧
      Gen.wrd (Nat.land (Nat.shiftRight w 5632) low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * x))) low) K n (8 * y) (8 * a) =
        K (8 * (swd w x (n + 1) y).foldl (fun a p => p - 3 + 5 * a) a)) := by
  have dg : ∀ y, lb y → dig (Nat.land (Nat.shiftRight w 5632) low) (8 * y) = 8 * (Gen.deg T (φ y) - 3) := fun y hy => by
    obtain ⟨h4, h7⟩ := reg (φ y)
    exact dig_eq (by rw [F.code hy, Gen.code, if_neg (by omega)]) (Or.inr ⟨h4, h7⟩)
  have sd : ∀ y, lb y → (byt w (704 + y) - 192) / 8 = Gen.deg T (φ y) := fun y hy => by rw [F.deg y hy]; omega
  induction n with
  | zero =>
    intro y a hy
    have hy : y = 0 ∨ lb y := by rcases hy with h | h | h; exacts [Or.inl h, Or.inr h, absurd h.1 (by norm_num)]
    rcases hy with rfl | hy
    · exact Or.inl rfl
    · refine Or.inr ⟨hy, fun h => absurd h (by norm_num), ?_⟩
      show @Bool.rec (fun _ => ℕ) (K (dig _ (8 * y) + 5 * (8 * a))) 0 (Nat.beq (8 * y) 0) = _
      have : Nat.beq (8 * y) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; have := hy.1; omega
      rw [this, dg y hy]
      simp only [swd, List.foldl_cons, List.foldl_nil]
      rw [sd y hy]
      show K _ = K _
      congr 1; ring
  | succ n ih =>
    intro y a hy
    have y31 : y ≤ 31 := by rcases hy with h | h | h; exacts [by omega, by have := h.2; omega, h.2]
    have st : ∀ L R K, Gen.wrd L R K (n + 1) (8 * y) (8 * a) = Gen.wrd L R K n (Nat.land (Nat.shiftRight R (8 * y)) 255) (dig L (8 * y) + 5 * (8 * a)) := fun _ _ _ => rfl
    rw [st, row_byt w x y31]
    by_cases k : byt w (32 * x + y) = 0
    · left
      have hd : ∃ d, dig (Nat.land (Nat.shiftRight w 5632) low) (8 * y) = 8 * d := by
        by_cases l : lb y
        · exact ⟨_, dg y l⟩
        · unfold dig
          have h1 : ∀ z, Nat.land z 56 % 8 = 0 := fun z => by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← Nat.and_two_pow_sub_one_eq_mod]
            show z &&& 56 &&& 7 = 0
            rw [Nat.and_assoc]; exact Nat.and_zero z
          have := h1 (Nat.shiftRight (Nat.land (Nat.shiftRight w 5632) low) (8 * y))
          refine ⟨(Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w 5632) low) (8 * y)) 56 - 24) / 8, ?_⟩
          show Nat.land _ 56 - 24 = _
          omega
      obtain ⟨d, hd⟩ := hd
      rw [k, hd, show 8 * d + 5 * (8 * a) = 8 * (d + 5 * a) by ring]
      rcases ih 0 (d + 5 * a) (Or.inl rfl) with h | h
      · exact h
      · exact absurd h.1.1 (by norm_num)
    · have ly : lb y := by by_contra l; exact k (F.out y x y31 l hx)
      obtain ⟨z, hz, e, t⟩ := F.tri y x ly hx k
      rw [e, dg y ly, show 8 * (Gen.deg T (φ y) - 3) + 5 * (8 * a) = 8 * (Gen.deg T (φ y) - 3 + 5 * a) by ring]
      rcases ih z (Gen.deg T (φ y) - 3 + 5 * a) (Or.inr (Or.inl hz)) with h | ⟨-, -, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨ly, fun _ => r.rev t.a.edge, ?_⟩
        rw [h]
        conv_rhs => rw [swd, sd y ly, e, Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num), List.foldl_cons]

/-- One star -/
theorem Shape.star_le (F : Shape T w φ) (cap : Cap T) (r : T.Regular) (reg : ∀ v, 4 ≤ Gen.deg T v ∧ Gen.deg T v ≤ 7) (B : Both T s C.sl) (hx : lb x) (U : ℕ) :
    Gen.wrd (Nat.land (Nat.shiftRight w 5632) low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * x))) low)
      (ent3 C.t (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w 5632) low) (8 * x)) 255))
      (Nat.sub (Nat.shiftRight (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w 5632) low) (8 * x)) 255) 3) 25)
      (Nat.mul 8 (Nat.land U 31)) 0 ≤ s (φ x) := by
  obtain ⟨h4, h7⟩ := reg (φ x)
  rw [by_eq, F.code hx]
  obtain ⟨n, hn⟩ : ∃ n, Gen.deg T (φ x) = n + 4 := ⟨Gen.deg T (φ x) - 4, by omega⟩
  have en : Nat.sub (Nat.shiftRight (192 + 8 * Gen.deg T (φ x)) 3) 25 = n + 3 := by
    rw [show 192 + 8 * Gen.deg T (φ x) = 8 * (24 + Gen.deg T (φ x)) by ring, shr3]; show 24 + _ - 25 = _; omega
  have u31 : Nat.land U 31 ≤ 31 := Nat.and_le_right
  rw [en]
  rcases F.wrd_eq r reg hx (ent3 C.t (192 + 8 * Gen.deg T (φ x))) (n + 3) (Nat.land U 31) 0 (Or.inr (Or.inr ⟨by omega, u31⟩)) with h | ⟨ly, e, h⟩
  · exact (le_of_eq h).trans (Nat.zero_le _)
  · refine (le_of_eq h).trans ?_
    have e := e (by omega)
    have wd := F.word cap r hx ly ((F.edge x _ hx ly).mp e)
    rw [ent3_eq _ h4 h7]
    have := B.fw _ _ e
    rw [← cap.deg, wd, hn] at this
    rw [hn]; exact this

theorem Shape.sum_le (F : Shape T w φ) (cap : Cap T) (r : T.Regular) (reg : ∀ v, 4 ≤ Gen.deg T v ∧ Gen.deg T v ≤ 7) (B : Both T s C.sl) (n : ℕ) :
    ∀ x U a, 1 ≤ x → x + n ≤ 22 → sumv C.t w (Nat.land (Nat.shiftRight w 5632) low) n (8 * x) U a ≤ a + ∑ i ∈ Ico x (x + n), s (φ i) := by
  induction n with
  | zero => intro x U a _ _; exact Nat.le_add_right _ _
  | succ n ih =>
    intro x U a h1 h2
    refine (ih (x + 1) (Nat.shiftRight U 5) _ (by omega) (by omega)).trans ?_
    have := F.star_le cap r reg B (x := x) ⟨h1, by omega⟩ U
    refine (Nat.add_le_add_right (Nat.add_le_add_left this a) _).trans (le_of_eq ?_)
    rw [sum_eq_sum_Ico_succ_bot (show x < x + (n + 1) by omega), show x + 1 + n = x + (n + 1) by ring]; ring

/-- The test never applies if all tables of the list are valid. -/
theorem sumJ_ok {D : List Cls} (cap : Cap T) (r : T.Regular) (reg : ∀ v, 4 ≤ Gen.deg T v ∧ Gen.deg T v ≤ 7) (h : ∀ C ∈ D, Valid T C) : Never (sumJ D) T := by
  intro d w φ hd F
  match d, hd with
  | [k, U], hd =>
    have sub : ∀ C ∈ List.drop k D, Valid T C := fun C hC => h C (List.mem_of_mem_drop hC)
    have hd : List.rec (motive := fun _ => Bool) false (fun C _ _ => sumT C w U) (List.drop k D) = true := hd
    generalize List.drop k D = E at hd sub
    cases E with
    | nil => exact absurd hd (by simp)
    | cons C E =>
      obtain ⟨s, B, le⟩ := sub C (by simp)
      have lt : C.B < sumv C.t w (Nat.land (Nat.shiftRight w 5632) low) 21 (8 * 1) U 0 := Nat.ble_eq.mp hd
      have := F.sum_le cap r reg B 21 1 U 0 le_rfl (by norm_num)
      rw [zero_add] at this
      have e : ∑ v, s v = ∑ i ∈ Ico 1 (1 + 21), s (φ i) := by rw [F.sum s]; rfl
      rw [e] at le
      omega
  | [], hd => exact absurd hd (by simp [sumJ])
  | [_], hd => exact absurd hd (by simp [sumJ])
  | _ :: _ :: _ :: _, hd => exact absurd hd (by simp [sumJ])

theorem Valid.flip (I : Input T s C0 N) (h : Valid T C) : Valid (flip T) C := by
  obtain ⟨s', B, le⟩ := h
  have X : Ctx T s' ⟨∑ v, s' v, C.t⟩ := ⟨I.sphere, I.pure, I.conn, I.ctx.reg, le_rfl⟩
  exact ⟨s', Both.flip (f := C.sl) X B, le⟩

/-- `T` or its mirror image is one of the hulls of the list if all tables of the list `D` are valid for `T`. -/
def Left (HH nH : ℕ) (D : List Cls) (C : Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas) (s : Label → ℕ), Input T s C N → (∀ C ∈ D, Valid T C) → ∃ k < nH, Fit T (hullAt HH k) ∨ Fit (flip T) (hullAt HH k)

theorem Search.left {HH nH : ℕ} {D : List Cls} (h : Search (orJ (sumJ D) (hullJ HH nH)) C N) (good : goodHulls HH nH 0 = true) :
    Left HH nH D C N := fun T s I v =>
  list_ok good I.ctx (h.or T s I (sumJ_ok I.cap I.sphere.toRegular I.ctx.reg v)
    (sumJ_ok (T := Gen.flip T) I.flip.cap I.flip.sphere.toRegular I.flip.ctx.reg fun C hC => Valid.flip I (v C hC)))

end T21.Gen
