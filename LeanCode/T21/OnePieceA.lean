import T21.OnePieceB
import T21.OneSideB
import T21.OneE0
import T21.OneOut
import T21.FaceUse

/-! # What the kernel test of a piece says, in terms of its numbers -/
noncomputable section
namespace T21.One
open Finset T21.Face T21.Face.K T21.One.K

theorem fpow : (2 : ℕ) ^ 3904 = 18446744073709551616 ^ 61 := by
  rw [show 3904 = 64 * 61 from rfl, pow_mul]; congr 1
theorem fpow' : (2 : ℕ) ^ 1344 = 18446744073709551616 ^ 21 := by
  rw [show 1344 = 64 * 21 from rfl, pow_mul]; congr 1
/-- the two halves of a vector -/
def join (bl bs i : ℕ) : ℕ := if i < 21 then lane bl i else lane bs (i - 21)
theorem join_eq {bl bs P : ℕ} (hP : P = 18446744073709551616 ^ 21) (h1 : bs < 18446744073709551616 ^ 40) (h2 : bl < 18446744073709551616 ^ 21) :
    bl + P * bs = pack 61 (join bl bs) := by
  have e1 : bl = pack 21 (join bl bs) := by
    conv_lhs => rw [← pack_lane h2]
    exact pack_congr fun i hi => by simp [join, hi]
  have e2 : bs = pack 40 fun i => join bl bs (21 + i) := by
    conv_lhs => rw [← pack_lane h1]
    exact pack_congr fun i hi => by simp [join]
  have e := pack_append 21 40 (join bl bs)
  rw [← e1, ← e2, ← hP] at e
  exact e.symm
theorem and_ones {x : ℕ} (h : x < 18446744073709551616) : x &&& 18446744073709551615 = x := by
  have := Nat.and_two_pow_sub_one_eq_mod x 64
  norm_num at this
  rw [this, Nat.mod_eq_of_lt h]

/-- lanes of a state -/
def live (s i : ℕ) : Prop := loS s ≤ i ∧ i ≤ hiS s
instance (s i : ℕ) : Decidable (live s i) := by unfold live; infer_instance
theorem on1_eq : ∀ n < 62, on1 n = pack 61 fun i => if i < n then 1 else 0 := by decide +kernel
theorem on1_61 : on1 61 = pack 61 fun _ => 1 := (on1_eq 61 (by norm_num)).trans (pack_congr fun i hi => if_pos hi)
theorem onS_eq {s : ℕ} (h : Wf s) : onS s = pack 61 fun i => if live s i then 1 else 0 := by
  obtain ⟨h1, h2⟩ := h
  show on1 (hiS s + 1) - on1 (loS s) = _
  rw [on1_eq _ (by omega), on1_eq _ (by omega), pack_sub fun i _ => by split_ifs <;> omega]
  refine pack_congr fun i _ => ?_
  by_cases g : live s i
  · rw [if_pos g]
    obtain ⟨g1, g2⟩ := g
    rw [if_pos (by omega), if_neg (by omega)]
  · rw [if_neg g]
    have g : ¬(loS s ≤ i ∧ i ≤ hiS s) := g
    split_ifs <;> omega

theorem svK_eq {α : Type} (F : FV α) (R : List α) (f : SV → Bool) : svK F R f = f (svOf F R) := rfl

/-- `x + x' ≤ w` in every lane. -/
theorem two_sound {x x' : ℕ} {W : ℕ → ℕ} (hW : ∀ i < 61, W i < 9223372036854775808) (hx : VecP x) (hx' : VecP x')
    (h : twoOK (pack 61 fun _ => 9223372036854775808) (pack 61 W) x x' = true) : ∀ i < 61, lane x i + lane x' i ≤ W i := by
  have h := Nat.eq_of_beq_eq_true h
  have s : Nat.sub (Nat.add (pack 61 W) (pack 61 fun _ => 9223372036854775808)) (Nat.add x x') =
      pack 61 fun i => W i + 9223372036854775808 - (lane x i + lane x' i) := by
    have e : Nat.add (pack 61 W) (pack 61 fun _ => 9223372036854775808) =
        Nat.add x x' + pack 61 fun i => W i + 9223372036854775808 - (lane x i + lane x' i) := by
      show pack 61 W + (pack 61 fun _ => 9223372036854775808) = x + x' + _
      conv_rhs => rw [← pack_lane hx.1, ← pack_lane hx'.1, pack_add, pack_add]
      rw [pack_add]
      refine pack_congr fun i hi => ?_
      have := hx.2 i hi; have := hx'.2 i hi
      simp only [pack_lane hx.1, pack_lane hx'.1]
      omega
    rw [e]; exact Nat.add_sub_cancel_left ..
  rw [s] at h
  intro i hi
  have := top_sound (fun i hi => by have := hW i hi; omega) h i hi
  have := hx.2 i hi; have := hx'.2 i hi
  omega

section
variable {p : Pr} {a b : List ℕ}
/-- What is known about the two vectors `x, x'` at an edge with state `s` and series `a, b`. -/
structure EdF (p : Pr) (a b : List ℕ) (s x x' : ℕ) : Prop where
  S : noS s = false → (∃ f, sideK axS1 (svOf (fvS p) rowS) a b f = true) ∧ ∀ i < 40, live s (21 + i) → lane x (21 + i) + lane x' (21 + i) ≤ 2 * lane (bS p a b) i
  L : noL s = false → (∃ f, sideK axL1 (svOf (fvL p) rowL) a b f = true) ∧ ∀ i < 21, live s i → lane x i + lane x' i ≤ 2 * lane (bL p a b) i

theorem edK_core {o P q r h w x x' bs bl s : ℕ} (hs : Wf s) (h1 : bs < 18446744073709551616 ^ 40) (h2 : bl < 18446744073709551616 ^ 21)
    (l1 : ∀ i < 40, lane bs i ≤ 2305843009213693952) (l2 : ∀ i < 21, lane bl i ≤ 2305843009213693952)
    (eo : o = pack 61 fun _ => 1) (eq : q = onS s) (er : r = o - q) (eh : h = 9223372036854775808 * o)
    (eP : P = 2 ^ 1344) (ew : w = Nat.land (2 * (bl + P * bs)) (18446744073709551615 * q) + 558446353793941504 * r)
    (hx : xOK mX bX x = true) (hx' : xOK mX bX x' = true) (t : twoOK h w x x' = true) :
    VecP x ∧ VecP x' ∧ (∀ i < 40, live s (21 + i) → lane x (21 + i) + lane x' (21 + i) ≤ 2 * lane bs i) ∧
      ∀ i < 21, live s i → lane x i + lane x' i ≤ 2 * lane bl i := by
  have v := vec_of hx
  have v' := vec_of hx'
  have eV := join_eq (eP.trans fpow') h1 h2
  generalize hV : join bl bs = V at eV
  have V1 : ∀ i < 40, V (21 + i) = lane bs i := fun i _ => by rw [← hV]; simp [join]
  have V2 : ∀ i < 21, V i = lane bl i := fun i hi => by rw [← hV]; simp [join, hi]
  have bV : ∀ i < 61, V i ≤ 2305843009213693952 := fun i hi => by
    rcases Nat.lt_or_ge i 21 with c | c
    · rw [V2 i c]; exact l2 i c
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [V1 j (by omega)]; exact l1 _ (by omega)
  have W : w = pack 61 fun i => ((2 * V i) &&& (18446744073709551615 * if live s i then 1 else 0)) + 558446353793941504 * (1 - if live s i then 1 else 0) := by
    rw [ew, er, eq, onS_eq hs, eo, eV, pack_mul, pack_mul, pack_sub fun i _ => by split_ifs <;> omega, pack_mul]
    show (pack 61 _ &&& pack 61 _) + _ = _
    rw [land_pack (fun i hi => by have := bV i hi; omega) (fun i hi => by split_ifs <;> omega), pack_add]
  rw [eh, eo, pack_mul, W] at t
  have T := two_sound (W := fun i => ((2 * V i) &&& (18446744073709551615 * if live s i then 1 else 0)) + 558446353793941504 * (1 - if live s i then 1 else 0)) (fun i hi => by
    have := bV i hi
    have : (2 * V i) &&& (18446744073709551615 * if live s i then 1 else 0) ≤ 2 * V i := Nat.and_le_left
    have : (if live s i then 1 else 0) ≤ 1 := by split_ifs <;> omega
    generalize (if live s i then 1 else 0) = o at *
    show ((2 * V i) &&& (18446744073709551615 * o)) + 558446353793941504 * (1 - o) < _
    omega) v v' (by simpa only [mul_one] using t)
  have T' : ∀ i < 61, live s i → lane x i + lane x' i ≤ 2 * V i := fun i hi l => by
    have := T i hi
    rw [if_pos l, mul_one, and_ones (by have := bV i hi; omega)] at this
    simpa using this
  refine ⟨v, v', fun i hi l => ?_, fun i hi l => ?_⟩
  · have := T' (21 + i) (by omega) l
    rwa [V1 i hi] at this
  · have := T' i (by omega) l
    rwa [V2 i hi] at this

theorem zero_lane (i : ℕ) : lane 0 i = 0 := by rw [lane_eq]; simp

theorem edK_sound {o : ℕ} (eo : o = pack 61 fun _ => 1) (hS : fvOK (fvS p) r0 rowS = true) (hL : fvOK (fvL p) rl0 rowL = true) (ha : a.length = 8) (hb : b.length = 8) {s u : ℕ} (hs : Wf s)
    {f : ℕ → ℕ → Bool} (h : edK mX bX o (svOf (fvS p) rowS) (svOf (fvL p) rowL) a b s u f = true) :
    ∃ x x', f x x' = true ∧ VecP x ∧ VecP x' ∧ EdF p a b s x x' := by
  have core : ∀ P bs bl, P = 2 ^ 1344 → bs < 18446744073709551616 ^ 40 → bl < 18446744073709551616 ^ 21 → (∀ i < 40, lane bs i ≤ 2305843009213693952) →
      (∀ i < 21, lane bl i ≤ 2305843009213693952) →
      (force (onS s) fun q => force (Nat.sub o q) fun r => force (Nat.mul 9223372036854775808 o) fun h =>
        force (Nat.add (Nat.land (Nat.mul 2 (Nat.add bl (Nat.mul P bs))) (Nat.mul 18446744073709551615 q)) (Nat.mul 558446353793941504 r)) fun w =>
        force (Nat.add (Nat.mul u 4194304) (Nat.add (Nat.mul 135107988821114880 o) (Nat.mul 144115188075855872 r))) fun x => force (Nat.sub w x) fun x' =>
        (xOK mX bX x && xOK mX bX x') && (twoOK h w x x' && f x x')) = true →
      ∃ x x', f x x' = true ∧ VecP x ∧ VecP x' ∧ (∀ i < 40, live s (21 + i) → lane x (21 + i) + lane x' (21 + i) ≤ 2 * lane bs i) ∧
        ∀ i < 21, live s i → lane x i + lane x' i ≤ 2 * lane bl i := by
    intro P bs bl eP b1 b2 l1 l2 h
    generalize eq : onS s = q at h
    simp -implicitDefEqProofs only [T21.Face.force_eq, Bool.and_eq_true, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at h
    obtain ⟨⟨x1, x2⟩, t, hf⟩ := h
    exact ⟨_, _, hf, edK_core hs b1 b2 l1 l2 eo eq.symm rfl rfl eP rfl x1 x2 t⟩
  have z40 : (0 : ℕ) < 18446744073709551616 ^ 40 := by positivity
  have z21 : (0 : ℕ) < 18446744073709551616 ^ 21 := by positivity
  have z : ∀ n, ∀ i < n, lane 0 i ≤ 2305843009213693952 := fun _ i _ => by rw [zero_lane]; omega
  unfold edK at h
  have eP : Nat.pow 2 1344 = 2 ^ 1344 := Nat.pow_eq
  generalize Nat.pow 2 1344 = P at h eP
  cases cS : noS s <;> cases cL : noL s <;> simp only [cS, cL] at h
  · obtain ⟨g, b1, l1, -⟩ := sideK_sound gaxS hS ha hb h
    obtain ⟨g', b2, l2, -⟩ := sideK_sound gaxL hL ha hb g
    obtain ⟨x, x', hf, v, v', A, B⟩ := core P _ _ eP b1 b2 l1 l2 g'
    exact ⟨x, x', hf, v, v', fun _ => ⟨⟨_, h⟩, A⟩, fun _ => ⟨⟨_, g⟩, B⟩⟩
  · obtain ⟨g, b1, l1, -⟩ := sideK_sound gaxS hS ha hb h
    obtain ⟨x, x', hf, v, v', A, B⟩ := core P _ _ eP b1 z21 l1 (z 21) g
    exact ⟨x, x', hf, v, v', fun _ => ⟨⟨_, h⟩, A⟩, fun c => by simp [cL] at c⟩
  · obtain ⟨g', b2, l2, -⟩ := sideK_sound gaxL hL ha hb h
    obtain ⟨x, x', hf, v, v', A, B⟩ := core P _ _ eP z40 b2 (z 40) l2 g'
    exact ⟨x, x', hf, v, v', fun c => by simp [cS] at c, fun _ => ⟨⟨_, h⟩, B⟩⟩
  · obtain ⟨x, x', hf, v, v', A, B⟩ := core P 0 0 eP z40 z21 (z 40) (z 21) h
    exact ⟨x, x', hf, v, v', fun c => by simp [cS] at c, fun c => by simp [cL] at c⟩
end
end T21.One
#print axioms T21.One.edK_sound
