import T21.GenWStep

/-! # Soundness of the checker with 4 lanes: the bank and the loop -/

noncomputable section
namespace T21.GenW
open T21.Gen CAP
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {T : Atlas} {s : ℕ → Label → ℕ} {v0 : Label} {C0 : Gen.Cls} {C : Cls} {V : View} {φ : ℕ → Label} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

/-- lane `j` of the entry of the table for the degree `h`, the status `st` and the word with the number `i` -/
def tabVal4 (t : Tr) (st h i j : ℕ) : ℕ := t.get (h % 4 + 4 * st + 16 * (i / 3125)) / 2 ^ (128 * (i % 3125) + 32 * j) % 65536

/-- A word with unknown letters has in every lane at most the slack of every word that it stands for. -/
def TabOk (t : Tr) (h : ℕ) : Prop := ∀ j < 4, ∀ st ≤ 3, ∀ ps ds : List ℕ, ds.length = h → List.Forall₂ (Lets st) ps ds →
  tabVal4 t st h (wnum ps) j ≤ tabVal4 t 3 h (wnum ds) j

/-- The slacks `s j` of the vertices are at least the table values, for the root `v0`. -/
structure Slk (T : Atlas) (s : ℕ → Label → ℕ) (v0 : Label) (C : Cls) : Prop where
  d0 : deg T v0 = 7
  tab0 : TabOk C.t0 7
  tab1 : ∀ h, 4 ≤ h → h ≤ 7 → TabOk C.t1 h
  tab2 : ∀ h, 4 ≤ h → h ≤ 7 → TabOk C.t2 h
  bud : ∃ B : ℕ → ℕ, C.c = pk (fun j => 2147483647 - B j) ∧ (∀ j < 4, B j ≤ 2147483647) ∧ ∀ j < 4, ∑ v, s j v ≤ B j
  le0 : ∀ j < 4, ∀ u, T.edge v0 u → tabVal4 C.t0 3 7 (wnum (letters T v0 7 u)) j ≤ s j v0
  le1 : ∀ j < 4, ∀ v u, T.edge v v0 → T.edge v u → tabVal4 C.t1 3 (deg T v) (wnum (letters T v (deg T v) u)) j ≤ s j v
  le2 : ∀ j < 4, ∀ v u, T.edge v u → tabVal4 C.t2 3 (deg T v) (wnum (letters T v (deg T v) u)) j ≤ s j v

/-! ## Lanes -/

theorem M4_eq : M4 = packSum 32 4 fun _ => 65535 := by simp only [packSum, sum_range_succ, range_zero, sum_empty]; norm_num [M4]
theorem G4_eq : G4 = packSum 32 4 fun _ => 65536 := by simp only [packSum, sum_range_succ, range_zero, sum_empty]; norm_num [G4]
theorem H4_eq : H4 = packSum 32 4 fun _ => 2147483648 := by simp only [packSum, sum_range_succ, range_zero, sum_empty]; norm_num [H4]

theorem land_M4 (Z : ℕ) : Nat.land Z M4 = pk fun j => Z / 2 ^ (32 * j) % 65536 := by
  have lt : Nat.land Z M4 < 2 ^ (32 * 4) := lt_of_le_of_lt Nat.and_le_right (by rw [M4_eq]; exact packSum_lt 32 4 _ fun _ _ => by norm_num)
  rw [← packSum_slot 32 4 _ lt]
  refine packSum_congr _ _ fun j hj => ?_
  rw [slot_land, M4_eq, slot_packSum 32 4 _ (fun _ _ => by norm_num) j hj, land65535, slot_eq]
  exact Nat.mod_mod_of_dvd _ (by norm_num)

/-- the test of a bank whose lanes are all within the budgets -/
theorem lanes_ok {β B : ℕ → ℕ} (h : ∀ j < 4, β j ≤ B j) (hB : ∀ j < 4, B j ≤ 2147483647) (hc : c = pk fun j => 2147483647 - B j) :
    Nat.land (Nat.add (pk β) c) H4 = 0 := by
  have e : Nat.add (pk β) c = packSum 32 4 fun j => β j + (2147483647 - B j) := by rw [hc]; exact (packSum_add 32 4 _ _).symm
  rw [e, H4_eq]
  show (packSum 32 4 _ &&& packSum 32 4 _) = 0
  rw [packSum_and 32 4 _ _ (fun j hj => by have := h j hj; have := hB j hj; omega) (fun _ _ => by norm_num), ← pk_zero]
  refine packSum_congr _ _ fun j hj => ?_
  have h1 := h j hj; have h2 := hB j hj
  rw [show (2147483648 : ℕ) = 2 ^ 31 by norm_num, Nat.and_two_pow, Nat.testBit_lt_two_pow (by omega)]; rfl

theorem stat3 (V : View) : stat V ≤ 3 := by unfold stat; split_ifs <;> omega

theorem ent_eq (E : Enc w V) (t : Tr) (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) :
    ent t (Nat.land w low) (192 + 8 * h) (8 * i) = pk fun j => tabVal4 t (stat V) h i j := by
  have q4 := E.q28 4; have q7 := E.q28 7
  have b4 : Nat.land (Nat.shiftRight (Nat.land w low) 0) 255 = 255 - V.q 4 := by
    refine (by_eq _ 0).trans ?_
    rw [low_eq, byt_low (by norm_num)]; exact E.q 4 le_rfl (by norm_num)
  have b7 : Nat.land (Nat.shiftRight (Nat.land w low) 248) 255 = 255 - V.q 7 := by
    refine (by_eq _ 31).trans ?_
    rw [low_eq, byt_low (by norm_num)]; exact E.q 7 (by norm_num) le_rfl
  have es : sts (Nat.land w low) = 4 * stat V := by
    unfold sts stat
    rw [b4, b7, sel_eq, sel_eq, nbeq, nbeq]
    show (if _ then 0 else 4) + (if _ then 0 else 8) = _
    simp only [decide_eq_true_eq]; split_ifs <;> omega
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold ent
  rw [es, eh, land_M4]
  refine packSum_congr _ _ fun j _ => ?_
  unfold tabVal4
  show Nat.shiftRight (t.get (h % 4 + 4 * stat V + 16 * (8 * i / 25000))) (16 * (8 * i % 25000)) / _ % _ = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 16 * (8 * i % 25000) = 128 * (i % 3125) by omega,
    show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k, Nat.div_div_eq_div_mul, ← pow_add]

/-! ## Marking a vertex -/

theorem mark_sum (hx : V.id x) (hm : V.mark x = 0) (f : ℕ → ℕ) :
    ∑ y ∈ (Icc 1 V.n).filter (Function.update V.mark x 1 · ≠ 0), f y = f x + ∑ y ∈ (Icc 1 V.n).filter (V.mark · ≠ 0), f y := by
  have e : (Icc 1 V.n).filter (Function.update V.mark x 1 · ≠ 0) = insert x ((Icc 1 V.n).filter (V.mark · ≠ 0)) := by
    ext y; simp only [mem_filter, mem_insert]
    by_cases yx : y = x
    · subst yx; simp only [Function.update_self, true_or, iff_true]; exact ⟨mem_Icc.mpr hx, one_ne_zero⟩
    · simp only [Function.update_of_ne yx, yx, false_or]
  rw [e, sum_insert (by simp [hm])]

theorem Inv.marked (R : Gen.Real T z0 V 0 (fun _ => False) Hs φ) (hz : Inv s v0 b V φ) (hx : V.id x) (hm : V.mark x = 0) {ε : ℕ → ℕ}
    (h : ∀ j < 4, ε j ≤ s j (φ x)) :
    Gen.Real T z0 { V with mark := Function.update V.mark x 1 } 0 (fun _ => False) Hs φ ∧
      Inv s v0 (Nat.add b (pk ε)) { V with mark := Function.update V.mark x 1 } φ := by
  refine ⟨R.marked hx hm (r := 0) (Nat.zero_le _), hz.1, ?_⟩
  obtain ⟨-, β, rfl, k⟩ := hz
  refine ⟨fun j => β j + ε j, (packSum_add 32 4 _ _).symm, fun j hj => ?_⟩
  have := mark_sum hx hm fun y => s j (φ y)
  have k := k j hj; have h := h j hj
  show β j + ε j ≤ ∑ y ∈ (Icc 1 V.n).filter (Function.update V.mark x 1 · ≠ 0), s j (φ y)
  rw [this]; omega

/-- No lane of the bank is above its budget. -/
theorem Inv.budget (R : Gen.Real T z0 V 0 (fun _ => False) Hs φ) (hz : Inv s v0 b V φ) {B : ℕ → ℕ} (hB : ∀ j < 4, ∑ v, s j v ≤ B j) :
    ∃ β, b = pk β ∧ ∀ j < 4, β j ≤ B j := by
  obtain ⟨-, β, e, k⟩ := hz
  refine ⟨β, e, fun j hj => (k j hj).trans (le_trans ?_ (hB j hj))⟩
  rw [← sum_image (f := s j) (g := φ) fun x hx y hy e => R.map.inj _ _ (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) e]
  exact sum_le_sum_of_subset (subset_univ _)

/-! ## The bank -/

theorem bank_tail {t : Tr} {u : ℕ} (hr : r.has G) : (bank t c v u w b hs r).has G :=
  has_sel (has_sel (Or.inr hr) (has_sel (Or.inr hr) hr)) (Or.inr hr)
theorem bankT_tail {u : ℕ} (hr : r.has G) : (bankT C v u w b hs r).has G :=
  has_sel (bank_tail hr) (has_sel (bank_tail hr) (bank_tail hr))

theorem bank_ok (t : Tr) (X : Ctx T z0 C0) (R : Gen.Real T z0 V 0 (fun _ => False) Hs φ) (E : Enc w V) (hz : Inv s v0 b V φ)
    (hB : ∃ B : ℕ → ℕ, c = pk (fun j => 2147483647 - B j) ∧ (∀ j < 4, B j ≤ 2147483647) ∧ ∀ j < 4, ∑ v, s j v ≤ B j)
    {i u : ℕ} (hi : i ≤ 31) (hu : u ≤ 31) (tab : V.id i → TabOk t (deg T (φ i)))
    (le : V.id i → ∀ j < 4, ∀ u, T.edge (φ i) u → tabVal4 t 3 (deg T (φ i)) (wnum (letters T (φ i) (deg T (φ i)) u)) j ≤ s j (φ i)) (r : Ag) :
    (bank t c (8 * i) (8 * u) w b (Hs.map hole) r).has (St T s v0) := by
  have S : St T s v0 w b (Hs.map hole) := ⟨V, φ, Hs, R, E, rfl, hz⟩
  have n28 := E.n28
  unfold bank
  rw [at_mk, by_eq, by_eq, sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : byt w (768 + i) = 0
  swap
  · rw [if_neg (by simpa using h1)]; exact S.keep r
  rw [if_pos (by simpa using h1)]
  by_cases h2 : byt w i = 0
  · rw [if_pos (by simpa using h2)]; exact S.keep r
  rw [if_neg (by simpa using h2)]
  have i1 : 1 ≤ i := by rcases Nat.eq_zero_or_pos i with rfl | h; exacts [absurd h1 E.mark1.1, h]
  have i28 : i ≤ 28 := by by_contra k; exact E.mark1.2 i (by omega) hi h1
  rw [E.lab i i1 i28, code] at h2
  have l0 : V.lab i ≠ 0 := fun h => h2 (by rw [if_pos h])
  have ii : V.id i := ⟨i1, by by_contra k; exact l0 (E.blank i (by omega)).1⟩
  have i23 : i ≤ 21 := ii.2.trans E.n28
  have m0 : V.mark i = 0 := by rw [← E.mark i i1 i28]; exact h1
  have hl := R.lab i ii l0
  have tab := tab ii
  have le := le ii
  obtain ⟨d4, d7⟩ := X.reg (φ i)
  have le28 : ∀ a b, V.τ a b ≤ 28 := fun a b => by
    by_cases k : V.τ a b = 0
    · omega
    · have := (R.map.dom _ _ k).2.2.2; omega
  have t0 : ∀ b, V.τ 0 b = 0 := fun b => by by_contra k; have := (R.map.dom _ _ k).1.1; omega
  obtain ⟨ε, ev, hv⟩ : ∃ ε : ℕ → ℕ, val t (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (byt w i) (8 * u) = pk ε ∧
      ∀ j < 4, ε j ≤ s j (φ i) := by
    rw [E.lab i i1 i28, code, if_neg l0, hl]
    obtain ⟨n, hn⟩ : ∃ n, deg T (φ i) = n + 4 := ⟨deg T (φ i) - 4, by omega⟩
    have en : Nat.sub (Nat.shiftRight (192 + 8 * deg T (φ i)) 3) 25 = n + 3 := by
      rw [show 192 + 8 * deg T (φ i) = 8 * (24 + deg T (φ i)) by ring, shr3]; show 24 + _ - 25 = _; omega
    unfold val
    rw [en]
    rcases Nat.lt_or_ge 28 u with u29 | u28
    · -- no label
      have st : Gen.wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (ent t (Nat.land w low) (192 + 8 * deg T (φ i))) (n + 3) (8 * u) 0 =
          Gen.wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (ent t (Nat.land w low) (192 + 8 * deg T (φ i))) (n + 2)
            (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (8 * u)) 255) (Nat.add (dig (Nat.land w low) (8 * u)) (Nat.mul 5 0)) := rfl
      have z : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (8 * u)) 255 = 0 := by
        rw [by_eq, low_eq, byt_low (by omega), show Nat.mul 32 (8 * i) = 8 * (32 * i) by show 32 * (8 * i) = _; ring, shr, byt_div, E.third u i hu i1 i23,
          (R.zero (by omega)).1]
      rw [st, z, wrd_zero E t0 i1 i23]
      exact ⟨fun _ => 0, pk_zero.symm, fun _ _ => Nat.zero_le _⟩
    · have := E.word_val le28 t0 i1 i23 (ent t (Nat.land w low) (192 + 8 * deg T (φ i))) (n + 3) u 0 u28
      rw [mul_zero] at this
      rw [this]
      by_cases wz : V.walk i (n + 3) u = 0
      · rw [if_pos wz]; exact ⟨fun _ => 0, pk_zero.symm, fun _ _ => Nat.zero_le _⟩
      rw [if_neg wz, ent_eq E _ d4 d7]
      refine ⟨_, rfl, fun j hj => ?_⟩
      have u0 : V.τ u i ≠ 0 := fun h => wz (by rw [View.walk, h, R.walk_zero])
      have iu := (R.map.dom _ _ u0).1
      have F := R.word (x := i) X.reg (n + 3) u iu wz
      have e : T.edge (φ i) (φ u) := X.ht.rev (R.map.edge _ _ u0).1
      refine le_trans ?_ (le j hj _ e)
      have := tab j hj (stat V) (stat3 V) (V.word i (n + 3 + 1) u) (letters T (φ i) (n + 3 + 1) (φ u))
        (by rw [letters_len]; omega) (F.imp fun p d ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp_right fun ⟨h4, h5⟩ => ⟨h4, fun k => by
          subst k; unfold stat; rw [if_neg (by omega)]; split_ifs <;> omega, fun k => by
          subst k; unfold stat; rw [if_neg (show ¬V.q 7 = 0 by omega)]; split_ifs <;> omega⟩⟩)
      rw [hn] at this ⊢
      exact this
  obtain ⟨R2, hz2⟩ := hz.marked R ii m0 hv
  obtain ⟨B, hc, hB1, hB2⟩ := hB
  obtain ⟨β, e, bd⟩ := hz2.budget R2 hB2
  unfold bank1
  rw [ev, e, lanes_ok bd hB1 hc, sel_eq, if_pos (by rfl), ← e]
  refine Or.inl ⟨_, φ, Hs, R2, ?_, rfl, hz2⟩
  have := E.one_mark ii.1 ii.2 m0
  convert this using 1
  show w + Nat.shiftLeft 1 (Nat.add 6144 (8 * i)) = _
  rw [at_mk, shl]

theorem bankT_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (S : St T s v0 w b hs) {i u : ℕ} (hi : i ≤ 31) (hu : u ≤ 31) (r : Ag) :
    (bankT C (8 * i) (8 * u) w b hs r).has (St T s v0) := by
  obtain ⟨V, φ, Hs, R, E, rfl, hz⟩ := S
  have go := fun t => bank_ok t X R E hz K.bud hi hu
  unfold bankT
  rw [sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : i = 1
  · subst h1
    rw [if_pos (by simp)]
    refine go _ (fun _ => by rw [hz.1, K.d0]; exact K.tab0) (fun _ => ?_) r
    rw [hz.1, K.d0]; exact K.le0
  rw [if_neg (by simp; omega)]
  have reg := X.reg (φ i)
  split_ifs with h2
  · exact go _ (fun _ => K.tab2 _ reg.1 reg.2) (fun _ j hj u e => K.le2 j hj _ u e) r
  · refine go _ (fun _ => K.tab1 _ reg.1 reg.2) (fun _ j hj u e => K.le1 j hj _ u ?_ e) r
    have h2 : ¬byt w (32 * 1 + i) = 0 := fun h => h2 (by
      rw [show Nat.add 256 (8 * i) = 8 * (32 * 1 + i) by show 256 + 8 * i = _; ring, by_eq, h]; rfl)
    rw [E.third i 1 hi le_rfl (by norm_num)] at h2
    have := (R.map.edge i 1 (by omega)).1
    rwa [hz.1] at this

/-! ## The loop -/

theorem step_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (S : St T s v0 w b hs) (t : ℕ) (r : Ag) :
    (step C ok t w b hs r).has (St T s v0) := by
  obtain ⟨i, hi, e1⟩ := land248 t
  obtain ⟨j, hj, e2⟩ := land248 (Nat.shiftRight t 5)
  refine has_sel (has_sel ?_ ?_) (has_sel ?_ (fin_ok X hok S _ _))
  · show (thr (nth _ hs) (Nat.land (Nat.shiftRight t 5) 248) (del _ hs) w b r (Ag.cons w b hs r)).has _
    rw [e2]; exact thr_ok X S _ _ _
  · rw [e1]; exact split_ok X S hi r
  · rw [e1, e2]; exact bankT_ok X K S hi hj r

theorem step_tail (hr : r.has G) (t : ℕ) : (step C ok t w b hs r).has G :=
  has_sel (has_sel (thr2_tail hr (Or.inr hr)) (split_tail hr)) (has_sel (bankT_tail hr) (fin_tail hr _))

theorem go_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (f : ℕ) :
    ∀ t A, A.has (St T s v0) → (go C ok f t A).has (St T s v0) := by
  induction f with
  | zero => intro t A h; exact h
  | succ f ih =>
    intro t A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ _ (h.elim (fun S => step_ok X K hok S t r) fun hr => step_tail hr t)

theorem runs_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (L : List ℕ) :
    ∀ A, A.has (St T s v0) → (runs C ok L A).has (St T s v0) := by
  induction L with
  | nil => intro A h; exact h
  | cons t L ih =>
    intro A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ (go_ok X K hok _ _ _ h)

/-- If the checker ends with an empty agenda, no state of the first agenda is a part of `T`. -/
theorem runs_sound (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) {L : List ℕ} {A : Ag}
    (h : (runs C ok L A).done = true) : ¬A.has (St T s v0) := by
  intro hA
  have := runs_ok X K hok L A hA
  cases hr : runs C ok L A with
  | nil => rw [hr] at this; exact this
  | cons w b hs r => rw [hr] at h; exact Bool.false_ne_true h

end T21.GenW
