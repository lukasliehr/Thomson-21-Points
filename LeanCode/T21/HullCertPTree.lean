import T21.HullCertPKernel
import T21.HullCertFit
import T21.HullCertFaces

/-! # Trees over the set of long edges

`V` is a set of functions `x`, `x e = true` when the edge `e < 57` is long. If every certificate gives its inequality for all `x` of `V`, no face has three long
edges and `V` is closed under the automorphisms, a tree that passes the test `tree` shows: some `x` of `V` belongs to an entry of the list. -/
noncomputable section
namespace T21.HC1
open Finset

/-- **One certificate as a statement on the set of long edges** -/
def CutOn (t : ℕ) (d : ℕ → ℕ) (x : ℕ → Bool) : Prop :=
  t + ∑ e ∈ range 57, (if x e = true then 1048575 - d e else d e - 1048575) ≤ 1073741824

/-- the certificate, the automorphism and the face with the number `i` -/
def TD.D (T : TD) (i : ℕ) : ℕ := block T.w T.DD i
def TD.g (T : TD) (i : ℕ) : ℕ := bt T.GG (456 * i) 456
def TD.f (T : TD) (i : ℕ) : ℕ := bt T.FE (24 * i) 24
/-- sum of the prices of the edge `e` -/
def TD.d (T : TD) (i e : ℕ) : ℕ := dd2 (T.D i) T.s T.z (bt T.E (16 * e) 16)

structure TDOK (T : TD) (V : (ℕ → Bool) → Prop) : Prop where
  cut : ∀ i < T.nD, ∀ x, V x → CutOn (Nat.shiftRight (T.D i) T.u) (T.d i) x
  aut : ∀ i < T.nG, (∀ e < 57, img (T.g i) e < 57) ∧ ∀ x, V x → ∃ x', V x' ∧ ∀ e < 57, x' e = x (img (T.g i) e)
  face : ∀ i < 38, ∀ x, V x → ¬ (x (Nat.land (T.f i) 255) = true ∧ x (Nat.land (Nat.shiftRight (T.f i) 8) 255) = true ∧ x (Nat.shiftRight (T.f i) 16) = true)

/-- some `x` of `V` has the long and the short edges of an entry of the list -/
def Listed (T : TD) (V : (ℕ → Bool) → Prop) : Prop :=
  ∃ x, V x ∧ ∃ p ∈ T.K, (∀ e, p.1.testBit e = true → x e = true) ∧ ∀ e, p.2.testBit e = true → x e = false

/-! ### Lists and masks -/
theorem bitN_eq (m e : ℕ) : bitN m e = m.testBit e := by
  have h : Nat.land (Nat.shiftRight m e) 1 = m / 2 ^ e % 2 := by rw [← Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  unfold bitN
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (m / 2 ^ e) (by norm_num : 0 < 2)
  generalize m / 2 ^ e % 2 = r at *
  interval_cases r <;> rfl
theorem on600_eq : on600 = 2 ^ 456 - 1 := by
  show 1 <<< 456 - 1 = _; rw [Nat.one_shiftLeft]

/-- the edges of `l` have the value `v`, and `m` is the mask of `l` -/
structure Side1 (x : ℕ → Bool) (v : Bool) (l : List ℕ) (m : ℕ) : Prop where
  nd : l.Nodup
  val : ∀ e ∈ l, e < 57 ∧ x e = v
  mask : ∀ e, m.testBit e = true ↔ e ∈ l

variable {T : TD} {V : (ℕ → Bool) → Prop} {x : ℕ → Bool} {v : Bool}

theorem Side1.nil : Side1 x v [] 0 := ⟨List.nodup_nil, by simp, by simp⟩
theorem addE_eq (l : List ℕ) (m e : ℕ) (k : List ℕ → ℕ → Bool) : addE l m e k = if m.testBit e = true then k l m else k (e :: l) (m + 2 ^ e) := by
  unfold addE
  rw [bitN_eq, Cls.force_eq]
  cases m.testBit e
  · show k (e :: l) (m + 1 <<< e) = _; rw [Nat.one_shiftLeft]; simp
  · simp
theorem addE_sound {l : List ℕ} {m e : ℕ} {k : List ℕ → ℕ → Bool} (h : addE l m e k = true) (S : Side1 x v l m) (he : e < 57) (hx : x e = v) :
    ∃ l' m', Side1 x v l' m' ∧ k l' m' = true := by
  rw [addE_eq] at h
  split_ifs at h with c
  · exact ⟨l, m, S, h⟩
  · have c : m.testBit e = false := by simpa using c
    refine ⟨_, _, ⟨List.nodup_cons.mpr ⟨fun i => ?_, S.nd⟩, fun a ha => ?_, fun a => ?_⟩, h⟩
    · rw [(S.mask e).mpr i] at c; cases c
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨he, hx⟩
      · exact S.val a ha
    · rw [add_bit c, Bool.or_eq_true, decide_eq_true_iff, S.mask, List.mem_cons]; tauto
theorem addE_some {l : List ℕ} {m e : ℕ} {k : List ℕ → ℕ → Bool} (h : addE l m e k = true) : ∃ l' m', k l' m' = true := by
  rw [addE_eq] at h; split_ifs at h <;> exact ⟨_, _, h⟩

theorem sumE_cons (E : ℕ) (f : ℕ → ℕ) (k : ℕ → Bool) (e : ℕ) (l : List ℕ) (acc : ℕ) :
    sumE E f (e :: l) k acc = sumE E f l k (Nat.add acc (f (Nat.land (Nat.shiftRight E (Nat.mul 16 e)) 65535))) := by
  conv_lhs => unfold sumE
  simp only [Cls.force_eq]; rfl
theorem sumE_eq (E : ℕ) (f : ℕ → ℕ) (k : ℕ → Bool) : ∀ (l : List ℕ) (acc : ℕ), sumE E f l k acc = k (acc + (l.map fun e => f (bt E (16 * e) 16)).sum)
  | [], acc => by rw [List.map_nil, List.sum_nil, Nat.add_zero]; rfl
  | e :: l, acc => by
    rw [sumE_cons, fld_eq E (Nat.mul 16 e) 16 (by norm_num), sumE_eq E f k l, List.map_cons, List.sum_cons, ← Nat.add_assoc]; rfl

theorem stay_sound {g m : ℕ} : ∀ {l : List ℕ}, stay g m l = true → ∀ e ∈ l, m.testBit (img g e) = true
  | [], _, e, he => by simp at he
  | a :: l, h, e, he => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases List.mem_cons.mp he with rfl | he
    · rwa [bitN_eq] at h1
    · exact stay_sound h2 e he

/-! ### Leaves -/
theorem leafC_sound (ok : TDOK T V) (hx : V x) {la lb : List ℕ} {ma mb i : ℕ} (A : Side1 x true la ma) (B : Side1 x false lb mb) (h : leafC T la lb i = true) : False := by
  unfold leafC at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have hi : i < T.nD := Nat.le_of_ble_eq_true h1
  rw [Cls.force_eq, sumE_eq, sumE_eq] at h2
  have h2 := Nat.le_of_ble_eq_true h2
  have c := ok.cut i hi x hx
  unfold CutOn at c
  rw [sum_ite] at c
  have a : (la.map fun e => Nat.sub 1048575 (T.d i e)).sum ≤ ∑ e ∈ (range 57).filter (fun e => x e = true), (1048575 - T.d i e) := by
    rw [← List.sum_toFinset _ A.nd]
    refine sum_le_sum_of_subset fun e he => ?_
    have := A.val e (List.mem_toFinset.mp he)
    exact mem_filter.mpr ⟨mem_range.mpr this.1, this.2⟩
  have b : (lb.map fun e => Nat.sub (T.d i e) 1048575).sum ≤ ∑ e ∈ (range 57).filter (fun e => ¬ x e = true), (T.d i e - 1048575) := by
    rw [← List.sum_toFinset _ B.nd]
    refine sum_le_sum_of_subset fun e he => ?_
    have := B.val e (List.mem_toFinset.mp he)
    exact mem_filter.mpr ⟨mem_range.mpr this.1, by rw [this.2]; simp⟩
  unfold TD.d TD.D at *
  omega

theorem leafT_sound (ok : TDOK T V) (hx : V x) {la : List ℕ} {ma i : ℕ} (A : Side1 x true la ma) (h : leafT T ma i = true) : False := by
  unfold leafT at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have hi : i < 38 := Nat.le_of_ble_eq_true h1
  rw [Cls.force_eq, fld_eq T.FE (Nat.mul 24 i) 24 (by norm_num)] at h2
  obtain ⟨a, h2⟩ := and2_iff.mp h2
  obtain ⟨b, c⟩ := and2_iff.mp h2
  rw [bitN_eq] at a b c
  exact ok.face i hi x hx ⟨(A.val _ ((A.mask _).mp a)).2, (A.val _ ((A.mask _).mp b)).2, (A.val _ ((A.mask _).mp c)).2⟩

theorem sub_mask {p m : ℕ} (h : Nat.beq (Nat.land p m) p = true) {e : ℕ} (he : p.testBit e = true) : m.testBit e = true := by
  have h : p &&& m = p := Nat.eq_of_beq_eq_true h
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at he; exact he.2
theorem leafK_sound (hx : V x) {la lb : List ℕ} {ma mb j : ℕ} (A : Side1 x true la ma) (B : Side1 x false lb mb) (h : leafK T ma mb j = true) : Listed T V := by
  unfold leafK at h
  cases e : List.drop j T.K with
  | nil => rw [e] at h; cases h
  | cons p L =>
    rw [e] at h
    obtain ⟨a, b⟩ := and2_iff.mp h
    have hp : p ∈ T.K := List.mem_of_mem_drop (by rw [e]; exact List.mem_cons_self ..)
    exact ⟨x, hx, p, hp, fun e he => (A.val e ((A.mask e).mp (sub_mask a he))).2, fun e he => (B.val e ((B.mask e).mp (sub_mask b he))).2⟩

/-! ### Automorphisms -/
theorem orb_cons (la lb0 : List ℕ) (ma mb0 e : ℕ) (k : List ℕ → ℕ → Bool) (i : ℕ) (gs l : List ℕ) (m : ℕ) (h : orb T la lb0 ma mb0 e k (i :: gs) l m = true) :
    i < T.nG ∧ stay (T.g i) ma la = true ∧ stay (T.g i) mb0 lb0 = true ∧ addE l m (img (T.g i) e) (orb T la lb0 ma mb0 e k gs) = true := by
  unfold orb at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  rw [Cls.force_eq, Cls.force_eq, fld_eq T.GG (Nat.mul 456 i) 456 on600_eq] at h2
  obtain ⟨a, h2⟩ := and2_iff.mp h2
  obtain ⟨b, c⟩ := and2_iff.mp h2
  exact ⟨Nat.le_of_ble_eq_true h1, a, b, c⟩
theorem orb_stay {la lb0 : List ℕ} {ma mb0 e : ℕ} {k : List ℕ → ℕ → Bool} : ∀ {gs l : List ℕ} {m : ℕ}, orb T la lb0 ma mb0 e k gs l m = true →
    ∀ i ∈ gs, i < T.nG ∧ stay (T.g i) ma la = true ∧ stay (T.g i) mb0 lb0 = true
  | [], _, _, _, i, hi => by simp at hi
  | j :: gs, l, m, h, i, hi => by
    obtain ⟨a, b, c, d⟩ := orb_cons _ _ _ _ _ _ _ _ _ _ h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨a, b, c⟩
    · obtain ⟨l', m', h'⟩ := addE_some d
      exact orb_stay h' i hi
theorem orb_sound (ok : TDOK T V) {la lb0 : List ℕ} {ma mb0 e : ℕ} {k : List ℕ → ℕ → Bool} (he : e < 57) : ∀ {gs l : List ℕ} {m : ℕ}, orb T la lb0 ma mb0 e k gs l m = true →
    Side1 x false l m → (∀ i ∈ gs, x (img (T.g i) e) = false) → ∃ l' m', Side1 x false l' m' ∧ k l' m' = true
  | [], l, m, h, S, _ => ⟨l, m, S, h⟩
  | j :: gs, l, m, h, S, no => by
    obtain ⟨a, b, c, d⟩ := orb_cons _ _ _ _ _ _ _ _ _ _ h
    obtain ⟨l', m', S', h'⟩ := addE_sound d S ((ok.aut j a).1 e he) (no j (List.mem_cons_self ..))
    exact orb_sound ok he h' S' fun i hi => no i (List.mem_cons_of_mem _ hi)

/-- the images of a list under an automorphism -/
theorem mapE_sound {g h : ℕ} {x' : ℕ → Bool} (gx : ∀ e < 57, x' e = x (img g e)) (lt : ∀ e < 57, img h e < 57) {k : List ℕ → ℕ → Bool} :
    ∀ {l : List ℕ} {l' : List ℕ} {m : ℕ}, mapE g h k l l' m = true → (∀ e ∈ l, e < 57 ∧ x e = v) → Side1 x' v l' m → ∃ l1 m1, Side1 x' v l1 m1 ∧ k l1 m1 = true
  | [], l', m, H, _, S => ⟨l', m, S, H⟩
  | e :: l, l', m, H, val, S => by
    replace H := (Cls.force_eq _ _).symm.trans H
    obtain ⟨h1, h2⟩ := and2_iff.mp H
    have h1 : img g (img h e) = e := Nat.eq_of_beq_eq_true h1
    obtain ⟨he, hv⟩ := val e (List.mem_cons_self ..)
    obtain ⟨l1, m1, S1, H1⟩ := addE_sound h2 S (lt e he) (by rw [gx _ (lt e he), h1, hv])
    exact mapE_sound gx lt H1 (fun a ha => val a (List.mem_cons_of_mem _ ha)) S1

/-- **A tree that passes the test** -/
theorem tree_sound (ok : TDOK T V) : ∀ (tr : Tree) {la lb : List ℕ} {ma mb : ℕ} {x : ℕ → Bool}, tree T tr la ma lb mb = true → V x →
    Side1 x true la ma → Side1 x false lb mb → Listed T V := by
  intro tr
  induction tr with
  | n e L S iL iS =>
    intro la lb ma mb x h hx A B
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    obtain ⟨hL, hS⟩ := and2_iff.mp h2
    have he : e < 57 := Nat.le_of_ble_eq_true h1
    cases c : x e
    · obtain ⟨l, m, B', k⟩ := addE_sound hS B he c
      exact iS k hx A B'
    · obtain ⟨l, m, A', k⟩ := addE_sound hL A he c
      exact iL k hx A' B
  | o e gs L S iL iS =>
    intro la lb ma mb x h hx A B
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    obtain ⟨hL, hS⟩ := and2_iff.mp h2
    have he : e < 57 := Nat.le_of_ble_eq_true h1
    cases c : x e
    · by_cases some : ∃ i ∈ gs, x (img (T.g i) e) = true
      · obtain ⟨i, hi, y⟩ := some
        obtain ⟨l, m, hS⟩ := addE_some hS
        obtain ⟨a, b1, b2⟩ := orb_stay hS i hi
        obtain ⟨x', hx', e'⟩ := (ok.aut i a).2 x hx
        have A1 : Side1 x' true la ma := ⟨A.nd, fun a ha => ⟨(A.val a ha).1, by
          rw [e' a (A.val a ha).1]; exact (A.val _ ((A.mask _).mp (stay_sound b1 a ha))).2⟩, A.mask⟩
        have B1 : Side1 x' false lb mb := ⟨B.nd, fun a ha => ⟨(B.val a ha).1, by
          rw [e' a (B.val a ha).1]; exact (B.val _ ((B.mask _).mp (stay_sound b2 a ha))).2⟩, B.mask⟩
        obtain ⟨l, m, A', k⟩ := addE_sound hL A1 he (by rw [e' e he, y])
        exact iL k hx' A' B1
      · obtain ⟨l, m, B', k⟩ := addE_sound hS B he c
        obtain ⟨l, m, B', k⟩ := orb_sound ok he k B' fun i hi => by
          cases d : x (img (T.g i) e)
          · rfl
          · exact absurd ⟨i, hi, d⟩ some
        exact iS k hx A B'
    · obtain ⟨l, m, A', k⟩ := addE_sound hL A he c
      exact iL k hx A' B
  | c i => intro la lb ma mb x h hx A B; exact (leafC_sound ok hx A B h).elim
  | t i => intro la lb ma mb x h hx A B; exact (leafT_sound ok hx A h).elim
  | k j => intro la lb ma mb x h hx A B; exact leafK_sound hx A B h
  | a g h S iS =>
    intro la lb ma mb x H hx A B
    obtain ⟨h1, H⟩ := and2_iff.mp H
    obtain ⟨h2, H⟩ := and2_iff.mp H
    have hg : g < T.nG := Nat.le_of_ble_eq_true h1
    have hh : h < T.nG := Nat.le_of_ble_eq_true h2
    replace H := (Cls.force_eq _ _).symm.trans H
    replace H := (Cls.force_eq _ _).symm.trans H
    rw [fld_eq T.GG (Nat.mul 456 g) 456 on600_eq, fld_eq T.GG (Nat.mul 456 h) 456 on600_eq] at H
    obtain ⟨x', hx', gx⟩ := (ok.aut g hg).2 x hx
    have lt := (ok.aut h hh).1
    obtain ⟨la', ma', A', H⟩ := mapE_sound (g := T.g g) (h := T.g h) gx lt H A.val Side1.nil
    obtain ⟨lb', mb', B', H⟩ := mapE_sound (g := T.g g) (h := T.g h) gx lt H B.val Side1.nil
    exact iS H hx' A' B'
end T21.HC1
#print axioms T21.HC1.tree_sound
