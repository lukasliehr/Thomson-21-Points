import T21.NearKer
import T21.OneNP
import T21.CovSound

/-! # Soundness of the kernel test `T21/NearKer.lean`: from the pieces of a hull to bounds of all products -/
noncomputable section
namespace T21.Near
open T21.One T21.One.K CaseGeometry T21.Cov T21.Cov.K T21.Near.K

/-- The bounds of a table hold for the configuration `Y` with the labelling `σ`. -/
def TabAt (K : TB) (Y : Config) (σ : Equiv.Perm Label) : Prop := ∀ i < 21, ∀ j < i,
  (lw K i j : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ∧ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ≤ up K i j
/-- The edges of `R` with a bit in `b` are not long. -/
def Sh (R : RW) (b : ℕ) (Y : Config) (σ : Equiv.Perm Label) : Prop :=
  ∀ k < 57, b.testBit k = true → chord Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z)) ≤ con%
theorem Sh.zero (R : RW) (Y : Config) (σ : Equiv.Perm Label) : Sh R 0 Y σ := fun k _ h => by rw [Nat.zero_testBit] at h; cases h
/-- The bounds of a table hold for all minimizers with the hull `R` whose edges in `b` are not long. -/
def Tab (R : RW) (b : ℕ) (K : TB) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Sh R b Y σ → TabAt K Y σ
/-- A claim holds. -/
def FcAt (f : Fc) (Y : Config) (σ : Equiv.Perm Label) : Prop :=
  f.i ≠ 0 ∧ if f.s = true then 1000000 * (1 + product Y (σ (lb27 f.i)) (σ (lb27 f.j))) ≤ f.b else (f.b : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 f.i)) (σ (lb27 f.j)))
/-- A claim holds for all minimizers with the hull `R` and the bounds `K`. -/
def FcOK (R : RW) (K : TB) (f : Fc) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → TabAt K Y σ → FcAt f Y σ
/-- What a list of pieces gives. -/
def PcOK (R : RW) (L : List NP) : Prop := ∀ P ∈ L, NearP R P ∧ ∀ c ∈ P.cs, ∀ q ∈ c.ps, q.i < 21 ∧ q.j < q.i

section
variable {R : RW} {K : TB} {f : Fc} {Y : Config} {σ : Equiv.Perm Label}
/-- The bounds of a pair, if the claim is false. -/
theorem bnd (h : TabAt K Y σ) (n : ¬FcAt f Y σ) (f0 : f.i = 0 ∨ (f.i < 21 ∧ f.j < f.i)) {i j : ℕ} (hi : i < 21) (hj : j < i) :
    (lwA K f i j : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ∧ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ≤ upA K f i j := by
  obtain ⟨a, b⟩ := h i hi j hj
  unfold lwA upA
  constructor
  · cases c : (f.s && (Nat.beq f.i i && Nat.beq f.j j))
    · exact a
    · simp only [Bool.and_eq_true] at c
      obtain ⟨c1, c2, c3⟩ := c
      have c2 := Nat.eq_of_beq_eq_true c2
      have c3 := Nat.eq_of_beq_eq_true c3
      subst c2 c3
      have : ¬ 1000000 * (1 + product Y (σ (lb27 f.i)) (σ (lb27 f.j))) ≤ f.b := fun g => n ⟨by omega, by rw [if_pos c1]; exact g⟩
      exact (not_le.mp this).le
  · cases c : (!f.s && (Nat.beq f.i i && Nat.beq f.j j))
    · exact b
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
      obtain ⟨c1, c2, c3⟩ := c
      have c2 := Nat.eq_of_beq_eq_true c2
      have c3 := Nat.eq_of_beq_eq_true c3
      subst c2 c3
      have : ¬ (f.b : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 f.i)) (σ (lb27 f.j))) := fun g => n ⟨by omega, by rw [if_neg (by rw [c1]; decide)]; exact g⟩
      exact (not_le.mp this).le

theorem cdK_sum (B : ∀ i < 21, ∀ j < i, (lwA K f i j : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ∧
      1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ≤ upA K f i j) : ∀ {ps : List Pa}, (∀ P ∈ ps, P.i < 21 ∧ P.j < P.i) →
    (ps.all fun P => Nat.beq P.a2 0 && Nat.beq P.b2 0) = true →
    (psS K f ps : ℝ) - ngS K f ps ≤ 1000000 * (ps.map fun q => pv q (product Y (σ (lb27 q.j)) (σ (lb27 q.i)))).sum
  | [], _, _ => by simp [psS, ngS]
  | P :: ps, V, H => by
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at H
    have ih := cdK_sum B (fun q hq => V q (List.mem_cons_of_mem _ hq)) H.2
    obtain ⟨v1, v2⟩ := V P (List.mem_cons_self ..)
    obtain ⟨b1, b2⟩ := B _ v1 _ v2
    have e : product Y (σ (lb27 P.i)) (σ (lb27 P.j)) = product Y (σ (lb27 P.j)) (σ (lb27 P.i)) := real_inner_comm ..
    rw [e] at b1 b2
    rw [List.map_cons, List.sum_cons]
    simp only [psS, ngS, ps1, ng1, Nat.add_eq, Nat.mul_eq]
    push_cast
    generalize (ps.map fun q => pv q (product Y (σ (lb27 q.j)) (σ (lb27 q.i)))).sum = s at *
    unfold pv
    rw [Nat.eq_of_beq_eq_true H.1.1, Nat.eq_of_beq_eq_true H.1.2]
    have p1 := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α := ℝ) P.a1)
    have p2 := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg (α := ℝ) P.b1)
    generalize product Y (σ (lb27 P.j)) (σ (lb27 P.i)) = x at *
    push_cast
    linarith

/-- A tree contradicts the assumption that the claim is false. -/
theorem ntK_sound {L : List NP} (hL : PcOK R L) (hY : minimizes Y) {A : Faceted Y} (fit : Fits R A σ)
    (h : TabAt K Y σ) (n : ¬FcAt f Y σ) (f0 : f.i = 0 ∨ (f.i < 21 ∧ f.j < f.i)) :
    ∀ (T : Nt) (s : ℕ), ntK L K f T s = true → Cells R s Y σ → False := by
  intro T
  induction T with
  | lf p c =>
    intro s H C
    simp only [ntK, Bool.and_eq_true] at H
    obtain ⟨h1, h2, h3, h4⟩ := H
    have h1 : p < L.length := Nat.blt_eq.mp h1
    rw [List.getD_eq_getElem _ _ h1] at h2 h3 h4
    obtain ⟨N, V⟩ := hL _ (List.getElem_mem h1)
    generalize L[p] = P at *
    have h2 : c < P.cs.length := Nat.blt_eq.mp h2
    rw [List.getD_eq_getElem _ _ h2] at h3
    have me := List.getElem_mem h2
    generalize P.cs[c] = d at *
    have C' : Cells R P.st Y σ := fun k hk => by
      have := allN_sound h4 k hk
      simp only [leS, Bool.and_eq_true] at this
      obtain ⟨⟨a, b⟩, a', b'⟩ := this
      exact Cell.mono (Nat.blt_eq.mp a) (Nat.le_of_ble_eq_true a') (Nat.le_of_ble_eq_true b') (Nat.le_of_ble_eq_true b) (C k hk)
    have G := N Y hY A σ fit C' d me
    simp only [cdK, Bool.and_eq_true] at h3
    have S := cdK_sum (fun i hi j hj => bnd h n f0 hi hj) (V d me) h3.1
    have h3 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h3.2)
    simp only [Nat.add_eq, Nat.mul_eq] at h3
    push_cast at h3
    norm_num at G
    linarith
  | nd k m a b ia ib =>
    intro s H C
    simp only [ntK, Bool.and_eq_true] at H
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := H
    rcases split_cells (Nat.blt_eq.mp h1) (Nat.blt_eq.mp h2) (Nat.blt_eq.mp h3) (Nat.le_of_ble_eq_true h4) C with C | C
    · exact ia _ h5 C
    · exact ib _ h6 C
end

theorem ndx_eq : ∀ i < 61, ndx.getD i 0 = nx i := by decide +kernel
theorem ivK_sound {s l u : ℕ} (w : loS s ≤ 60) (hs : hiS s ≤ 60) (H : ivK s l u = true) {Y : Config} (un : ∀ i, ‖Y i‖ = 1) {y z : Label}
    (h1 : (l : ℝ) ≤ 1000000 * (1 + product Y y z)) (h2 : 1000000 * (1 + product Y y z) ≤ u) : Cell s Y y z := by
  simp only [ivK, Bool.and_eq_true, Bool.or_eq_true] at H
  obtain ⟨a, b⟩ := H
  have A : loS s ≠ 0 → nod (loS s) ≤ product Y y z ∧ (loS s < 20 ∨ 1479800 ≤ l) := fun n => by
    rcases a with a | ⟨a, c⟩
    · exact absurd (Nat.eq_of_beq_eq_true a) n
    · refine ⟨?_, c.imp Nat.blt_eq.mp Nat.le_of_ble_eq_true⟩
      have a := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true a)
      rw [ndx_eq _ (by omega)] at a
      simp only [Nat.add_eq, Nat.mul_eq] at a
      push_cast at a
      unfold nod; linarith
  have B : hiS s ≠ 60 → product Y y z ≤ nod (hiS s) ∧ (21 < hiS s ∨ u < 1479800) := fun n => by
    rcases b with b | ⟨b, c⟩
    · exact absurd (Nat.eq_of_beq_eq_true b) n
    · refine ⟨?_, c.imp Nat.blt_eq.mp Nat.blt_eq.mp⟩
      have b := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true b)
      rw [ndx_eq _ (by omega)] at b
      simp only [Nat.add_eq, Nat.mul_eq] at b
      push_cast at b
      unfold nod; linarith
  rcases le_or_gt (chord Y y z) con% with c | c
  · have t := not_lt.mp ((not_congr (Face.long_iff un y z)).mp (not_lt.mpr c))
    refine .inl ⟨c, ?_, fun g => (A (by omega)).1, fun g => (B (by omega)).1⟩
    by_contra! g
    rcases (B (by omega)).2 with q | q
    · omega
    · have : (u : ℝ) < 1479800 := by exact_mod_cast q
      linarith
  · have t := (Face.long_iff un y z).mp c
    refine .inr ⟨c, ?_, fun g => (A (by omega)).1, fun g => (B (by omega)).1⟩
    by_contra! g
    rcases (A (by omega)).2 with q | q
    · omega
    · have : (1479800 : ℝ) ≤ l := by exact_mod_cast q
      linarith

/-- **A claim.** -/
theorem clK_sound {R : RW} {K : TB} {L : List NP} (hL : PcOK R L) {c : Cl} (H : clK R L K c = true) : FcOK R K c.f := by
  intro Y hY A σ fit h
  by_contra n
  simp only [clK, Bool.and_eq_true, Bool.or_eq_true] at H
  obtain ⟨h0, h1, h2⟩ := H
  have f0 : c.f.i = 0 ∨ (c.f.i < 21 ∧ c.f.j < c.f.i) := h0.imp Nat.eq_of_beq_eq_true fun g => ⟨Nat.blt_eq.mp g.1, Nat.blt_eq.mp g.2⟩
  refine ntK_sound hL hY fit h n f0 _ _ h2 fun k hk => ?_
  have := allN_sound h1 k hk
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨a, b⟩, w1, w2⟩, I⟩ := this
  obtain ⟨b1, b2⟩ := bnd h n f0 (Nat.blt_eq.mp b) (Nat.blt_eq.mp a)
  exact (ivK_sound (Nat.le_of_ble_eq_true w1) (Nat.le_of_ble_eq_true w2) I hY.1.2 b1 b2).symm

/-! ### The table is changed -/
theorem fld_bit (T p : ℕ) {b : ℕ} (hb : b < 32) : (fld T p).testBit b = T.testBit (32 * p + b) := by
  change ((T >>> (32 * p)) % 2 ^ 32).testBit b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hb, Bool.true_and]
theorem fld_lt (T p : ℕ) : fld T p < 2 ^ 32 := Nat.mod_lt _ (by decide)
theorem shl_bit' {s : ℕ} (hs : s < 2 ^ 32) (k i : ℕ) {b : ℕ} (hb : b < 32) :
    (s <<< (32 * k)).testBit (32 * i + b) = (decide (i = k) && s.testBit b) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i k with h | h | h
  · rw [decide_eq_false (by omega), decide_eq_false h.ne]; rfl
  · rw [h, decide_eq_true (by omega), decide_eq_true rfl, Nat.add_sub_cancel_left]
  · rw [decide_eq_true (by omega), decide_eq_false h.ne', Bool.true_and, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem pt_fld (T p : ℕ) {v : ℕ} (hv : v < 2 ^ 32) {i : ℕ} (hi : i < 210) : fld (K.pt T p v) i = if i = p then v else fld T i := by
  have bit : ∀ b < 32, (fld (K.pt T p v) i).testBit b = if i = p then v.testBit b else (fld T i).testBit b := by
    intro b hb
    rw [fld_bit _ _ hb, fld_bit _ _ hb]
    unfold K.pt
    generalize eN : (6720 : ℕ) = N
    have pe : Nat.lor (Nat.land T (Nat.xor (Nat.sub (Nat.pow 2 N) 1) (Nat.shiftLeft 4294967295 (Nat.mul 32 p)))) (Nat.shiftLeft v (Nat.mul 32 p)) =
      (T &&& ((2 ^ N - 1) ^^^ ((2 ^ 32 - 1) <<< (32 * p)))) ||| (v <<< (32 * p)) := rfl
    rw [pe, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, shl_bit' (by decide) p i hb, shl_bit' hv p i hb,
      Nat.testBit_two_pow_sub_one, decide_eq_true hb, decide_eq_true (by omega : 32 * i + b < N)]
    by_cases e : i = p <;> simp [e]
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 32
  · rw [bit b hb]; split_ifs <;> rfl
  · have g : 2 ^ 32 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hb)
    rw [Nat.testBit_lt_two_pow ((fld_lt _ _).trans_le g)]
    split_ifs
    · rw [Nat.testBit_lt_two_pow (hv.trans_le g)]
    · rw [Nat.testBit_lt_two_pow ((fld_lt _ _).trans_le g)]

theorem tri_mono : ∀ i < 21, ∀ i' < 21, i < i' → i * (i - 1) / 2 + i ≤ i' * (i' - 1) / 2 := by decide +kernel
theorem pix_eq (i : ℕ) (hi : i < 21) (j : ℕ) (hj : j < i) : pix i j < 210 ∧ ∀ i' < 21, ∀ j' < i', pix i j = pix i' j' → i = i' ∧ j = j' := by
  have e : ∀ i j, pix i j = i * (i - 1) / 2 + j := fun _ _ => rfl
  refine ⟨?_, fun i' hi' j' hj' h => ?_⟩
  · rw [e]
    have := (by decide +kernel : ∀ i < 21, i * (i - 1) / 2 + i ≤ 210) i hi
    omega
  · rw [e, e] at h
    rcases lt_trichotomy i i' with c | rfl | c
    · have := tri_mono i hi i' hi' c; omega
    · exact ⟨rfl, by omega⟩
    · have := tri_mono i' hi' i hi c; omega

theorem fit_auto {R : RW} {Y : Config} {A : Faceted Y} {σ g : Equiv.Perm Label} (f : Fits R A σ) (h : ∀ i j : Label, ad R (g i) (g j) = ad R i j) :
    Fits R A (g.trans σ) := fun i j => (f (g i) (g j)).trans (h i j)
/-- An automorphism as a permutation of the labels. -/
theorem au_perm {R : RW} {m : Au} (h : auK R m = true) : ∃ g : Equiv.Perm Label, (∀ i : Label, (g i).val = gg m i) ∧ ∀ i j : Label, ad R (g i) (g j) = ad R i j := by
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
  have lt : ∀ i < 21, gg m i < 21 := fun i hi => Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (allN_all h1 i hi)).1
  have ne : ∀ i < 21, ∀ j < i, gg m i ≠ gg m j := fun i hi j hj e => by
    have := allN_all (Bool.and_eq_true_iff.mp (allN_all h1 i hi)).2 j hj
    change (!Nat.beq (gg m i) (gg m j)) = true at this
    rw [e, Nat.beq_refl] at this
    exact Bool.false_ne_true this
  let f : Label → Label := fun i => ⟨gg m i, lt i i.isLt⟩
  have inj : Function.Injective f := by
    intro i j e
    have e : gg m i = gg m j := congrArg Fin.val e
    rcases lt_trichotomy i.val j.val with c | c | c
    · exact absurd e.symm (ne j j.isLt i c)
    · exact Fin.ext c
    · exact absurd e (ne i i.isLt j c)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => rfl, fun i j => ?_⟩
  have := allN_all (allN_all h2 i i.isLt) j j.isLt
  revert this
  change (Bool.xor (ad R i j) (!ad R (gg m i) (gg m j))) = true → ad R (gg m i) (gg m j) = ad R i j
  cases ad R i j <;> cases ad R (gg m i) (gg m j) <;> simp

/-- One claim, moved by one automorphism. -/
theorem new_sound {R : RW} {f : Fc} {m : Au} {lo hi z : ℕ} (hz : z = 0) (hT : Tab R z ⟨lo, hi⟩) (hF : ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Sh R z Y σ → FcAt f Y σ)
    (hM : auK R m = true) (f1 : f.i < 21) (f2 : f.j < f.i) (fb : f.b < 2 ^ 32) : Tab R z ⟨nlo f m lo, nhi f m hi⟩ := by
  intro Y hY A σ fit w i hi' j hj
  obtain ⟨a, b⟩ := hT Y hY A σ fit w i hi' j hj
  obtain ⟨g, gv, ga⟩ := au_perm hM
  have Q := (hF Y hY A (g.trans σ) (fit_auto fit ga) (hz ▸ Sh.zero R Y _)).2
  rw [Equiv.trans_apply, Equiv.trans_apply] at Q
  have e1 : g (lb27 f.i) = lb27 (gg m f.i) := Fin.ext (by
    rw [gv, val_lb27 f1, val_lb27]; have := (g (lb27 f.i)).isLt; rwa [gv, val_lb27 f1] at this)
  have e2 : g (lb27 f.j) = lb27 (gg m f.j) := Fin.ext (by
    rw [gv, val_lb27 (f2.trans f1), val_lb27]; have := (g (lb27 f.j)).isLt; rwa [gv, val_lb27 (f2.trans f1)] at this)
  have l1 : gg m f.i < 21 := by have := (g (lb27 f.i)).isLt; rwa [gv, val_lb27 f1] at this
  have l2 : gg m f.j < 21 := by have := (g (lb27 f.j)).isLt; rwa [gv, val_lb27 (f2.trans f1)] at this
  have ne : gg m f.i ≠ gg m f.j := fun h => by
    have := g.injective (Fin.ext (by rw [e1, e2, h]) : g (lb27 f.i) = g (lb27 f.j))
    have := congrArg Fin.val this
    rw [val_lb27 f1, val_lb27 (f2.trans f1)] at this; omega
  rw [e1, e2] at Q
  -- the claim for the pair `max, min`
  have Q' : if f.s = true then 1000000 * (1 + product Y (σ (lb27 (max (gg m f.i) (gg m f.j)))) (σ (lb27 (min (gg m f.i) (gg m f.j))))) ≤ f.b else
      (f.b : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 (max (gg m f.i) (gg m f.j)))) (σ (lb27 (min (gg m f.i) (gg m f.j))))) := by
    rcases le_total (gg m f.i) (gg m f.j) with l | l
    · rw [max_eq_right l, min_eq_left l, show product Y (σ (lb27 (gg m f.j))) (σ (lb27 (gg m f.i))) = product Y (σ (lb27 (gg m f.i))) (σ (lb27 (gg m f.j))) from real_inner_comm ..]
      exact Q
    · rw [max_eq_left l, min_eq_right l]; exact Q
  have mx : max (gg m f.i) (gg m f.j) < 21 := max_lt l1 l2
  have mn : min (gg m f.i) (gg m f.j) < max (gg m f.i) (gg m f.j) := by omega
  have goal : ((fld (bif !f.s && Nat.blt (fld lo (pix (max (gg m f.i) (gg m f.j)) (min (gg m f.i) (gg m f.j)))) f.b then K.pt lo (pix (max (gg m f.i) (gg m f.j)) (min (gg m f.i) (gg m f.j))) f.b else lo) (pix i j) : ℕ) : ℝ) ≤
      1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ∧ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ≤
      ((fld (bif f.s && Nat.blt f.b (fld hi (pix (max (gg m f.i) (gg m f.j)) (min (gg m f.i) (gg m f.j)))) then K.pt hi (pix (max (gg m f.i) (gg m f.j)) (min (gg m f.i) (gg m f.j))) f.b else hi) (pix i j) : ℕ) : ℝ) := by
    generalize max (gg m f.i) (gg m f.j) = u at *
    generalize min (gg m f.i) (gg m f.j) = v at *
    have pi := (pix_eq i hi' j hj).1
    have a : ((fld lo (pix i j) : ℕ) : ℝ) ≤ 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) := a
    have b : 1000000 * (1 + product Y (σ (lb27 i)) (σ (lb27 j))) ≤ ((fld hi (pix i j) : ℕ) : ℝ) := b
    have same : pix i j = pix u v → i = u ∧ j = v := fun e => (pix_eq i hi' j hj).2 u mx v mn e
    constructor
    · cases c : (!f.s && Nat.blt (fld lo (pix u v)) f.b)
      · exact a
      · rw [cond_true, pt_fld _ _ fb pi]
        split_ifs with e
        · obtain ⟨rfl, rfl⟩ := same e
          have c := ((Bool.and_eq_true ..).mp c).1
          rw [if_neg (by revert c; cases f.s <;> simp)] at Q'
          exact Q'
        · exact a
    · cases c : (f.s && Nat.blt f.b (fld hi (pix u v)))
      · exact b
      · rw [cond_true, pt_fld _ _ fb pi]
        split_ifs with e
        · obtain ⟨rfl, rfl⟩ := same e
          have c := ((Bool.and_eq_true ..).mp c).1
          rw [if_pos c] at Q'
          exact Q'
        · exact b
  exact goal

theorem upM_sound {R : RW} {z : ℕ} {f : Fc} (hF : ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Sh R z Y σ → FcAt f Y σ)
    (f1 : f.i < 21) (f2 : f.j < f.i) (fb : f.b < 2 ^ 32) : ∀ {M : List Au} {lo hi : ℕ} {k : ℕ → ℕ → Bool}, z = 0 → (∀ m ∈ M, auK R m = true) → Tab R z ⟨lo, hi⟩ →
      upM f M lo hi k = true → ∃ lo hi, k lo hi = true ∧ Tab R z ⟨lo, hi⟩
  | [], lo, hi, _, _, _, hT, H => ⟨lo, hi, H, hT⟩
  | m :: M, lo, hi, k, hz, hM, hT, H => by
    rw [upM, T21.Face.force_eq, T21.Face.force_eq] at H
    exact upM_sound hF f1 f2 fb hz (fun a h => hM a (List.mem_cons_of_mem _ h)) (new_sound hz hT hF (hM m (List.mem_cons_self ..)) f1 f2 fb) H

/-- **A chain of claims.** -/
theorem chK_sound {R : RW} {z : ℕ} {L : List NP} (hL : PcOK R L) {M : List Au} (hz : z = 0) (hM : ∀ m ∈ M, auK R m = true) {K' : TB} : ∀ {C : List Cl} {lo hi : ℕ},
    Tab R z ⟨lo, hi⟩ → chK R L M K' C lo hi = true → Tab R z K'
  | [], lo, hi, hT, H => by
    simp only [chK, Bool.and_eq_true] at H
    rw [Nat.eq_of_beq_eq_true H.1, Nat.eq_of_beq_eq_true H.2] at hT
    exact hT
  | c :: C, lo, hi, hT, H => by
    simp only [chK, Bool.and_eq_true] at H
    obtain ⟨⟨fb, f1, h⟩, H⟩ := H
    have f0 : c.f.i < 21 ∧ c.f.j < c.f.i := by
      have h := h
      simp only [clK, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.1 with g | g
      · have := Nat.eq_of_beq_eq_true g
        have := Nat.blt_eq.mp f1
        omega
      · exact ⟨Nat.blt_eq.mp g.1, Nat.blt_eq.mp g.2⟩
    obtain ⟨lo', hi', H, hT'⟩ := upM_sound (fun Y hY A σ fit w => clK_sound hL h Y hY A σ fit (hT Y hY A σ fit w)) f0.1 f0.2 (Nat.blt_eq.mp fb) hz hM hT H
    exact chK_sound hL hz hM hT' H

theorem shE_sound {b i j : ℕ} : ∀ {l : List Ed} {n : ℕ}, shE b i j l n = true → ∃ k < l.length, b.testBit (n + k) = true ∧ (l.getD k e00).y = j ∧ (l.getD k e00).z = i
  | [], _, h => by cases h
  | e :: l, n, h => by
    simp only [shE, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨a, c⟩, d⟩ | h
    · exact ⟨0, by simp, by simpa using d, Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true c⟩
    · obtain ⟨k, hk, a, c⟩ := shE_sound h
      exact ⟨k + 1, by simpa using hk, by rw [← a]; congr 1; omega, c⟩

/-- The table at the start. -/
theorem tb0_sound (kn : Known) {R : RW} {b : ℕ} {K : TB} (l : R.es.length = 57) (H : tb0 R b K = true) : Tab R b K := by
  intro Y hY A σ fit w i hi j hj
  have H := allN_sound (allN_sound H i hi) j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true] at H
  have un := hY.1.2
  have ge := Face.prod_ge un (σ (lb27 i)) (σ (lb27 j))
  have le : product Y (σ (lb27 i)) (σ (lb27 j)) ≤ 1 := by
    have := real_inner_le_norm (Y (σ (lb27 i))) (Y (σ (lb27 j)))
    rw [un, un, one_mul] at this; exact this
  refine ⟨?_, le_trans ?_ ((Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true H.2))⟩
  · rcases H.1 with h | ⟨h1, h2⟩
    · rw [Nat.eq_of_beq_eq_true h]; push_cast; linarith
    · obtain ⟨k, hk, a, e1, e2⟩ := shE_sound h2
      rw [zero_add] at a
      have s := w k (l ▸ hk) a
      rw [e1, e2] at s
      have s := not_lt.mp ((Face.long_iff un _ _).not.mp (not_lt.mpr s))
      have com : product Y (σ (lb27 j)) (σ (lb27 i)) = product Y (σ (lb27 i)) (σ (lb27 j)) := real_inner_comm ..
      rw [com] at s
      refine ((Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h1)).trans ?_
      push_cast; linarith
  cases e : ad R i j
  · have ne : σ (lb27 i) ≠ σ (lb27 j) := fun h => by
      have := congrArg Fin.val (σ.injective h)
      rw [val_lb27 hi, val_lb27 (hj.trans hi)] at this; omega
    have nc : ¬ product Y (σ (lb27 i)) (σ (lb27 j)) > conp% := fun g => by
      have l : chord Y (σ (lb27 i)) (σ (lb27 j)) ≤ con% := by
        by_contra! l
        exact absurd ((Face.long_iff un _ _).mp l) (not_lt.mpr g.le)
      have E := kn.s11 Y hY A _ _ ⟨ne, l⟩
      have E : adjacent A.mask (σ (lb27 i)) (σ (lb27 j)) = true := E
      rw [fit, val_lb27 hi, val_lb27 (hj.trans hi), e] at E
      exact absurd E (by decide)
    simp only [cond_false]; push_cast; linarith [not_lt.mp nc]
  · simp only [cond_true]; push_cast; linarith

/-- The pieces of a kernel test. -/
theorem pcOK (kn : Known) {R : RW} {F : FR} {L : List NP} (hR : rowK R = true) (hF : frK R F = true) (hL : npsK mX0 bX0 R F L = true) : PcOK R L := fun P hP =>
  ⟨near_sound kn hR hF hL P hP, fun c hc q hq => by
    obtain ⟨_, _, _, h⟩ := near_facts (rowK_sound hR).l1 (rowK_sound hR).l2 hF hL P hP
    exact (h c hc).1.2.2 q hq⟩
theorem PcOK.append {R : RW} {L L' : List NP} (h : PcOK R L) (h' : PcOK R L') : PcOK R (L ++ L') := fun P hP => (List.mem_append.mp hP).elim (h P) (h' P)

/-- An impossible hull: a claim with `i = 0`. -/
theorem no_hull {R : RW} {b : ℕ} {K : TB} {L : List NP} (hT : Tab R b K) (hL : PcOK R L) {c : Cl} (H : clK R L K c = true) (h0 : c.f.i = 0) :
    ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → ¬ Sh R b Y σ := fun Y hY A σ fit w =>
  (clK_sound hL H Y hY A σ fit (hT Y hY A σ fit w)).1 h0
end T21.Near
#print axioms T21.Near.chK_sound
#print axioms T21.Near.tb0_sound
#print axioms T21.Near.no_hull
