import T21.CellOld

/-! **Soundness of the checker of a leaf** (`T21/CellStepK.lean`). -/

namespace T21.Ref.Cell
open Finset CAP T21.Pd
open scoped RealInnerProductSpace

theorem nb {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem e13 : (2 : ℕ) ^ 13 = 8192 := by norm_num
theorem e10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
theorem e5968 : (2 : ℕ) ^ 5968 = 70368744177664 * pB 63 := by rw [show (5968 : ℕ) = 46 + 5922 from rfl, pow_add, lane_63]; norm_num
theorem e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
theorem e53 : (2 : ℕ) ^ 53 = 9007199254740992 := by norm_num
theorem e5935 : (2 : ℕ) ^ 5935 = 8192 * pB 63 := by rw [show (5935 : ℕ) = 13 + 5922 from rfl, pow_add, lane_63, e13]
theorem e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
theorem e384964 : (2 : ℕ) ^ 384964 = 17179869184 * pB 4095 := by rw [show (384964 : ℕ) = 34 + 384930 from rfl, pow_add, lane_L, e34]

/-! ### The common numbers -/

noncomputable def zN : ℕ := Nat.shiftLeft (ones 94 4096) 91
noncomputable def envOf (l : List ℕ) : Env := ⟨gN, cN1, zN, l.map slOf⟩

theorem mkSl_eq (s : ℕ) (F : Sl → Bool) : mkSl (rowN (ones 22 63)) (colN (ones 22 63)) s F = F (slOf s) := by
  simp only [mkSl, frcN_eq, slOf, nm, na, sl, lane_63]
theorem mkSls_eq : ∀ (l : List ℕ) (F : List Sl → Bool), mkSls (rowN (ones 22 63)) (colN (ones 22 63)) l F = F (l.map slOf)
  | [], F => rfl
  | s :: l, F => by
    have e : mkSls (rowN (ones 22 63)) (colN (ones 22 63)) (s :: l) F =
      mkSl (rowN (ones 22 63)) (colN (ones 22 63)) s fun x => mkSls (rowN (ones 22 63)) (colN (ones 22 63)) l fun l => F (x :: l) := rfl
    rw [e, mkSl_eq, mkSls_eq l]; rfl
theorem envK_eq (l : List ℕ) (F : Env → Bool) : envK l F = F (envOf l) := by
  have c : Nat.shiftLeft (colN (ones 22 63)) 5922 = cN1 := by rw [sl, lane_63]; rfl
  simp only [envK, frcN_eq, mkSls_eq, c]
  rfl

/-! ### The intervals -/

variable {Y : Config}

theorem slb_nil (c1 c sc lo hi t : ℕ) (F : ℕ → ℕ → ℕ → Bool) (i P N B : ℕ) : slb c1 c sc lo hi t F [] i P N B = F P N B := by unfold slb; rfl

theorem slb_eq (c1 c sc lo hi t : ℕ) (F : ℕ → ℕ → ℕ → Bool) (x : Sl) (l : List Sl) (i P N B : ℕ) : slb c1 c sc lo hi t F (x :: l) i P N B =
    frcN (slot 40 t i) fun t' => cond (Nat.beq t' 0) (slb c1 c sc lo hi t F l (Nat.add i 1) P N B)
      (frcN (Nat.add (dotN x.s c) 435406604599296) fun D => frcN (Nat.mul 2097152 (Nat.add x.m sc)) fun E =>
      frcN (Nat.add E (slot 48 lo i)) fun L => frcN (Nat.add E (slot 48 hi i)) fun H =>
      frcN (Nat.shiftRight (Nat.sub (Nat.add D 8191) L) 13) fun a => frcN (Nat.shiftRight (Nat.sub D H) 13) fun b => frcN (Nat.add a b) fun g =>
      and (and (Nat.ble L D) (Nat.ble H D)) (and (and (and (Nat.ble a 2281701376) (Nat.ble 2013265920 a)) (and (Nat.ble b 2281701376) (Nat.ble 2013265920 b)))
      (frcN (Nat.add P (Nat.mul t' (Nat.add (Nat.add (Nat.mul 2 x.p) (Nat.add (Nat.mul g x.c) (Nat.mul 9007199254740992 c1)))
          (Nat.shiftLeft (Nat.mul 2 (Nat.add (Nat.mul a b) 4611686018427387904)) 384930)))) fun P =>
       frcN (Nat.add N (Nat.mul t' (Nat.add (Nat.add (Nat.mul 2 x.n) (Nat.add (Nat.mul 4294967296 x.c) (Nat.mul (Nat.mul g 2097152) c1)))
          (Nat.shiftLeft (Nat.mul 4294967296 g) 384930)))) fun N =>
       frcN (Nat.add B (Nat.mul t' (Nat.add 1125899906842624 (Nat.mul 2 (Nat.mul (Nat.add (Nat.sub a 2147483648) (Nat.sub 2147483648 a)) (Nat.add (Nat.sub b 2147483648) (Nat.sub 2147483648 b))))))) fun B => slb c1 c sc lo hi t F l (Nat.add i 1) P N B))) := by unfold slb; rfl

theorem slb_cons (c lo hi t : ℕ) (F : ℕ → ℕ → ℕ → Bool) (x : Sl) (l : List Sl) (i P N B : ℕ) (hs : slot 40 t i ≠ 0)
    (h : slb cN1 c (sumN c) lo hi t F (x :: l) i P N B = true) : ∃ a b : ℕ,
      2097152 * (x.m + sumN c) + slot 48 lo i ≤ dotN x.s c + 435406604599296 ∧ 2097152 * (x.m + sumN c) + slot 48 hi i ≤ dotN x.s c + 435406604599296 ∧
      a = (dotN x.s c + 435406604599296 + 8191 - (2097152 * (x.m + sumN c) + slot 48 lo i)) / 8192 ∧
      b = (dotN x.s c + 435406604599296 - (2097152 * (x.m + sumN c) + slot 48 hi i)) / 8192 ∧
      a ≤ 2281701376 ∧ 2013265920 ≤ a ∧ b ≤ 2281701376 ∧ 2013265920 ≤ b ∧
      slb cN1 c (sumN c) lo hi t F l (i + 1)
        (P + slot 40 t i * (2 * x.p + ((a + b) * x.c + 9007199254740992 * cN1) + 2 * (a * b + 4611686018427387904) * pB 4095))
        (N + slot 40 t i * (2 * x.n + (4294967296 * x.c + (a + b) * 2097152 * cN1) + 4294967296 * (a + b) * pB 4095))
        (B + slot 40 t i * (1125899906842624 + 2 * ((a - 2147483648 + (2147483648 - a)) * (b - 2147483648 + (2147483648 - b))))) = true := by
  have hs' : Nat.beq (slot 40 t i) 0 = false := by
    rcases h : Nat.beq (slot 40 t i) 0 with _ | _
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hs
  rw [slb_eq] at h
  simp only [frcN_eq, hs', cond_false, na, nm, ns, sl, shr, lane_L, e13] at h
  have h1 := bt h
  have h2 := bt h1.1
  have h3 := bt h1.2
  have h4 := bt h3.1
  have h5 := bt h4.1
  have h6 := bt h4.2
  exact ⟨_, _, nb h2.1, nb h2.2, rfl, rfl, nb h5.1, nb h5.2, nb h6.1, nb h6.2, h3.2⟩

theorem slb_zero (c lo hi t : ℕ) (F : ℕ → ℕ → ℕ → Bool) (x : Sl) (l : List Sl) (i P N B : ℕ) (hs : slot 40 t i = 0)
    (h : slb cN1 c (sumN c) lo hi t F (x :: l) i P N B = true) : slb cN1 c (sumN c) lo hi t F l (i + 1) P N B = true := by
  rw [slb_eq, frcN_eq, hs] at h
  exact h

theorem slb_sound {c lo hi t : ℕ} {F : ℕ → ℕ → ℕ → Bool} : ∀ (l : List ℕ) (i P N B : ℕ),
    (∀ k s, l[k]? = some s → InS s (slot 48 lo (i + k)) (slot 48 hi (i + k)) Y) → slb cN1 c (sumN c) lo hi t F (l.map slOf) i P N B = true →
    Fac (vv c Y) P N B → ∃ P' N' B', F P' N' B' = true ∧ Fac (vv c Y) P' N' B'
  | [], i, P, N, B, _, h, f => ⟨P, N, B, by rwa [List.map_nil, slb_nil] at h, f⟩
  | s :: l, i, P, N, B, H, h, f => by
    have H' : ∀ k s, l[k]? = some s → InS s (slot 48 lo (i + 1 + k)) (slot 48 hi (i + 1 + k)) Y := fun k s' e => by
      have := H (k + 1) s' (by simpa using e)
      rwa [show i + (k + 1) = i + 1 + k by ring] at this
    rw [List.map_cons] at h
    by_cases z : slot 40 t i = 0
    · exact slb_sound l _ _ _ _ H' (slb_zero _ _ _ _ _ _ _ _ _ _ _ z h) f
    · obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := slb_cons _ _ _ _ _ _ _ _ _ _ _ z h
      have g := slab_fac (H 0 s (by simp)) (rfl : a + b = a + b) h1 h2 h3 h4 h5 h6 h7 h8 rfl rfl
      exact slb_sound l _ _ _ _ H' h9 (f.add (g.smul _))

/-! ### The end of a step -/

theorem lst1_sound {l : List ℕ} {c P N B : ℕ} (h : lst1 (envOf l) P N B = true) (f : Fac (vv c Y) P N B) : False := by
  have h := bt h
  exact f.fals (by rw [vv63]; norm_num) (nb h.1) h.2

theorem W_eq (c C : ℕ) : ((dotN c c + dotN C C - 2 * dotN c C : ℕ) : ℤ) = ∑ r ∈ range 63, (kz c r - kz C r) ^ 2 := by
  have e : ((dotN c c : ℤ) + dotN C C - 2 * dotN c C) = ∑ r ∈ range 63, (kz c r - kz C r) ^ 2 := by
    simp only [dotN, sm_eq, nm, kz]
    push_cast
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ => by ring
  have p : 0 ≤ ∑ r ∈ range 63, (kz c r - kz C r) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← e] at p ⊢
  omega

theorem beq_ne {n : ℕ} (z : Nat.beq n 0 = false) : n ≠ 0 := fun w => by rw [w] at z; exact absurd z (by decide)

theorem fin_sound {l : List ℕ} {c q : ℕ} {s : Stp} {P N B : ℕ} (hB : InB c q Y) (h : fin (envOf l) c q s P N B = true) (f : Fac (vv c Y) P N B) :
    s.l ≠ 0 ∧ InB s.c s.q Y := by
  unfold fin at h
  simp only [frcN_eq, na, nm, ns, sl, lane_L] at h
  have f1 := f.add ((ball_fac hB).smul s.t0)
  have e1 : s.t0 * (67108864 * gN) = s.t0 * 67108864 * (envOf l).g := by rw [mul_assoc]; rfl
  have e2 : s.t0 * (q * pB 4095) = s.t0 * q * pB 4095 := by rw [mul_assoc]
  rw [e1, e2] at f1
  rcases z : Nat.beq s.l 0 with _ | _
  · rw [z, cond_false] at h
    refine ⟨beq_ne z, ?_⟩
    by_contra hc
    have f2 := f1.add ((targ_fac hc (W_eq c s.c)).smul s.l)
    refine lst1_sound h (c := c) (Y := Y) ?_
    rw [e5935]
    exact f2
  · rw [z, cond_true] at h
    exact absurd (lst1_sound h f1) id

/-! ### The inequalities of the table in a later step -/

theorem oldB_sound {l : List ℕ} {T : Tbl} {c t : ℕ} {F : ℕ → ℕ → ℕ → Bool} {P N B : ℕ} (hT : InB T.c T.q Y) (h : oldB (envOf l) T c t F P N B = true)
    (f : Fac (vv c Y) P N B) : ∃ P' N' B', F P' N' B' = true ∧ Fac (vv c Y) P' N' B' := by
  unfold oldB at h
  rcases z : Nat.beq t 0 with _ | _
  · simp only [z, cond_false, frcN_eq, na, nm, ns, sl, lane_L, e5935] at h
    exact ⟨_, _, _, h, f.add ((ball2_fac hT (W_eq c T.c)).smul t)⟩
  · rw [z, cond_true] at h
    exact ⟨_, _, _, h, f⟩

theorem oldS_nil (T : Tbl) (c1 c p : ℕ) (F : ℕ → ℕ → ℕ → Bool) (n : ℕ) (P N B : ℕ) : oldS T c1 c p F n [] P N B = F P N B := by
  cases n <;> rfl
theorem oldS_zero (T : Tbl) (c1 c p : ℕ) (F : ℕ → ℕ → ℕ → Bool) (l : List Sl) (P N B : ℕ) : oldS T c1 c p F 0 l P N B = F P N B := rfl
theorem oldS_succ (T : Tbl) (c1 c p : ℕ) (F : ℕ → ℕ → ℕ → Bool) (n : ℕ) (x : Sl) (l : List Sl) (P N B : ℕ) : oldS T c1 c p F (n + 1) (x :: l) P N B =
      frcN (Nat.add (dotN x.s c) (Nat.mul 2097152 (sumN T.c))) fun u => frcN (Nat.add (dotN x.s T.c) (Nat.mul 2097152 (sumN c))) fun v =>
      frcN (Nat.add (Nat.sub u v) (Nat.sub v u)) fun b =>
      and (Nat.ble b 2199023255552) (
      frcN (Nat.add P (Nat.mul p (Nat.add (Nat.mul 8192 x.n) (Nat.add (Nat.mul v x.c) (Nat.mul (Nat.mul u 2097152) c1))))) fun P =>
      frcN (Nat.add N (Nat.add (Nat.mul p (Nat.add (Nat.mul 8192 x.p) (Nat.add (Nat.mul u x.c) (Nat.mul (Nat.mul v 2097152) c1))))
        (Nat.shiftLeft (Nat.shiftRight (Nat.add (Nat.mul p (Nat.mul b b)) 8191) 13) 384930))) fun N =>
      oldS T c1 c p F n l P N (Nat.add B (Nat.mul p 1180591620717411303424))) := rfl

theorem slOf_s (s : ℕ) : (slOf s).s = s := rfl

/-- The part of the first functionals: an inequality up to a sum of squares. -/
theorem oldS_sound {T : Tbl} {c p : ℕ} {F : ℕ → ℕ → ℕ → Bool} : ∀ (n : ℕ) (l : List ℕ) (P N B : ℕ) (x : ℝ), oldS T cN1 c p F n (l.map slOf) P N B = true →
    Fbc (vv c Y) P N B (x + p * 2 ^ 13 * sqR (l.take n) fun r => yc Y r - kz T.c r / 2 ^ 20) → ∃ P' N' B', F P' N' B' = true ∧ Fbc (vv c Y) P' N' B' x
  | 0, l, P, N, B, x, h, f => ⟨P, N, B, h, by simpa [sqR] using f⟩
  | n + 1, [], P, N, B, x, h, f => ⟨P, N, B, by rwa [List.map_nil, oldS_nil] at h, by simpa [sqR] using f⟩
  | n + 1, s :: l, P, N, B, x, h, f => by
    rw [List.map_cons, oldS_succ] at h
    simp only [frcN_eq, na, nm, ns, sl, shr, lane_L, e13, slOf_s] at h
    have h1 := bt h
    have g := oldS_one (Y := Y) (T := T) (c := c) (s := s) p rfl rfl rfl rfl (nb h1.1)
    refine oldS_sound n l _ _ _ x h1.2 ((f.add g).congr ?_)
    simp only [sqR, List.take_succ_cons, List.map_cons, List.sum_cons]
    ring

theorem oldT_sound {l : List ℕ} {T : Tbl} {c t : ℕ} {F : ℕ → ℕ → ℕ → Bool} {P N B : ℕ} (hT : TabIn T l Y) (h : oldT (envOf l) T c t F P N B = true)
    (f : Fac (vv c Y) P N B) : ∃ P' N' B', F P' N' B' = true ∧ Fac (vv c Y) P' N' B' := by
  unfold oldT at h
  rcases z : Nat.beq t 0 with _ | _
  · simp only [z, cond_false, frcN_eq, na, nm, ns, sl, shr, lane_L, lane_63, e13, e6, e53] at h
    have g := (Fbc.of f).add (oldT_one (Y := Y) (T := T) (c := c) (a := t * T.lam / 8192) t (W_eq c T.c) rfl rfl rfl rfl)
    obtain ⟨P', N', B', h1, h2⟩ := oldS_sound (Y := Y) 3 l _ _ _ _ h (g.congr (sub_add_cancel _ _).symm)
    exact ⟨P', N', B', h1, h2.fac (by rw [zero_add]; exact oldT_neg hT t rfl rfl)⟩
  · rw [z, cond_true] at h
    exact ⟨_, _, _, h, f⟩
/-! ### The steps -/

theorem nxt_sound {l : List ℕ} {T : Tbl} {R : Rg} {c q lo hi : ℕ} {s : Stp} (hT : TabIn T l Y) (hTB : InB T.c T.q Y) (S : Stat Y) (hR : RegSound R) (hB : InB c q Y)
    (H : ∀ k s, l[k]? = some s → InS s (slot 48 lo k) (slot 48 hi k) Y) (h : nxt (envOf l) T R c q lo hi s = true) : s.l ≠ 0 ∧ InB s.c s.q Y := by
  unfold nxt at h
  have h1 := bt h
  obtain ⟨cu, ce, tp, tn, h2, h3⟩ := main_fac S hB h1.1 hR h1.2
  simp only [frcN_eq, na, nm, sl, shr, lane_L, e10] at h2
  have h4 := bt h2
  have h5 := bt h4.1
  have f := h3 _ _ rfl rfl (nb h5.1) (nb h5.2)
  have f := f.smul s.ta
  obtain ⟨P, N, B, g1, g2⟩ := slb_sound l 0 _ _ _ (by simpa using H) h4.2 f
  obtain ⟨P, N, B, g3, g4⟩ := oldB_sound hTB g1 g2
  obtain ⟨P, N, B, g5, g6⟩ := oldT_sound hT g3 g4
  exact fin_sound hB g5 g6

theorem fst_sound {l : List ℕ} {T : Tbl} {lo hi : ℕ} {s : Stp} (hT : TabIn T l Y) (hB : InB T.c T.q Y)
    (H : ∀ k s, l[k]? = some s → InS s (slot 48 lo k) (slot 48 hi k) Y) (h : fst (envOf l) T lo hi s = true) : s.l ≠ 0 ∧ InB s.c s.q Y := by
  unfold fst at h
  have h1 := bt h
  have h2 := bt h1.1
  have h3 := bt h2.2
  have h5 := bt h3.2
  have f := (tab_fac hT (nb h2.1) (nb h3.1) (nb h5.1) (nb h5.2)).smul s.ta
  have h4 := h1.2
  simp only [frcN_eq, na, nm, sl, e384964, e5968] at h4
  obtain ⟨P, N, B, g1, g2⟩ := slb_sound l 0 _ _ _ (by simpa using H) h4 f
  exact fin_sound hB g1 g2

theorem chn_sound {l : List ℕ} {T : Tbl} {R : ℕ → Rg} {G : ℕ → ℕ → Bool} {lo hi : ℕ} (hT : TabIn T l Y) (hTB : InB T.c T.q Y) (S : Stat Y) (hR : ∀ r, RegSound (R r))
    (H : ∀ k s, l[k]? = some s → InS s (slot 48 lo k) (slot 48 hi k) Y) : ∀ (t : List Stp) (la c q : ℕ), la ≠ 0 → InB c q Y →
    chn (envOf l) T R G lo hi t la c q = true → ∃ C Q, G C Q = true ∧ InB C Q Y
  | [], la, c, q, h0, hB, h => by
    have h : cond (Nat.beq la 0) true (G c q) = true := h
    rcases z : Nat.beq la 0 with _ | _
    · rw [z, cond_false] at h; exact ⟨c, q, h, hB⟩
    · exact absurd (Nat.eq_of_beq_eq_true z) h0
  | s :: t, la, c, q, h0, hB, h => by
    have h : (nxt (envOf l) T (R s.r) c q lo hi s && chn (envOf l) T R G lo hi t s.l s.c s.q) = true := h
    have h1 := bt h
    have n := nxt_sound hT hTB S (hR _) hB H h1.1
    exact chn_sound hT hTB S hR H t _ _ _ n.1 n.2 h1.2

/-- **A leaf.** -/
theorem leaf_sound {l : List ℕ} {T : Tbl} {R : ℕ → Rg} {G : ℕ → ℕ → Bool} {L : Lf} (S : Stat Y) (hR : ∀ r, RegSound (R r)) (hT : TabIn T l Y)
    (hB : InB T.c T.q Y) (H : ∀ k s, l[k]? = some s → InS s (slot 48 L.lo k) (slot 48 L.hi k) Y) (h : leaf (envOf l) T R G L = true) :
    ∃ C Q, G C Q = true ∧ InB C Q Y := by
  have h1 := bt h
  have n := fst_sound hT hB H h1.1
  exact chn_sound hT hB S hR H L.l _ _ _ n.1 n.2 h1.2
end T21.Ref.Cell
