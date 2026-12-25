import T21.OneNK
import T21.OnePieceD

/-! # The facts from the kernel tests of a frame and of its pieces -/
noncomputable section
namespace T21.One
open Finset T21.Face T21.Face.K T21.One.K

/-! ### Changed series -/
theorem na_len (r j : ℕ) (P : Pa) : (na r j P).length = 8 := rfl
theorem nb_len (r j : ℕ) (P : Pa) : (nb r j P).length = 8 := rfl
theorem na_zero (r j : ℕ) : na r j p00 = la r j := rfl
theorem nb_zero (r j : ℕ) : nb r j p00 = lb r j := rfl
theorem fnd_cases (i j : ℕ) (L : List Pa) : fnd i j L = p00 ∨ (fnd i j L ∈ L ∧ (fnd i j L).i = i ∧ (fnd i j L).j = j) := by
  induction L with
  | nil => exact .inl rfl
  | cons P L ih =>
    unfold fnd
    cases h : (Nat.beq P.i i && Nat.beq P.j j)
    · exact ih.imp id fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · rw [Bool.and_eq_true] at h
      exact .inr ⟨List.mem_cons_self .., Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
/-- series of the pair `j < i` with the changes `ps` -/
def sa (h : List ℕ) (ps : List Pa) (i j : ℕ) : List ℕ := na (h.getD i 0) j (fnd i j ps)
def sb (h : List ℕ) (ps : List Pa) (i j : ℕ) : List ℕ := nb (h.getD i 0) j (fnd i j ps)

/-! ### Tables -/
section
variable {p : Pr} {o w st : ℕ} {h x : List ℕ}
def TbF (p : Pr) (a b : List ℕ) (B : ℕ) : Prop := (∃ f, sideK axS1 (svOf (fvS p) rowS) a b f = true) ∧ (∃ f, sideK axL1 (svOf (fvL p) rowL) a b f = true) ∧
  B = bL p a b + 2 ^ 1344 * bS p a b
theorem tbK_sound (hS : fvOK (fvS p) r0 rowS = true) (hL : fvOK (fvL p) rl0 rowL = true) {a b : List ℕ} (ha : a.length = 8) (hb : b.length = 8) {f : ℕ → Bool}
    (H : tbK (svOf (fvS p) rowS) (svOf (fvL p) rowL) a b f = true) : ∃ B, f B = true ∧ TbF p a b B := by
  have H : sideK axS1 (svOf (fvS p) rowS) a b (fun bs => sideK axL1 (svOf (fvL p) rowL) a b fun bl => force (Nat.add bl (Nat.mul (Nat.pow 2 1344) bs)) f) = true := H
  have eP : Nat.pow 2 1344 = 2 ^ 1344 := Nat.pow_eq
  generalize Nat.pow 2 1344 = P at H eP
  obtain ⟨g, -⟩ := sideK_sound gaxS hS ha hb H
  obtain ⟨g', -⟩ := sideK_sound gaxL hL ha hb g
  rw [T21.Face.force_eq] at g'
  exact ⟨_, g', ⟨_, H⟩, ⟨_, g⟩, by rw [← eP]; rfl⟩
theorem tbs_sound (hS : fvOK (fvS p) r0 rowS = true) (hL : fvOK (fvL p) rl0 rowL = true) : ∀ {E : List Ed} {f : List ℕ → Bool},
    tbs (svOf (fvS p) rowS) (svOf (fvL p) rowL) h E f = true → ∃ Bs, f Bs = true ∧ List.Forall₂ (fun e B => TbF p (la (h.getD e.z 0) e.y) (lb (h.getD e.z 0) e.y) B) E Bs
  | [], f, H => ⟨[], H, .nil⟩
  | e :: E, f, H => by
    rw [tbs, T21.Face.force_eq] at H
    obtain ⟨B, H, F⟩ := tbK_sound hS hL (la_len ..) (lb_len ..) H
    obtain ⟨L, H, G⟩ := tbs_sound hS hL H
    exact ⟨_, H, .cons F G⟩
theorem tbc_sound (hS : fvOK (fvS p) r0 rowS = true) (hL : fvOK (fvL p) rl0 rowL = true) {r z y B : ℕ} (hB : TbF p (la r y) (lb r y) B) :
    ∀ {C : List Cnd} {f : List ℕ → Bool}, (∀ c ∈ C, ∀ P ∈ c.ps, P.j < P.i) → tbc (svOf (fvS p) rowS) (svOf (fvL p) rowL) r z y B C f = true →
      ∃ T, f T = true ∧ ∀ c ∈ C, ∃ B ∈ T, TbF p (na r y (fnd z y c.ps)) (nb r y (fnd z y c.ps)) B
  | [], f, _, H => ⟨[], H, fun c hc => by simp at hc⟩
  | c :: C, f, V, H => by
    have V' : ∀ c ∈ C, ∀ P ∈ c.ps, P.j < P.i := fun c hc => V c (List.mem_cons_of_mem _ hc)
    have key : ∀ {B' : ℕ}, TbF p (na r y (fnd z y c.ps)) (nb r y (fnd z y c.ps)) B' →
        tbc (svOf (fvS p) rowS) (svOf (fvL p) rowL) r z y B C (fun L => f (B' :: L)) = true →
        ∃ T, f T = true ∧ ∀ c' ∈ c :: C, ∃ B ∈ T, TbF p (na r y (fnd z y c'.ps)) (nb r y (fnd z y c'.ps)) B := fun {B'} F H => by
      obtain ⟨T, H, G⟩ := tbc_sound hS hL hB V' H
      refine ⟨_, H, fun c' hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨B', List.mem_cons_self .., F⟩
      · obtain ⟨q, m, G⟩ := G c' hc
        exact ⟨q, List.mem_cons_of_mem _ m, G⟩
    have H : (Bool.rec (tbK (svOf (fvS p) rowS) (svOf (fvL p) rowL) (na r y (fnd z y c.ps)) (nb r y (fnd z y c.ps)) fun B' =>
        tbc (svOf (fvS p) rowS) (svOf (fvL p) rowL) r z y B C fun L => f (B' :: L))
      (tbc (svOf (fvS p) rowS) (svOf (fvL p) rowL) r z y B C fun L => f (B :: L)) (Nat.beq (fnd z y c.ps).i 0) : Bool) = true := H
    cases q : Nat.beq (fnd z y c.ps).i 0 <;> rw [q] at H
    · obtain ⟨B', H, F⟩ := tbK_sound hS hL (na_len ..) (nb_len ..) H
      exact key F H
    · refine key ?_ H
      rcases fnd_cases z y c.ps with e | ⟨m, -⟩
      · rw [e, na_zero, nb_zero]; exact hB
      · have := V c (List.mem_cons_self ..) _ m
        have := Nat.eq_of_beq_eq_true q
        omega

/-! ### Vectors -/
theorem mnl_sound {h : ℕ} {f : ℕ → Bool} : ∀ {T : List ℕ} {B : ℕ}, mnl h B T f = true → ∃ B, f B = true
  | [], B, H => ⟨B, H⟩
  | C :: T, B, H => by rw [mnl, T21.Face.force_eq] at H; exact mnl_sound H
theorem ndK_sound (eo : o = pack 61 fun _ => 1) (hS : fvOK (fvS p) r0 rowS = true) (hL : fvOK (fvL p) rl0 rowL = true) {s u : ℕ} (hs : Wf s) {T : List ℕ}
    {f : ℕ → ℕ → Bool} (H : ndK mX bX o s u T f = true) :
    ∃ x x', f x x' = true ∧ VecP x ∧ VecP x' ∧ ∀ B ∈ T, ∀ a b : List ℕ, a.length = 8 → b.length = 8 → TbF p a b B → EdF p a b s x x' := by
  unfold ndK at H
  generalize eq : onS s = q at H
  simp -implicitDefEqProofs only [T21.Face.force_eq] at H
  obtain ⟨B0, H⟩ := mnl_sound H
  simp -implicitDefEqProofs only [Bool.and_eq_true] at H
  obtain ⟨⟨x1, x2⟩, t, hf⟩ := H
  refine ⟨_, _, hf, vec_of x1, vec_of x2, fun B hB a b ha hb F => ?_⟩
  obtain ⟨⟨f1, F1⟩, ⟨f2, F2⟩, F3⟩ := F
  have t := List.all_eq_true.mp t B hB
  obtain ⟨-, b1, l1, -⟩ := sideK_sound gaxS hS ha hb F1
  obtain ⟨-, b2, l2, -⟩ := sideK_sound gaxL hL ha hb F2
  obtain ⟨Q, eQ⟩ : ∃ Q : ℕ, Q = 2 ^ 1344 := ⟨_, rfl⟩
  rw [← eQ] at F3
  subst F3
  obtain ⟨-, -, A, C⟩ := edK_core hs b1 b2 l1 l2 eo eq.symm rfl rfl eQ rfl x1 x2 t
  exact ⟨fun _ => ⟨⟨_, F1⟩, A⟩, fun _ => ⟨⟨_, F2⟩, C⟩⟩

theorem nds_sound (eo : o = pack 61 fun _ => 1) (hw : w = 2 ^ 3904) (hS : fvOK (fvS p) r0 rowS = true) (hL : fvOK (fvL p) rl0 rowL = true) {cs : List Cnd}
    (V : ∀ c ∈ cs, ∀ P ∈ c.ps, P.j < P.i) :
    ∀ {E : List Ed} {Bs : List ℕ} {i : ℕ} {f : ℕ → Bool}, (∀ k < E.length, Wf (sta st (i + k))) →
      List.Forall₂ (fun e B => TbF p (la (h.getD e.z 0) e.y) (lb (h.getD e.z 0) e.y) B) E Bs →
      nds mX bX o w (svOf (fvS p) rowS) (svOf (fvL p) rowL) h cs st x E Bs i f = true →
      ∃ X, f X = true ∧ ∀ k < E.length, ∀ c ∈ cs, EdF p (sa h c.ps (E.getD k e00).z (E.getD k e00).y) (sb h c.ps (E.getD k e00).z (E.getD k e00).y)
        (sta st (i + k)) (blk w X (2 * k)) (blk w X (2 * k + 1))
  | [], Bs, i, f, _, _, H => ⟨0, H, fun k hk => by simp at hk⟩
  | e :: E, [], i, f, _, FB, H => by cases FB
  | e :: E, B :: Bs, i, f, hs, FB, H => by
    obtain ⟨F0, FB⟩ := List.forall₂_cons.mp FB
    rw [nds, T21.Face.force_eq] at H
    obtain ⟨T, H, G0⟩ := tbc_sound hS hL F0 V H
    obtain ⟨x, x', H, v, v', F⟩ := ndK_sound eo hS hL (by simpa using hs 0 (by simp)) H
    obtain ⟨t, H, G⟩ := nds_sound eo hw hS hL V (fun k hk => by
      have := hs (k + 1) (by simpa using hk)
      rwa [show i + (k + 1) = Nat.succ i + k by rw [Nat.succ_eq_add_one]; ring] at this) FB H
    rw [T21.Face.force_eq] at H
    have lx : x < w := by rw [hw, fpow]; exact v.1
    have lx' : x' < w := by rw [hw, fpow]; exact v'.1
    refine ⟨x + w * (x' + w * t), H, fun k hk c hc => ?_⟩
    cases k with
    | zero =>
      rw [Nat.mul_zero, blk_zero lx, Nat.zero_add, blk_succ (i := 0) hw lx, blk_zero lx']
      obtain ⟨B', m, Q⟩ := G0 c hc
      exact F B' m _ _ (na_len ..) (nb_len ..) Q
    | succ k =>
      have := G k (by simpa using hk) c hc
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, blk_succ hw lx, blk_succ hw lx', show 2 * k + 1 + 1 + 1 = 2 * k + 1 + 1 + 1 from rfl,
        blk_succ hw lx, blk_succ hw lx', show i + (k + 1) = Nat.succ i + k by rw [Nat.succ_eq_add_one]; ring]
      exact this
end

/-! ### Pairs -/
theorem fop_sound {p : Pr} {h : List ℕ} {nl : ℕ} : ∀ {E : List Ed} {n : ℕ}, fop p h nl E n = true → ∀ k < E.length,
    (nl.testBit (57 + (n + k)) = false → oppOK ot (prS p) (la (h.getD (max (E.getD k e00).x (E.getD k e00).x') 0) (min (E.getD k e00).x (E.getD k e00).x')) (lb (h.getD (max (E.getD k e00).x (E.getD k e00).x') 0) (min (E.getD k e00).x (E.getD k e00).x')) = true) ∧
    (nl.testBit (n + k) = false → oppOK ot (prL p) (la (h.getD (max (E.getD k e00).x (E.getD k e00).x') 0) (min (E.getD k e00).x (E.getD k e00).x')) (lb (h.getD (max (E.getD k e00).x (E.getD k e00).x') 0) (min (E.getD k e00).x (E.getD k e00).x')) = true)
  | [], _, _, k, he => by simp at he
  | e0 :: E, n, H, k, he => by
    rw [fop, T21.Face.force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at H
    rcases k with _ | k
    · exact ⟨fun g => H.1.1.resolve_left (by rw [Nat.add_zero] at g; rw [show Nat.add 57 n = 57 + n from rfl, g]; exact Bool.false_ne_true), fun g => H.1.2.resolve_left (by rw [Nat.add_zero] at g; rw [g]; exact Bool.false_ne_true)⟩
    · have := fop_sound H.2 k (by simpa using he)
      rw [show Nat.succ n + k = n + (k + 1) by omega] at this; exact this
theorem npo_sound {p : Pr} {nl i j : ℕ} {A B : List ℕ} : ∀ {E : List Ed} {n : ℕ}, npo p nl i j A B E n = true → ∀ k < E.length, max (E.getD k e00).x (E.getD k e00).x' = i →
    min (E.getD k e00).x (E.getD k e00).x' = j → (nl.testBit (57 + (n + k)) = false → oppOK ot (prS p) A B = true) ∧ (nl.testBit (n + k) = false → oppOK ot (prL p) A B = true)
  | [], _, _, k, he => by simp at he
  | e0 :: E, n, H, k, he => by
    rw [npo, Bool.and_eq_true] at H
    rcases k with _ | k
    · intro e1 e2
      have q : (Nat.beq (Nat.max e0.x e0.x') i && Nat.beq (Nat.min e0.x e0.x') j) = true := by
        rw [show Nat.max e0.x e0.x' = i from e1, show Nat.min e0.x e0.x' = j from e2]; simp
      have H := H.1
      rw [q, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at H
      exact ⟨fun g => H.1.resolve_left (by rw [Nat.add_zero] at g; rw [show Nat.add 57 n = 57 + n from rfl, g]; exact Bool.false_ne_true),
        fun g => H.2.resolve_left (by rw [Nat.add_zero] at g; rw [g]; exact Bool.false_ne_true)⟩
    · have := npo_sound H.2 k (by simpa using he)
      rw [show Nat.succ n + k = n + (k + 1) by omega] at this; exact this
theorem npr_sound {R : RW} {p : Pr} {h : List ℕ} {nl : ℕ} {ps : List Pa} (H : npr R p h nl ps = true) {P : Pa} (hP : P ∈ ps) : (P.i < 21 ∧ P.j < P.i) ∧
    (ad R P.i P.j = false → farOK ot (na (h.getD P.i 0) P.j P) (nb (h.getD P.i 0) P.j P) = true) ∧ ∀ k < R.es.length,
      max (R.es.getD k e00).x (R.es.getD k e00).x' = P.i → min (R.es.getD k e00).x (R.es.getD k e00).x' = P.j →
      (nl.testBit (57 + k) = false → oppOK ot (prS p) (na (h.getD P.i 0) P.j P) (nb (h.getD P.i 0) P.j P) = true) ∧
      (nl.testBit k = false → oppOK ot (prL p) (na (h.getD P.i 0) P.j P) (nb (h.getD P.i 0) P.j P) = true) := by
  have H := List.all_eq_true.mp H P hP
  rw [T21.Face.force_eq] at H
  simp only [Bool.and_eq_true, Bool.or_eq_true] at H
  obtain ⟨⟨a, b⟩, c, d⟩ := H
  refine ⟨⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩, fun n => c.resolve_left (by rw [n]; decide), fun k hk e1 e2 => ?_⟩
  have := npo_sound d k hk e1 e2
  rwa [Nat.zero_add] at this

/-! ### The data of a condition -/
/-- The numbers of a certificate for one condition: `a`, `b` are the coefficients of the series of the pair `j < i`, `k` the numbers of the faces. -/
structure DT where
  (p : Pr)
  (m d st w X : ℕ)
  (k : ℕ → ℕ)
  (a b : ℕ → ℕ → List ℕ)
/-- What the tests say. -/
structure DF (R : RW) (D : DT) : Prop where
  la : ∀ i j, (D.a i j).length = 8
  lb : ∀ i j, (D.b i j).length = 8
  lam : D.m ≤ D.p.lam
  wf : ∀ k < 57, Wf (sta D.st k)
  fS : fvOK (fvS D.p) r0 rowS = true
  fL : fvOK (fvL D.p) rl0 rowL = true
  far : ∀ i < 21, ∀ j < i, ad R i j = false → farOK ot (D.a i j) (D.b i j) = true
  op : ∀ k < 57, (noS (sta D.st k) = false → oppOK ot (prS D.p) (D.a (max (R.es.getD k e00).x (R.es.getD k e00).x') (min (R.es.getD k e00).x (R.es.getD k e00).x'))
      (D.b (max (R.es.getD k e00).x (R.es.getD k e00).x') (min (R.es.getD k e00).x (R.es.getD k e00).x')) = true) ∧
    (noL (sta D.st k) = false → oppOK ot (prL D.p) (D.a (max (R.es.getD k e00).x (R.es.getD k e00).x') (min (R.es.getD k e00).x (R.es.getD k e00).x'))
      (D.b (max (R.es.getD k e00).x (R.es.getD k e00).x') (min (R.es.getD k e00).x (R.es.getD k e00).x')) = true)
  ed : ∀ k < 57, EdF D.p (D.a (R.es.getD k e00).z (R.es.getD k e00).y) (D.b (R.es.getD k e00).z (R.es.getD k e00).y) (sta D.st k) (blk D.w D.X (2 * k)) (blk D.w D.X (2 * k + 1))
  faS : ∀ i < 38, uS D.st (R.fs.getD i f00) = true → GoodS D.p D.m (fa D.w D.X D.d (R.fs.getD i f00) (D.k i) (D.k i))
  fa0 : ∀ i < 38, uL D.st (R.fs.getD i f00) = true → GoodL D.p D.m (fa D.w D.X D.d (R.fs.getD i f00) (D.k i) (D.k i))
  fa1 : ∀ i < 38, uL D.st (rt1 (R.fs.getD i f00)) = true → GoodL D.p D.m (fa D.w D.X D.d (rt1 (R.fs.getD i f00)) (D.k i) (D.k i))
  fa2 : ∀ i < 38, uL D.st (rt2 (R.fs.getD i f00)) = true → GoodL D.p D.m (fa D.w D.X D.d (rt2 (R.fs.getD i f00)) (D.k i) (D.k i))

/-- the data of a condition of a piece -/
def dt (F : FR) (P : NP) (w X : ℕ) (c : Cnd) : DT := ⟨F.p, F.m, P.d, P.st, w, X, fun i => P.ks.getD i 0, sa F.h c.ps, sb F.h c.ps⟩

/-- The tests of the frame, taken apart. -/
theorem frK_split {R : RW} {F : FR} (H : frK R F = true) : F.m ≤ F.p.lam ∧ (fvOK (fvS F.p) r0 rowS = true ∧ fvOK (fvL F.p) rl0 rowL = true) ∧
    (conOK 0 F.h [] F.trs F.e = true ∧ F.Rs.length = 7 ∧ degs 0 F.h [] 1 F.Rs F.trs = true) ∧ prs R F.h = true ∧ fop F.p F.h F.nl R.es 0 = true := by
  unfold frK at H
  have ⟨a, H⟩ := band2 H
  have ⟨a, b⟩ := band2 a
  have ⟨b, b'⟩ := band2 b
  have ⟨c, d⟩ := band2 H
  have ⟨d, d'⟩ := band2 d
  have ⟨c, c'⟩ := band2 c
  have ⟨c', c''⟩ := band2 c'
  exact ⟨Nat.le_of_ble_eq_true a, ⟨b, b'⟩, ⟨c, Nat.eq_of_beq_eq_true c', c''⟩, d, d'⟩

theorem npsK_split {mX bX : ℕ} {R : RW} {F : FR} {L : List NP} (H : npsK mX bX R F L = true) : ∃ o w, o = on1 61 ∧ w = 2 ^ 3904 ∧
    tbs (svOf (fvS F.p) rowS) (svOf (fvL F.p) rowL) F.h R.es (fun Bs => L.all fun P => npK mX bX R F (svOf (fvS F.p) rowS) (svOf (fvL F.p) rowL) o w Bs P) = true := by
  have eP : Nat.pow 2 3904 = 2 ^ 3904 := Nat.pow_eq
  unfold npsK at H
  generalize Nat.pow 2 3904 = w at H eP
  generalize on1 61 = o at H ⊢
  rw [svK_eq, svK_eq, T21.Face.force_eq, T21.Face.force_eq] at H
  exact ⟨o, w, rfl, eP, H⟩
theorem npK_split {mX bX : ℕ} {R : RW} {F : FR} {VS VL : SV} {o w : ℕ} {Bs : List ℕ} {P : NP} (H : npK mX bX R F VS VL o w Bs P = true) :
    ((∀ k < 57, Wf (sta P.st k) ∧ (F.nl.testBit k = true → noL (sta P.st k) = true) ∧ (F.nl.testBit (57 + k) = true → noS (sta P.st k) = true)) ∧ ∀ c ∈ P.cs, nval F.m F.e P.d c.g c.g' (∑ i ∈ range 38, P.ks.getD i 0) = true ∧ ndp c.ps = true ∧ npr R F.p F.h F.nl c.ps = true) ∧
    nds mX bX o w VS VL F.h P.cs P.st P.x R.es Bs 0 (fun X => nfc R F.p F.m mX bX w P X) = true := by
  unfold npK at H
  have ⟨a, H⟩ := band2 H
  have ⟨a, b⟩ := band2 a
  rw [T21.Face.force_eq, sumN_eq] at b
  refine ⟨⟨fun k hk => ?_, fun c hc => ?_⟩, H⟩
  · have a := allN_sound a k hk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at a
    exact ⟨stK_sound a.1, fun g => a.2.1.resolve_left (by rw [g]; exact Bool.false_ne_true.symm), fun g => a.2.2.resolve_left (by rw [show Nat.add 57 k = 57 + k from rfl, g]; exact Bool.false_ne_true.symm)⟩
  have b := List.all_eq_true.mp b c hc
  simp only [Bool.and_eq_true] at b
  exact b

theorem near_facts {R : RW} {F : FR} {L : List NP} (l1 : R.es.length = 57) (l2 : R.fs.length = 38) (hF : frK R F = true) (H : npsK mX0 bX0 R F L = true) :
    ∀ P ∈ L, ∃ w X, w = 2 ^ 3904 ∧ ∀ c ∈ P.cs, (nval F.m F.e P.d c.g c.g' (∑ i ∈ range 38, P.ks.getD i 0) = true ∧ ndp c.ps = true ∧ ∀ q ∈ c.ps, q.i < 21 ∧ q.j < q.i) ∧
      DF R (dt F P w X c) := by
  obtain ⟨lam, ⟨fS, fL⟩, -, pr, fo⟩ := frK_split hF
  rw [mX0_eq, bX0_eq] at H
  obtain ⟨o, w, eo, eP, H⟩ := npsK_split H
  rw [on1_61] at eo
  obtain ⟨Bs, H, FB⟩ := tbs_sound fS fL H
  intro P hP
  obtain ⟨⟨hw, hc⟩, H⟩ := npK_split (List.all_eq_true.mp H P hP)
  obtain ⟨X, H, ed⟩ := nds_sound eo eP fS fL (fun c m q hq => (npr_sound (hc c m).2.2 hq).1.2) (by rw [l1]; simpa using fun k hk => (hw k hk).1) FB H
  refine ⟨w, X, eP, fun c m => ⟨⟨(hc c m).1, (hc c m).2.1, fun q hq => (npr_sound (hc c m).2.2 hq).1⟩, ?_⟩⟩
  have np := fun {q} => npr_sound (P := q) (hc c m).2.2
  unfold nfc at H
  rw [Bool.and_eq_true] at H
  obtain ⟨l, g1, m1⟩ := fcs_sound H.1
  obtain ⟨l0, H2, n0⟩ := fcs_sound H.2
  obtain ⟨l1', H2, n1⟩ := fcs_sound H2
  obtain ⟨l2', g2, n2⟩ := fcs_sound H2
  rw [List.length_map, l2] at n1 n2
  rw [l2] at m1 n0
  simp only [getD_rt (show rt1 f00 = f00 from rfl)] at n1
  simp only [getD_rt (show rt2 f00 = f00 from rfl)] at n2
  rw [l1] at ed
  refine ⟨fun i j => na_len .., fun i j => nb_len .., lam, fun k hk => (hw k hk).1, fS, fL, fun i hi j hj n => ?_, fun k hk => ?_, fun k hk => by have := ed k hk c m; rw [Nat.zero_add] at this; exact this,
    fun i hi n => ⟨l, g1, m1 i hi n⟩, fun i hi n => ⟨_, g2, List.mem_append_left _ (n0 i hi n)⟩,
    fun i hi n => ⟨_, g2, List.mem_append_right _ (List.mem_append_left _ (n1 i hi n))⟩, fun i hi n => ⟨_, g2, List.mem_append_right _ (List.mem_append_right _ (n2 i hi n))⟩⟩
  · show farOK ot (na (F.h.getD i 0) j (fnd i j c.ps)) (nb (F.h.getD i 0) j (fnd i j c.ps)) = true
    rcases fnd_cases i j c.ps with e | ⟨h1, h2, h3⟩
    · rw [e, na_zero, nb_zero]; exact prs_sound pr hi hj n
    · have := (np h1).2.1
      rw [h2, h3] at this; exact this n
  · have me : R.es.getD k e00 ∈ R.es := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have F1 := fop_sound fo k (l1.symm ▸ hk)
    rw [Nat.zero_add] at F1
    have F2 : noL (sta P.st k) = false → F.nl.testBit k = false := fun g => by
      cases q : F.nl.testBit k
      · rfl
      · rw [(hw k hk).2.1 q] at g; exact g
    have F3 : noS (sta P.st k) = false → F.nl.testBit (57 + k) = false := fun g => by
      cases q : F.nl.testBit (57 + k)
      · rfl
      · rw [(hw k hk).2.2 q] at g; exact g
    show (noS (sta P.st k) = false → _) ∧ (noL (sta P.st k) = false → _)
    have NP := fun {q} (h1 : q ∈ c.ps) => (np h1).2.2 k (l1.symm ▸ hk)
    generalize R.es.getD k e00 = e at me F1 NP ⊢
    show (noS (sta P.st k) = false → oppOK ot (prS F.p) (na (F.h.getD (max e.x e.x') 0) (min e.x e.x') (fnd (max e.x e.x') (min e.x e.x') c.ps)) (nb (F.h.getD (max e.x e.x') 0) (min e.x e.x') (fnd (max e.x e.x') (min e.x e.x') c.ps)) = true) ∧
      (noL (sta P.st k) = false → oppOK ot (prL F.p) (na (F.h.getD (max e.x e.x') 0) (min e.x e.x') (fnd (max e.x e.x') (min e.x e.x') c.ps)) (nb (F.h.getD (max e.x e.x') 0) (min e.x e.x') (fnd (max e.x e.x') (min e.x e.x') c.ps)) = true)
    rcases fnd_cases (max e.x e.x') (min e.x e.x') c.ps with q | ⟨h1, h2, h3⟩
    · rw [q, na_zero, nb_zero]; exact ⟨fun g => F1.1 (F3 g), fun g => F1.2 (F2 g)⟩
    · have := NP h1 h2.symm h3.symm
      rw [h2, h3] at this; exact ⟨fun g => this.1 (F3 g), fun g => this.2 (F2 g)⟩
end T21.One
#print axioms T21.One.near_facts
