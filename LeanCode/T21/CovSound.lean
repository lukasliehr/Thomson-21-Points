import T21.CovDef
import T21.CovKer
import T21.Rows

/-! # Soundness of the kernel check of a cover -/
noncomputable section
namespace T21.Cov
open T21.One T21.One.K CaseGeometry T21.Cov.K

theorem allN_all {f : ℕ → Bool} : ∀ {n : ℕ}, allN f n = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : (allN f n && f n) = true := by first | exact h | (rw [Bool.and_comm]; exact h)
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | rfl
    · exact allN_all a i c
    · exact b

theorem allL_all {f : ℕ → Bool} : ∀ {l : List ℕ}, allL f l = true → ∀ i ∈ l, f i = true
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, h, i, hi => by
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp (show (f a && allL f l) = true from h)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact u
    · exact allL_all v i hi
theorem anyL_ex {f : ℕ → Bool} : ∀ {l : List ℕ}, anyL f l = true → ∃ i ∈ l, f i = true
  | [], h => absurd h Bool.false_ne_true
  | a :: l, h => by
    rcases Bool.or_eq_true_iff.mp (show (f a || anyL f l) = true from h) with u | u
    · exact ⟨a, List.mem_cons_self, u⟩
    · obtain ⟨i, hi, e⟩ := anyL_ex u
      exact ⟨i, List.mem_cons_of_mem _ hi, e⟩

theorem sta_bit (c k : ℕ) {b : ℕ} (hb : b < nb) : (sta c k).testBit b = c.testBit (nb * k + b) := by
  change ((c >>> (nb * k)) % 2 ^ nb).testBit b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hb, Bool.true_and]
theorem sta_lt (c k : ℕ) : sta c k < 2 ^ nb := Nat.mod_lt _ (by decide)
theorem loS_eq (s : ℕ) : loS s = s % 64 := rfl
theorem hiS_eq (s : ℕ) : hiS s = s / 64 := rfl

/-- An interval above the long chords. -/
theorem cell_le {s : ℕ} (hs : 20 ≤ loS s) {Y : Config} {y z : Label} (c : Cell s Y y z) : chord Y y z ≤ con% := by
  rcases c with ⟨h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact absurd h (not_lt.mpr hs)

/-! ### Boxes -/
theorem shl_bit {s : ℕ} (hs : s < 2 ^ nb) (k i : ℕ) {b : ℕ} (hb : b < nb) :
    (s <<< (nb * k)).testBit (nb * i + b) = (decide (i = k) && s.testBit b) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i k with h | h | h
  · rw [decide_eq_false (by unfold nb at *; omega), decide_eq_false h.ne]; rfl
  · rw [h, decide_eq_true (by omega), decide_eq_true rfl, Nat.add_sub_cancel_left]
  · rw [decide_eq_true (by unfold nb at *; omega), decide_eq_false h.ne', Bool.true_and, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by unfold nb at *; omega)))

set_option exponentiation.threshold 1000 in
theorem put_sta (c k : ℕ) {v : ℕ} (hv : v < 2 ^ nb) {i : ℕ} (hi : i < 57) : sta (put c k v) i = if i = k then v else sta c i := by
  have bit : ∀ b < nb, (sta (put c k v) i).testBit b = if i = k then v.testBit b else (sta c i).testBit b := by
    intro b hb
    rw [sta_bit _ _ hb, sta_bit _ _ hb]
    have pe : put c k v = (c &&& ((2 ^ (57 * nb) - 1) ^^^ (4095 <<< (nb * k)))) ||| (v <<< (nb * k)) := rfl
    rw [pe, show (4095 : ℕ) = 2 ^ nb - 1 from rfl]
    rw [Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, shl_bit (by decide) k i hb, shl_bit hv k i hb,
      Nat.testBit_two_pow_sub_one, decide_eq_true hb, decide_eq_true (by unfold nb at *; omega : nb * i + b < 57 * nb)]
    by_cases e : i = k <;> simp [e]
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < nb
  · rw [bit b hb]; split_ifs <;> rfl
  · have g : 2 ^ nb ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hb)
    rw [Nat.testBit_lt_two_pow ((sta_lt _ _).trans_le g)]
    split_ifs
    · rw [Nat.testBit_lt_two_pow (hv.trans_le g)]
    · rw [Nat.testBit_lt_two_pow ((sta_lt _ _).trans_le g)]

/-- The intervals of a split. -/
theorem halves {s m : ℕ} (hs : s < 2 ^ nb) (h1 : loS s < m) (h2 : m < hiS s) :
    loS s + 64 * m < 2 ^ nb ∧ m + 64 * hiS s < 2 ^ nb ∧ loS (loS s + 64 * m) = loS s ∧ hiS (loS s + 64 * m) = m ∧
      loS (m + 64 * hiS s) = m ∧ hiS (m + 64 * hiS s) = hiS s := by
  simp only [loS_eq, hiS_eq, nb] at *
  omega

theorem split_cells {R : RW} {c k m : ℕ} (hk : k < 57) (h1 : loS (sta c k) < m) (h2 : m < hiS (sta c k)) (h3 : hiS (sta c k) ≤ 60) {Y : Config} {σ : Equiv.Perm Label}
    (H : Cells R c Y σ) : Cells R (put c k (loS (sta c k) + 64 * m)) Y σ ∨ Cells R (put c k (m + 64 * hiS (sta c k))) Y σ := by
  obtain ⟨l1, l2, -⟩ := halves (sta_lt c k) h1 h2
  have key : ∀ v < 2 ^ nb, Cell v Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z)) → Cells R (put c k v) Y σ := by
    intro v hv q i hi
    rw [put_sta c k hv hi]
    split_ifs with e
    · rw [e]; exact q
    · exact H i hi
  exact (Cell.split m (H k hk) h1 h2 h3).imp (key _ l1) (key _ l2)

/-- The short part of an interval. -/
theorem cell_hi {s : ℕ} {Y : Config} {y z : Label} (c : Cell s Y y z) (h : chord Y y z ≤ con%) : 21 < hiS s := by
  rcases c with ⟨_, b, _⟩ | ⟨a, _⟩
  · exact b
  · exact absurd h (not_le.mpr a)
theorem cell_shS {s : ℕ} {Y : Config} {y z : Label} (c : Cell s Y y z) (h : chord Y y z ≤ con%) : Cell (shS s) Y y z := by
  have e1 : loS (shS s) = 21 := by show (21 + 64 * hiS s) % 64 = 21; omega
  have e2 : hiS (shS s) = hiS s := by show (21 + 64 * hiS s) / 64 = hiS s; omega
  rcases c with ⟨_, b, _, u⟩ | ⟨a, _⟩
  · unfold Cell
    rw [e1, e2]
    exact .inl ⟨h, b, fun g => absurd g (by norm_num), u⟩
  · exact absurd h (not_le.mpr a)

/-- The sides `a b` and `a c` of a face of the hull are not both long, for one configuration. -/
def Two1 (R : RW) (Y : Config) (σ : Equiv.Perm Label) : Prop := ∀ a b c : Label, ad R a b = true → ad R a c = true → ad R b c = true →
  chord Y (σ a) (σ b) ≤ con% ∨ chord Y (σ a) (σ c) ≤ con%

theorem two_edges {R : RW} {Y : Config} {σ : Equiv.Perm Label} (H : Two1 R Y σ) {u v : Ed} (hu : u.y < 21 ∧ u.z < 21) (hv : v.y < 21 ∧ v.z < 21)
    (h : twK R u v = true) : chord Y (σ (lb27 u.y)) (σ (lb27 u.z)) ≤ con% ∨ chord Y (σ (lb27 v.y)) (σ (lb27 v.z)) ≤ con% := by
  have com : ∀ a b, chord Y a b = chord Y b a := fun a b => norm_sub_rev _ _
  have key : ∀ {a b c : ℕ}, a < 21 → b < 21 → c < 21 → tw1 R a b c = true →
      chord Y (σ (lb27 a)) (σ (lb27 b)) ≤ con% ∨ chord Y (σ (lb27 a)) (σ (lb27 c)) ≤ con% := by
    intro a b c ha hb hc t
    obtain ⟨t1, t⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨t2, t3⟩ := Bool.and_eq_true_iff.mp t
    have v : ∀ {n : ℕ}, n < 21 → (lb27 n).val = n := fun h => Nat.mod_eq_of_lt h
    exact H (lb27 a) (lb27 b) (lb27 c) (by rw [v ha, v hb]; exact t1) (by rw [v ha, v hc]; exact t2) (by rw [v hb, v hc]; exact t3)
  rcases Bool.or_eq_true_iff.mp h with h | h <;> rcases Bool.or_eq_true_iff.mp h with h | h <;>
    obtain ⟨e, t⟩ := Bool.and_eq_true_iff.mp h <;> have e := Nat.eq_of_beq_eq_true e
  · have := key hu.1 hu.2 hv.2 t
    rwa [← e]
  · have := key hu.1 hu.2 hv.1 t
    rw [com (σ (lb27 v.y)), ← e]
    exact this
  · have := key hu.2 hu.1 hv.2 t
    rw [com (σ (lb27 u.y)), ← e]
    exact this
  · have := key hu.2 hu.1 hv.1 t
    rw [com (σ (lb27 u.y)), com (σ (lb27 v.y)), ← e]
    exact this

theorem put_cells {R : RW} {c k v : ℕ} (hv : v < 2 ^ nb) {Y : Config} {σ : Equiv.Perm Label} (H : Cells R c Y σ)
    (q : Cell v Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z))) : Cells R (put c k v) Y σ := by
  intro i hi
  rw [put_sta c k hv hi]
  split_ifs with e
  · rw [e]; exact q
  · exact H i hi

/-- The intervals are nonempty and end at `60`, and only the edges `D` may be long. -/
def Inv (D : List ℕ) (c : ℕ) : Prop := ∀ i < 57, (loS (sta c i) < hiS (sta c i) ∧ hiS (sta c i) ≤ 60) ∧
  (i ∉ D → loS dfl ≤ loS (sta c i) ∧ hiS (sta c i) ≤ hiS dfl)
theorem Inv.put {D : List ℕ} {c k v : ℕ} (h : Inv D c) (hv : v < 2 ^ nb) (h0 : loS v < hiS v) (h1 : loS (sta c k) ≤ loS v)
    (h2 : hiS v ≤ hiS (sta c k)) : Inv D (put c k v) := by
  intro i hi
  rw [put_sta c k hv hi]
  split_ifs with e
  · rw [e] at hi ⊢
    exact ⟨⟨h0, h2.trans (h k hi).1.2⟩, fun hd => ⟨((h k hi).2 hd).1.trans h1, h2.trans ((h k hi).2 hd).2⟩⟩
  · exact h i hi

/-- A box that passes the test of a leaf: its intervals at the images of the edges lie in those of the piece. -/
theorem lf_cells {p : Pc} (hp : pcK p = true) {m : Au} {D : List ℕ} {c : ℕ} (h : lfK p m D c = true) (inv : Inv D c) {k : ℕ} (hk : k < 57)
    (hg : ge m k < 57) (inj : ∀ i < 57, ge m i = ge m k → i = k) {Y : Config} {y z : Label} (q : Cell (sta c (ge m k)) Y y z) :
    Cell (sta p.st k) Y y z := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp (allN_all hq k hk)
  have u : hiS (sta p.st k) ≤ 60 := Nat.le_of_ble_eq_true u
  have sub : k ∈ p.sp → Cell (sta p.st k) Y y z := fun hs => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (allL_all h1 k hs)
    exact Cell.mono (inv _ hg).1.1 (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b) u q
  rcases Bool.or_eq_true_iff.mp v with v | v
  · have v : sta p.st k = dfl := Nat.eq_of_beq_eq_true v
    by_cases d : ge m k ∈ D
    · rcases Bool.or_eq_true_iff.mp (allL_all h2 _ d) with g | g
      · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp g
        rw [v]
        exact Cell.mono (inv _ hg).1.1 (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b) (by decide) q
      · obtain ⟨i, hi, e⟩ := anyL_ex g
        have li : i < 57 := Nat.blt_eq.mp (allL_all hp i hi)
        exact sub (inj i li (Nat.eq_of_beq_eq_true e) ▸ hi)
    · obtain ⟨a, b⟩ := (inv _ hg).2 d
      rw [v]
      exact Cell.mono (inv _ hg).1.1 a b (by decide) q
  · obtain ⟨i, hi, e⟩ := anyL_ex v
    exact sub (Nat.eq_of_beq_eq_true e ▸ hi)

theorem orN_ex {f : ℕ → ℕ} {j : ℕ} : ∀ {n : ℕ}, (orN f n).testBit j = true → ∃ k < n, f k = j
  | 0, h => by rw [orN, Nat.zero_testBit] at h; exact absurd h Bool.false_ne_true
  | n + 1, h => by
    have h : (2 ^ f n ||| orN f n).testBit j = true := h
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨k, hk, e⟩ := orN_ex h
      exact ⟨k, hk.trans (Nat.lt_succ_self n), e⟩
theorem orN_inj {f : ℕ → ℕ} (h : orN f 57 = 2 ^ 57 - 1) (lt : ∀ k < 57, f k < 57) : ∀ i < 57, ∀ k < 57, f i = f k → i = k := by
  let g : Fin 57 → Fin 57 := fun k => ⟨f k, lt k k.isLt⟩
  have s : Function.Surjective g := fun j => by
    have : (orN f 57).testBit j = true := by rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt]
    obtain ⟨k, hk, e⟩ := orN_ex this
    exact ⟨⟨k, hk⟩, Fin.ext e⟩
  have i := Finite.injective_iff_surjective.mpr s
  intro a ha b hb e
  exact congrArg Fin.val (@i ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ext e))

/-- What is needed of the hull: the row as a number, and its list of edges. -/
structure Ok (r : ℕ) (R : RW) : Prop where
  row : ∀ i j : Label, adjacent r i j = ad R i j
  edge : roK R = true

theorem Ok.es {r : ℕ} {R : RW} (o : Ok r R) : ∀ k < 57, (R.es.getD k e00).y < (R.es.getD k e00).z ∧ (R.es.getD k e00).z < 21 ∧
    ad R (R.es.getD k e00).y (R.es.getD k e00).z = true := by
  intro k hk
  have := allN_all o.edge k hk
  obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp this
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨Nat.blt_eq.mp a, Nat.blt_eq.mp b, c⟩

/-- The relabelling by an automorphism of the hull. -/
theorem au_sound {r : ℕ} {R : RW} (ok : Ok r R) {m : Au} (h : auK R m = true) :
    ∃ g : Equiv.Perm Label, (∀ i j : Label, ad R (g i) (g j) = ad R i j) ∧
      ∀ {p : Pc} {D : List ℕ} {c : ℕ}, pcK p = true → lfK p m D c = true → Inv D c → ∀ {Y : Config} {σ : Equiv.Perm Label}, Cells R c Y σ → Cells R p.st Y (g.trans σ) := by
  obtain ⟨h, full⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h
  have gl : ∀ k < 57, ge m k < 57 := fun k hk => Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (allN_all h3 k hk)).1
  have gi := orN_inj (f := ge m) (Nat.eq_of_beq_eq_true full) gl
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
  let g : Equiv.Perm Label := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have gv : ∀ i : Label, (g i).val = gg m i := fun _ => rfl
  refine ⟨g, fun i j => ?_, fun {p D c} pp mv inv {Y σ} H k hk => ?_⟩
  · have := allN_all (allN_all h2 i i.isLt) j j.isLt
    rw [gv, gv]
    revert this
    change (Bool.xor (ad R i j) (!ad R (gg m i) (gg m j))) = true → _
    cases ad R i j <;> cases ad R (gg m i) (gg m j) <;> simp
  · obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp (allN_all h3 k hk)
    have cc := lf_cells pp mv inv hk (gl k hk) (fun i hi e => gi i hi k hk e) (H _ (gl k hk))
    have lb : ∀ {a b : ℕ}, a < 21 → Nat.beq (gg m a) b = true → lb27 b = g (lb27 a) := by
      intro a b ha e
      have e : gg m a = b := Nat.eq_of_beq_eq_true e
      apply Fin.ext
      rw [gv, ← e]
      simp only [lb27, Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (lt a ha)]
    obtain ⟨by', bz, _⟩ := ok.es k hk
    have by' := by'.trans bz
    rcases Bool.or_eq_true_iff.mp t2 with t2 | t2
    · obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp t2
      rw [lb by' e1, lb bz e2] at cc
      exact cc
    · obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp t2
      rw [lb by' e1, lb bz e2] at cc
      exact cc.symm

/-- The subdivision: a piece contains the edges, after an automorphism. -/
theorem cv_sound {r : ℕ} {R : RW} (ok : Ok r R) {P : List Pc} {M : List Au} {N : List ℕ} (hM : ∀ m ∈ M, auK R m = true)
    (hP : ∀ p ∈ P, pcK p = true) {W : Bool} {Y : Config} {σ : Equiv.Perm Label} (tw : W = true → Two1 R Y σ) :
    ∀ (T : Cv) (c : ℕ), cvK W R P M N T c = true → Cells R c Y σ → Inv N c →
      ∃ p ∈ P, ∃ g : Equiv.Perm Label, (∀ i j : Label, ad R (g i) (g j) = ad R i j) ∧ Cells R p.st Y (g.trans σ) := by
  intro T
  induction T with
  | lf p a =>
    intro c h H inv
    obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
    have h1 : p < P.length := Nat.blt_eq.mp h1
    have h3 : a < M.length := Nat.blt_eq.mp h3
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h3] at h4
    obtain ⟨g, ga, gc⟩ := au_sound ok (hM _ (List.getElem_mem h3))
    exact ⟨P[p], List.getElem_mem h1, g, ga, gc (hP _ (List.getElem_mem h1)) h4 inv H⟩
  | nd k m a b ia ib =>
    intro c h H inv
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp h4
    have h4 := Nat.blt_eq.mp h4
    have h5 := Nat.blt_eq.mp h5
    obtain ⟨l1, l2, e1, e2, e3, e4⟩ := halves (sta_lt c k) h4 h5
    rcases split_cells (Nat.blt_eq.mp h1) h4 h5 (inv k (Nat.blt_eq.mp h1)).1.2 H with H | H
    · exact ia _ h2 H (inv.put l1 (e1.trans_lt (h4.trans_eq e2.symm)) e1.ge (e2.le.trans h5.le))
    · exact ib _ h3 H (inv.put l2 (e3.trans_lt (h5.trans_eq e4.symm)) (h4.le.trans e3.ge) e4.le)
  | tw i j a b ia ib =>
    intro c h H inv
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨w, h1⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨hi, hj⟩ := Bool.and_eq_true_iff.mp h1
    have hi := Nat.blt_eq.mp hi
    have hj := Nat.blt_eq.mp hj
    have go : ∀ {k : ℕ} {T : Cv}, (∀ c, cvK W R P M N T c = true → Cells R c Y σ → Inv N c →
        ∃ p ∈ P, ∃ g : Equiv.Perm Label, (∀ i j : Label, ad R (g i) (g j) = ad R i j) ∧ Cells R p.st Y (g.trans σ)) → k < 57 →
        (Nat.ble (hiS (sta c k)) 21 || (Nat.blt (loS (sta c k)) 21 && cvK W R P M N T (put c k (shS (sta c k))))) = true →
        chord Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z)) ≤ con% →
        ∃ p ∈ P, ∃ g : Equiv.Perm Label, (∀ i j : Label, ad R (g i) (g j) = ad R i j) ∧ Cells R p.st Y (g.trans σ) := by
      intro k T ih hk ht q
      have u2 := cell_hi (H k hk) q
      rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · exact absurd (Nat.le_of_ble_eq_true ht) (not_le.mpr u2)
      obtain ⟨u1, ht⟩ := Bool.and_eq_true_iff.mp ht
      have u1 := Nat.blt_eq.mp u1
      obtain ⟨-, l2, -, -, e3, e4⟩ := halves (sta_lt c k) u1 u2
      exact ih _ ht (put_cells l2 H (cell_shS (H k hk) q)) (inv.put l2 (e3.trans_lt (u2.trans_eq e4.symm)) (u1.le.trans e3.ge) e4.le)
    obtain ⟨a1, a2, -⟩ := ok.es i hi
    obtain ⟨b1, b2, -⟩ := ok.es j hj
    rcases two_edges (tw w) ⟨a1.trans a2, a2⟩ ⟨b1.trans b2, b2⟩ h4 with q | q
    · exact go ia hi h2 q
    · exact go ib hj h3 q

/-! ### Start boxes -/
theorem box_inv {N : List ℕ} {c : ℕ} (h : bvK N c = true) : Inv N c := by
  intro k hk
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp (allN_all h k hk)
  obtain ⟨u1, u2⟩ := Bool.and_eq_true_iff.mp u
  refine ⟨⟨Nat.blt_eq.mp u1, Nat.le_of_ble_eq_true u2⟩, fun hn => ?_⟩
  rcases Bool.or_eq_true_iff.mp v with v | v
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
  · obtain ⟨i, hi, e⟩ := anyL_ex v
    exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) hn

end T21.Cov
