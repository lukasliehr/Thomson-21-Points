import T21.GenLoop

/-! # Soundness of the checker: tokens and the loop

`runs_sound`: if the last agenda is empty, no state of the first agenda is a part of the triangulation. -/

noncomputable section
namespace T21.Gen
open Hull27 Hull27.Atlas Finset

variable {T : Atlas} {s : Label → ℕ} {C : Cls} {V : View} {φ : ℕ → Label} {P : ℕ → Prop} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {k : ℕ → Ag} {m l : List ℕ} {t : Label}

/-! ## Third vertex -/

theorem thr2_ok (X : Ctx T s C) (E : Enc w V) (R : Real T s V b (fun _ => False) (l :: Os) φ) (r e : Ag) :
    thr2 (enc l) (8 * l.length) (Os.map hole) w b r e = e ∨ (thr2 (enc l) (8 * l.length) (Os.map hole) w b r e).has (St T s) := by
  obtain ⟨-, sm, -⟩ := R.small E (l := l) (by simp)
  unfold thr2
  rw [sel_eq, nble, sel_eq, nbeq]
  match l, R, sm with
  | [], _, _ => left; rfl
  | [_], _, _ => left; rfl
  | [_, _], _, _ => left; rfl
  | [a, v, c], R, sm =>
    have ha : Nat.land (enc [a, v, c]) 255 = 8 * a := by
      have := sm a (by simp); rw [land255]; simp only [enc]; omega
    have hv : Nat.land (Nat.shiftRight (enc [a, v, c]) 8) 255 = 8 * v :=
      (by_eq _ 1).trans (enc_byt (l := [a]) (by simpa using sm a (by simp)) (sm v (by simp)))
    have hc : Nat.shiftRight (enc [a, v, c]) 16 = 8 * c :=
      (shr _ 2).trans (enc_div (l := [a, v]) (m := [c]) (by simpa using ⟨sm a (by simp), sm v (by simp)⟩))
    rw [ha, hv, hc]
    exact fill_ok X E R r e
  | a :: v :: c :: d :: m, R, sm =>
    right
    have ha : Nat.land (enc (a :: v :: c :: d :: m)) 255 = 8 * a := by
      have := sm a (by simp); rw [land255]; simp only [enc]; omega
    have hv : Nat.land (Nat.shiftRight (enc (a :: v :: c :: d :: m)) 8) 255 = 8 * v :=
      (by_eq _ 1).trans (enc_byt (l := [a]) (by simpa using sm a (by simp)) (sm v (by simp)))
    rw [if_pos (by simp; omega), ha, hv]
    exact thr3_ok X E R (by simp) r

theorem St.keep (S : St T s w b hs) (r : Ag) : (Ag.cons w b hs r).has (St T s) := Or.inl S

theorem thr_ok (X : Ctx T s C) (S : St T s w b hs) (i j : ℕ) (r : Ag) :
    (thr (nth i hs) (8 * j) (del i hs) w b r (Ag.cons w b hs r)).has (St T s) := by
  have S' := S
  obtain ⟨V, φ, Hs, R, E, rfl⟩ := S'
  rcases nth_del (Hs.map hole) i with ⟨h0, -⟩ | ⟨p, q, h1, h2⟩
  · rw [h0]; exact S.keep r
  obtain ⟨Hs1, Hs2, rfl, rfl, h4⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨L, U, rfl, h5, rfl⟩ := List.map_eq_cons_iff.mp h4
  obtain ⟨-, sm, len⟩ := R.small E (l := L) (by simp)
  rw [h2, ← h5]
  unfold thr
  have e1 : Nat.land (hole L) 255 = 8 * L.length := by rw [land255, hole_mod (by omega)]
  have e2 : Nat.shiftRight (hole L) 8 = enc L := (shr _ 1).trans (hole_div (by omega))
  rw [e1, e2, rot_eq sm]
  have nl := R.nd L (by simp)
  have R' : Real T s V b (fun _ => False) ((L.drop j ++ L.take j) :: (Hs1 ++ U)) φ := by
    refine R.holes (fun H hH => ?_) ?_
    · rcases List.mem_cons.mp hH with rfl | hH
      · have := nl; rw [← List.take_append_drop j L] at this
        exact (List.perm_append_comm.nodup_iff).mp this
      · exact R.nd H (by simp at hH ⊢; tauto)
    · simp only [List.flatMap_append, List.flatMap_cons]
      have p1 : (ring L).Perm (ring (L.drop j ++ L.take j)) := by
        conv_lhs => rw [← List.take_append_drop j L]
        exact ring_rot _ _
      exact (List.perm_append_comm_assoc _ _ _).trans (p1.append_right _)
  have e3 : 8 * L.length = 8 * (L.drop j ++ L.take j).length := by rw [List.length_append, List.length_drop, List.length_take]; omega
  rw [e3, ← List.map_append]
  rcases thr2_ok X E R' r (Ag.cons w b ((Hs1 ++ L :: U).map hole) r) with h | h
  · rw [h]; exact S.keep r
  · exact h

/-! ## Final degrees -/

theorem opt_ok (X : Ctx T s C) (R : Real T s V b (fun _ => False) Hs φ) (E : Enc w V) (ix : V.id x) (l0 : V.lab x = 0) (r : Ag) :
    (opt w (8 * x) (192 + 8 * V.kn x) (192 + 8 * deg T (φ x)) (8 * cnt (deg T (φ x))) b (Hs.map hole) r).has (St T s) := by
  obtain ⟨d4, d7⟩ := X.reg (φ x)
  obtain ⟨q1, R'⟩ := R.set X.ht X.reg ix l0
  have q28 := E.q28 (deg T (φ x))
  have n28 := E.n28
  have x28 := ix.2
  have rm7 := E.rm7 x ix.1 ix.2
  have rle := R.rm x ix
  have kle := R.kn_le X.ht ix
  have eq : Nat.land (Nat.shiftRight w (8 * cnt (deg T (φ x)))) 255 = 255 - V.q (deg T (φ x)) := by
    rw [by_eq, E.q _ d4 d7]
  unfold opt
  rw [eq, sel_eq, nbeq, if_neg (by simp; omega)]
  have E' := E.label (r := deg T (φ x) - V.kn x) ix.1 ix.2 l0 d4 d7 q1 (by omega)
  have ew : asg w (8 * x) (192 + 8 * deg T (φ x)) (8 * cnt (deg T (φ x))) (192 + 8 * V.kn x) = w + (192 + 8 * deg T (φ x)) * 256 ^ x + 1 * 256 ^ cnt (deg T (φ x)) +
      (8 * (V.rm x - (deg T (φ x) - V.kn x))) * 256 ^ (736 + x) := by
    unfold asg
    rw [full_eq E ix]
    show w + Nat.shiftLeft _ _ + Nat.shiftLeft 1 _ + Nat.shiftLeft (255 + (192 + 8 * V.kn x) - (192 + 8 * deg T (φ x) + (255 - 8 * V.rm x))) (Nat.add 5888 (8 * x)) = _
    rw [at_rm, shl, shl, shl,
    show 255 + (192 + 8 * V.kn x) - (192 + 8 * deg T (φ x) + (255 - 8 * V.rm x)) = 8 * (V.rm x - (deg T (φ x) - V.kn x)) by omega]
  rw [ew]
  exact Or.inl ⟨_, φ, Hs, R', E', rfl⟩

theorem split_ok (X : Ctx T s C) (S : St T s w b hs) (hx : x ≤ 31) (r : Ag) : (split (8 * x) w b hs r).has (St T s) := by
  have S' := S
  obtain ⟨V, φ, Hs, R, E, rfl⟩ := S'
  have n28 := E.n28
  have n1 : 0 < byt w 0 := by have := E.q 4 le_rfl (by norm_num); have := E.q28 4; rw [show cnt 4 = 0 from rfl] at *; omega
  unfold split
  rw [by_eq, at_kn, by_eq, sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : byt w x = 0
  swap
  · rw [if_neg (by simpa using h1)]; exact S.keep r
  rw [if_pos (by simpa using h1)]
  by_cases h2 : byt w (704 + x) = 0
  · rw [if_pos (by simpa using h2)]; exact S.keep r
  rw [if_neg (by simpa using h2)]
  have x1 : 1 ≤ x := by rcases Nat.eq_zero_or_pos x with rfl | h; exacts [absurd h1 (by omega), h]
  have x28 : x ≤ 28 := by
    by_contra k
    obtain ⟨g, rfl⟩ : ∃ g, x = 24 + g := ⟨x - 24, by omega⟩
    have eq := E.q g (by omega) (by omega)
    have cg : cnt g = 24 + g := by have := cnt_or (h := g) (by omega) (by omega); omega
    rw [cg] at eq
    have := E.q28 g
    omega
  rw [E.kn x x1 x28] at h2 ⊢
  have ix : V.id x := ⟨x1, by by_contra k; rw [if_neg k] at h2; exact h2 rfl⟩
  rw [if_pos ix.2]
  have l0 : V.lab x = 0 := by
    rw [E.lab x x1 x28, code] at h1; by_contra k; rw [if_neg k] at h1; omega
  have go := fun r => opt_ok X R E ix l0 r
  obtain ⟨d4, d7⟩ := X.reg (φ x)
  have kle := R.kn_le X.ht ix
  obtain hd | hd | hd | hd : deg T (φ x) = 4 ∨ deg T (φ x) = 5 ∨ deg T (φ x) = 6 ∨ deg T (φ x) = 7 := by omega
  all_goals rw [hd] at go kle
  all_goals unfold split0; rw [sel_eq, nble, sel_eq, nble, sel_eq, nble]
  · rw [if_pos (by simp; omega), if_pos (by simp; omega)]; exact go _
  · have h5 : (split5 w (8 * x) (192 + 8 * V.kn x) b (Hs.map hole) r).has (St T s) := go _
    rw [if_pos (by simp; omega)]; split_ifs
    · exact opt_tail h5
    · exact h5
  · have h6 : (split6 w (8 * x) (192 + 8 * V.kn x) b (Hs.map hole) r).has (St T s) := go _
    split_ifs with q1 q2 q3
    · exact opt_tail (opt_tail h6)
    · exact opt_tail h6
    · exact h6
    · simp at q3; omega
  · have h7 : (opt w (8 * x) (192 + 8 * V.kn x) 248 248 b (Hs.map hole) r).has (St T s) := go _
    split_ifs
    · exact opt_tail (opt_tail (opt_tail h7))
    · exact opt_tail (opt_tail h7)
    · exact opt_tail h7
    · exact h7


/-! ## Slack -/

/-- The entry of the table for the degree `h` and the word with the number `i`; `st = 1, 3`: vertices of degree 4 are left,
`st = 2, 3`: vertices of degree 7 are left -/
def tabVal (t : Tr) (st h i : ℕ) : ℕ := t.get (h % 4 + 4 * st + 16 * (i / 3125)) / 256 ^ (2 * (i % 3125)) % 65536

/-- The slack that the table gives for a star with known degrees. -/
def Cls.sl (C : Cls) (h : ℕ) (ds : List ℕ) : ℕ := tabVal C.t 3 h (wnum ds)

/-- The letter `p` (0 for unknown) stands for the degree `d`. -/
def Lets (st p d : ℕ) : Prop := 4 ≤ d ∧ d ≤ 7 ∧ (p = d ∨ p = 0 ∧ (d = 4 → st = 1 ∨ st = 3) ∧ (d = 7 → 2 ≤ st))

/-- A word with unknown letters has at most the slack of every word that it stands for. -/
def TabOk (t : Tr) : Prop := ∀ st ≤ 3, ∀ ps ds : List ℕ, 4 ≤ ds.length → ds.length ≤ 7 → List.Forall₂ (Lets st) ps ds →
  tabVal t st ds.length (wnum ps) ≤ tabVal t 3 ds.length (wnum ds)

/-- The slacks of the vertices of degree at most 7 are at least the table values, for every first neighbour. -/
structure Slk (T : Atlas) (s : Label → ℕ) (C : Cls) : Prop where
  tab : TabOk C.t
  le : ∀ v u, T.edge v u → (T.nbr v).card ≤ 7 → C.sl (deg T v) (letters T v (deg T v) u) ≤ s v

def stat (V : View) : ℕ := (if V.q 4 = 0 then 0 else 1) + if V.q 7 = 0 then 0 else 2

theorem ent_eq (E : Enc w V) (T : Tr) (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) :
    ent T (Nat.land w low) (192 + 8 * h) (8 * i) = tabVal T (stat V) h i := by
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
  unfold ent tabVal
  rw [es, eh]
  show Nat.land (Nat.shiftRight (T.get (h % 4 + 4 * stat V + 16 * (8 * i / 25000))) (2 * (8 * i % 25000))) 65535 = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 2 * (8 * i % 25000) = 8 * (2 * (i % 3125)) by omega, shr]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem word_len (V : View) (v : ℕ) : ∀ n y, (V.word v n y).length = n
  | 0, _ => rfl
  | n + 1, y => by rw [View.word, List.length_cons, word_len V v n]
theorem letters_len (T : Atlas) (v : Label) : ∀ n i, (letters T v n i).length = n
  | 0, _ => rfl
  | n + 1, i => by rw [letters, List.length_cons, letters_len T v n]

theorem bank_ok (X : Ctx T s C) (K : Slk T s C) (S : St T s w b hs) {i u : ℕ} (hi : i ≤ 31) (hu : u ≤ 31) (r : Ag) :
    (bank C.t C.B (8 * i) (8 * u) w b hs r).has (St T s) := by
  have S' := S
  obtain ⟨V, φ, Hs, R, E, rfl⟩ := S'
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
  have m0 : V.mark i = 0 := by rw [← E.mark i i1 i28]; exact h1
  have i23 : i ≤ 21 := ii.2.trans n28
  have hl := R.lab i ii l0
  obtain ⟨d4, d7⟩ := X.reg (φ i)
  -- the value is at most the slack
  have le28 : ∀ a b, V.τ a b ≤ 28 := fun a b => by
    by_cases k : V.τ a b = 0
    · omega
    · have := (R.map.dom _ _ k).2.2.2; omega
  have t0 : ∀ b, V.τ 0 b = 0 := fun b => by by_contra k; have := (R.map.dom _ _ k).1.1; omega
  have hv : val C.t (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (byt w i) (8 * u) ≤ s (φ i) := by
    rw [E.lab i i1 i28, code, if_neg l0, hl]
    obtain ⟨n, hn⟩ : ∃ n, deg T (φ i) = n + 4 := ⟨deg T (φ i) - 4, by omega⟩
    have en : Nat.sub (Nat.shiftRight (192 + 8 * deg T (φ i)) 3) 25 = n + 3 := by
      rw [show 192 + 8 * deg T (φ i) = 8 * (24 + deg T (φ i)) by ring, shr3]; show 24 + _ - 25 = _; omega
    unfold val
    rw [en]
    rcases Nat.lt_or_ge 28 u with u29 | u28
    · -- no label
      have st : Gen.wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (ent C.t (Nat.land w low) (192 + 8 * deg T (φ i))) (n + 3) (8 * u) 0 =
          Gen.wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (ent C.t (Nat.land w low) (192 + 8 * deg T (φ i))) (n + 2)
            (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (8 * u)) 255) (Nat.add (dig (Nat.land w low) (8 * u)) (Nat.mul 5 0)) := rfl
      have z : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (8 * u)) 255 = 0 := by
        rw [by_eq, low_eq, byt_low (by omega), show Nat.mul 32 (8 * i) = 8 * (32 * i) by show 32 * (8 * i) = _; ring, shr, byt_div, E.third u i hu i1 i23,
          (R.zero (by omega)).1]
      rw [st, z, wrd_zero E t0 i1 i23]
      exact Nat.zero_le _
    · have := E.word_val le28 t0 i1 i23 (ent C.t (Nat.land w low) (192 + 8 * deg T (φ i))) (n + 3) u 0 u28
      rw [mul_zero] at this
      rw [this]
      by_cases wz : V.walk i (n + 3) u = 0
      · rw [if_pos wz]; exact Nat.zero_le _
      rw [if_neg wz, ent_eq E _ d4 d7]
      have u0 : V.τ u i ≠ 0 := fun h => wz (by rw [View.walk, h, R.walk_zero])
      have iu := (R.map.dom _ _ u0).1
      have F := R.word (x := i) X.reg (n + 3) u iu wz
      have e : T.edge (φ i) (φ u) := X.ht.rev (R.map.edge _ _ u0).1
      have c7 : (T.nbr (φ i)).card ≤ 7 := by
        by_contra k
        obtain ⟨x, ix, ex, -, -, mx, -⟩ := R.big (φ i) (by omega)
        rw [R.map.inj _ _ ix ii ex] at mx; exact mx m0
      refine le_trans ?_ (K.le _ _ e c7)
      have := K.tab (stat V) (by unfold stat; split_ifs <;> omega) (V.word i (n + 3 + 1) u) (letters T (φ i) (n + 3 + 1) (φ u))
        (by rw [letters_len]; omega) (by rw [letters_len]; omega) (F.imp fun p d ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp_right fun ⟨h4, h5⟩ => ⟨h4, fun k => by
          subst k; unfold stat; rw [if_neg (by omega)]; split_ifs <;> omega, fun k => by
          subst k; unfold stat; rw [if_neg (show ¬V.q 7 = 0 by omega)]; split_ifs <;> omega⟩⟩)
      rw [letters_len] at this
      unfold Cls.sl
      rw [hn]
      exact this
  have R2 := R.marked ii m0 hv
  have bd := R2.budget X.sum
  unfold bank1
  rw [sel_eq, nble, if_pos (by simpa using bd)]
  refine Or.inl ⟨_, φ, Hs, R2, ?_, rfl⟩
  have := E.one_mark ii.1 ii.2 m0
  convert this using 1
  show w + Nat.shiftLeft 1 (Nat.add 6144 (8 * i)) = _
  rw [at_mk, shl]

/-! ## The loop -/

theorem land248 (S : ℕ) : ∃ i ≤ 31, Nat.land S 248 = 8 * i := by
  have h1 : Nat.land S 248 ≤ 248 := Nat.and_le_right
  have h2 : Nat.land S 248 % 8 = 0 := by
    rw [show 8 = 2 ^ 3 by norm_num, ← Nat.and_two_pow_sub_one_eq_mod]
    show S &&& 248 &&& 7 = 0
    rw [Nat.and_assoc]; exact Nat.and_zero S
  exact ⟨Nat.land S 248 / 8, by omega, by omega⟩

variable {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

theorem fin_ok (X : Ctx T s C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (S : St T s w b hs) (i : ℕ) (r : Ag) :
    (fin ok i w b hs r).has (St T s) := by
  unfold fin
  rw [sel_eq, if_neg fun h => hok _ _ _ _ h S]
  match hs, S with
  | [], S =>
    have S' := S
    obtain ⟨V, φ, Hs, R, E, h⟩ := S'
    obtain rfl : Hs = [] := by simpa using h.symm
    have := (R.done X.ht X.conn E.n1).1
    show (@Bool.rec (fun _ => Ag) _ _ _).has _
    rw [show Nat.land (Nat.shiftRight w 5632) 255 = byt w 704 from by_eq w 704, E.n, sel_eq, nble, if_neg (by simp; omega)]
    exact S.keep r
  | _ :: _, S => exact S.keep r


theorem fin_tail (hr : r.has G) (i : ℕ) : (fin ok i w b hs r).has G := by
  refine has_sel hr ?_
  cases hs with
  | nil => exact has_sel hr (Or.inr hr)
  | cons H hs => exact Or.inr hr

theorem step_ok (X : Ctx T s C) (K : Slk T s C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (S : St T s w b hs) (t : ℕ) (r : Ag) :
    (step C ok t w b hs r).has (St T s) := by
  obtain ⟨i, hi, e1⟩ := land248 t
  obtain ⟨j, hj, e2⟩ := land248 (Nat.shiftRight t 5)
  refine has_sel (has_sel ?_ ?_) (has_sel ?_ (fin_ok X hok S _ _))
  · show (thr (nth _ hs) (Nat.land (Nat.shiftRight t 5) 248) (del _ hs) w b r (Ag.cons w b hs r)).has _
    rw [e2]; exact thr_ok X S _ _ _
  · rw [e1]; exact split_ok X S hi r
  · rw [e1, e2]; exact bank_ok X K S hi hj r

theorem step_tail (hr : r.has G) (t : ℕ) : (step C ok t w b hs r).has G :=
  has_sel (has_sel (thr2_tail hr (Or.inr hr)) (split_tail hr)) (has_sel (bank_tail hr) (fin_tail hr _))

theorem go_ok (X : Ctx T s C) (K : Slk T s C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (f : ℕ) :
    ∀ t A, A.has (St T s) → (go C ok f t A).has (St T s) := by
  induction f with
  | zero => intro t A h; exact h
  | succ f ih =>
    intro t A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ _ (h.elim (fun S => step_ok X K hok S t r) fun hr => step_tail hr t)

theorem runs_ok (X : Ctx T s C) (K : Slk T s C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (L : List ℕ) :
    ∀ A, A.has (St T s) → (runs C ok L A).has (St T s) := by
  induction L with
  | nil => intro A h; exact h
  | cons t L ih =>
    intro A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ (go_ok X K hok _ _ _ h)

/-- If the checker ends with an empty agenda, no state of the first agenda is a part of `T`. -/
theorem runs_sound (X : Ctx T s C) (K : Slk T s C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) {L : List ℕ} {A : Ag}
    (h : (runs C ok L A).done = true) : ¬A.has (St T s) := by
  intro hA
  have := runs_ok X K hok L A hA
  cases hr : runs C ok L A with
  | nil => rw [hr] at this; exact this
  | cons w b hs r => rw [hr] at h; exact Bool.false_ne_true h

end T21.Gen
