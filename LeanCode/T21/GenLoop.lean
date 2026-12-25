import T21.GenStep

/-! # Soundness of the checker: the third vertex -/

namespace T21.Gen
open Hull27 Hull27.Atlas Finset

variable {T : Atlas} {s : Label → ℕ} {C : Cls} {V : View} {φ : ℕ → Label} {P : ℕ → Prop} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {k : ℕ → Ag} {m : List ℕ} {t : Label}

theorem sum3 (w f1 f2 f3 A A2 B B2 X Y Z g K : ℕ) : w + 8 * K + 192 * X + g * Y + f1 + f2 + f3 + 8 * 1 * A + 8 * 1 * B
    + 8 * (1 + 1) * X + 8 * 1 * A2 + 8 * 1 * B2 + 8 * (1 + 1) * Y + 1 * Z =
    w + f1 + f2 + f3 + (8 * A + 8 * A2) + (8 * B + 8 * B2) + (208 * X + (g + 16) * Y + 1 * Z) + 8 * K := by ring

theorem holeN (ha : a < 32) : Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.shiftRight (enc (a :: d :: m)) 8) 24) (Nat.shiftLeft (8 * c) 16))
    (Nat.shiftLeft (8 * a) 8)) (Nat.add (8 * (m.length + 2)) 8) = hole (a :: c :: d :: m) := by
  have d1 := enc_div (l := [a]) (m := d :: m) (by simp; omega)
  have e1 : Nat.shiftRight (enc (a :: d :: m)) 8 = enc (d :: m) := (shr _ 1).trans d1
  rw [e1, show Nat.shiftLeft (enc (d :: m)) 24 = enc (d :: m) * 256 ^ 3 from shl _ 3, show Nat.shiftLeft (8 * c) 16 = 8 * c * 256 ^ 2 from shl _ 2,
    show Nat.shiftLeft (8 * a) 8 = 8 * a * 256 from shl _ 1]
  show enc (d :: m) * 256 ^ 3 + 8 * c * 256 ^ 2 + 8 * a * 256 + (8 * (m.length + 2) + 8) = _
  simp only [hole, enc, List.length_cons]
  omega

theorem kidN_ok (X : Ctx T s C) (E : Enc w V) (R0 : Real T s V b (fun _ => False) Hs φ) (ia : V.id a) (ib : V.id d) (n28 : V.n < 21)
    (hv : ∀ x, V.id x → φ x ≠ t)
    (R : ∀ r, deg T t ≤ r → ∃ φ', Real T s ((V.new r).face a d (V.n + 1) 1 1 (Function.update V.occ (V.n + 1) 1)) b (fun _ => False)
      ((a :: (V.n + 1) :: d :: m) :: Os) φ') (ab : a ≠ d) (t0 : V.τ a d = 0) (ra : 1 ≤ V.rm a) (rb : 1 ≤ V.rm d) (r : Ag) :
    (kidN (8 * a) (8 * d) (Nat.add (Nat.land (Nat.shiftRight w 5632) 255) 8) (enc (a :: d :: m)) (8 * (m.length + 2)) (Os.map hole) w b r).has (St T s) := by
  have en : Nat.add (Nat.land (Nat.shiftRight w 5632) 255) 8 = 8 * (V.n + 1) := by
    have : Nat.land (Nat.shiftRight w 5632) 255 = 8 * V.n := (by_eq w 704).trans E.n
    rw [this]; show 8 * V.n + 8 = _; ring
  have a28 := ia.2; have b28 := ib.2
  have z := fun y => R0.zero (x := V.n + 1) (y := y) (by omega)
  obtain ⟨ρ, h1, h2, h3⟩ : ∃ ρ, deg T t ≤ ρ ∧ (6 ≤ ρ ∧ ρ ≤ 7) ∧ @Bool.rec (fun _ => ℕ) E5 E4 (Nat.beq (Nat.land (Nat.shiftRight w 248) 255) 255) =
      Nat.add (Nat.add (Nat.shiftLeft 208 5632) (Nat.shiftLeft (255 - 8 * ρ + 16) 5888)) (Nat.shiftLeft 1 6400) := by
    have e7 : Nat.land (Nat.shiftRight w 248) 255 = 255 - V.q 7 := (by_eq w 31).trans (E.q 7 (by norm_num) le_rfl)
    have q28 := E.q28 7
    obtain ⟨d4, d7⟩ := X.reg t
    rw [sel_eq, nbeq, e7]
    by_cases q : V.q 7 = 0
    · refine ⟨6, ?_, by omega, by rw [if_pos (by simp [q])]; rfl⟩
      by_contra k
      have k : deg T t = 7 := by omega
      have := R0.left (v := t) d4 d7 fun x hx e => absurd e (hv x hx)
      rw [k] at this; omega
    · exact ⟨7, d7, by omega, by rw [if_neg (by simp; omega)]; rfl⟩
  obtain ⟨φ', R⟩ := R ρ h1
  have E1' := E.new (r := ρ) n28 h2.2
  set V' : View := { V.new ρ with occ := Function.update V.occ (V.n + 1) 0 } with hV'
  have A : Apart V' a d (V.n + 1) := ⟨⟨ia.1, Nat.le_succ_of_le ia.2⟩, ⟨ib.1, Nat.le_succ_of_le ib.2⟩, ⟨by omega, le_refl (V.n + 1)⟩, ab, by omega, by omega,
    t0, (z d).2, (z a).1⟩
  have ev : V'.face a d (V.n + 1) 1 1 (Function.update V'.occ (V.n + 1) (V'.occ (V.n + 1) + 1)) =
      (V.new ρ).face a d (V.n + 1) 1 1 (Function.update V.occ (V.n + 1) 1) := by
    simp [hV', View.face]
  have ro : ∀ x, x ≠ V.n + 1 → V'.rm x = V.rm x := fun x hx => Function.update_of_ne hx _ _
  have rn : V'.rm (V.n + 1) = ρ := Function.update_self ..
  have on : V'.occ (V.n + 1) = 0 := Function.update_self ..
  have E2' := E1'.next (e1 := 1) (e2 := 1) (o := 1) X A (by rw [ev]; exact R) (by rw [ro a (by omega)]; exact ra) (by rw [ro d (by omega)]; exact rb)
    (by rw [rn]; omega) (by rw [on]; norm_num)
  have e0 : 8 * 256 ^ 704 = E0 := (shl 8 704).symm
  rw [ev, face_eq, sum3, ← face_eq, ← two_eq, ← two_eq, ← three_eq, ← h3, e0] at E2'
  unfold kidN
  rw [en, sel_eq, nble, if_pos (by simp; omega)]
  refine Or.inl ⟨_, φ', _, R, E2', ?_⟩
  rw [List.map_cons, ← holeN (by omega)]

theorem Real.occ_le (R : Real T s V b (fun _ => False) Hs φ) (E : Enc w V) (X : Ctx T s C) (hx : x ∈ Hs.flatten) : V.occ x ≤ 7 := by
  classical
  have ix := R.flat_id hx
  have low : (nb V x).card ≤ 7 := by
    refine (R.map.nb_le' X.ht).trans ?_
    by_contra k
    obtain ⟨y, iy, ey, -, off, -⟩ := R.big (φ x) (by omega)
    rw [R.map.inj _ _ iy ix ey] at off
    exact off hx
  refine le_trans ?_ low
  rw [R.occ x (Or.inr hx), if_neg not_false, add_zero, ← flat_fst, List.count_eq_length_filter, List.filter_map, List.length_map]
  set F := (Hs.flatMap ring).filter ((fun y => y == x) ∘ Prod.fst)
  have hF : ∀ p ∈ F, p ∈ Hs.flatMap ring ∧ p.1 = x := fun p hp => by simpa [F] using hp
  have nd : (F.map Prod.snd).Nodup := (List.nodup_map_iff_inj_on (R.map.nodup.filter _)).mpr fun p hp q hq e =>
    Prod.ext ((hF p hp).2.trans (hF q hq).2.symm) e
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup nd]
  refine card_le_card fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨h1, rfl⟩ := hF p hp
  exact mem_nb.mpr ⟨(R.map.bd_id h1).2, Or.inr ((R.map.bd _ _).mp h1).2⟩

theorem shr3 (n : ℕ) : Nat.shiftRight (8 * n) 3 = n := by
  show (8 * n) >>> 3 = n
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem thr3_ok (X : Ctx T s C) (E : Enc w V) (R : Real T s V b (fun _ => False) ((a :: v :: m) :: Os) φ) (hm : 2 ≤ m.length) (r : Ag) :
    (thr3 (8 * a) (8 * v) (enc (a :: v :: m)) (8 * (m.length + 2)) (Os.map hole) w b r).has (St T s) := by
  have n28 := E.n28
  obtain ⟨ids, sm, -⟩ := R.small E (l := a :: v :: m) (by simp)
  have ia := ids a (by simp); have iv := ids v (by simp)
  have ma := E.rm7 a ia.1 ia.2; have mv := E.rm7 v iv.1 iv.2
  have a32 := sm a (by simp); have v32 := sm v (by simp)
  have m32 : ∀ x ∈ m, x < 32 := fun x hx => sm x (by simp [hx])
  have oc : ∀ c ∈ m, V.occ c ≤ 7 := fun c hc => R.occ_le E X (by simp [hc])
  have cond : ∀ x, V.rm x ≤ 7 → ((decide (255 - 8 * V.rm x = 255)) = true ↔ V.rm x = 0) := fun x hx => by rw [decide_eq_true_iff]; omega
  unfold thr3
  rw [full_eq E ia, full_eq E iv, sel_eq, nbeq, nbeq, sel_eq, sel_eq]
  simp only [cond a ma, cond v mv]
  have eF : ∀ c m2, m = c :: m2 → Nat.land (Nat.shiftRight (enc (a :: v :: m)) 16) 255 = 8 * c := by
    rintro c m2 rfl
    exact (by_eq _ 2).trans (enc_byt (l := [a, v]) (by simp; omega) (m32 c (by simp)))
  have eL : ∀ c m1, m = m1 ++ [c] → Nat.shiftRight (enc (a :: v :: m)) (Nat.sub (8 * (m.length + 2)) 8) = 8 * c := by
    rintro c m1 rfl
    have := enc_div (l := a :: v :: m1) (m := [c]) (by simp; exact ⟨a32, v32, fun x hx => m32 x (by simp [hx])⟩)
    rw [show Nat.sub (8 * ((m1 ++ [c]).length + 2)) 8 = 8 * (a :: v :: m1).length by simp [Nat.mul_add], shr]
    exact this
  rcases R.third X.ht X.pure (by rintro rfl; simp at hm) E.blank with ⟨t, hv, -, nn, -, -, hR⟩ | ⟨c, m2, rfl, h2, A, z, F, ra, rc⟩ |
    ⟨c, m1, rfl, h1, A, z, F, rb, rc⟩ | ⟨c, m1, m2, rfl, h1, h2, A, z1, z2, F, ra, rb, rc⟩ | ⟨c, rfl, -⟩
  · obtain ⟨-, -, ra, rb⟩ := hR _ le_rfl
    rw [if_neg (by omega), if_neg (by omega)]
    have hab : (a, v) ∈ ((a :: v :: m) :: Os).flatMap ring := by simp [ring_two]
    have nd := R.nd _ (List.mem_cons_self ..)
    exact kidN_ok X E R ia iv nn hv (fun r hr => by obtain ⟨φ', h, -⟩ := hR r hr; exact ⟨φ', h⟩) (by rintro rfl; simp at nd)
      ((R.map.bd _ _).mp hab).1 ra rb _
  · have kF := fun r => kidF_ok X E A z F ra rc (by have := oc c (by simp); omega) r
    rw [eF c m2 rfl]
    simp only [List.length_cons] at kF ⊢
    split_ifs with q1 q2
    · omega
    · exact kF r
    · omega
    · unfold thrA; rw [eF c m2 rfl]; exact kidN_tail (kF _)
  · have kL := fun r => kidL_ok X E A z F rb rc (by have := oc c (by simp); omega) r
    have len : (m1 ++ [c]).length + 2 = m1.length + 3 := by simp
    have eL' := eL c m1 rfl
    rw [eL']
    rw [len] at eL' ⊢
    split_ifs with q1 q2
    · omega
    · omega
    · exact kL r
    · unfold thrA; rw [eL']; exact kidN_tail (kidF_tail (mids_tail (kL r) _ _))
  · rw [if_neg (by omega), if_neg (by omega)]
    unfold thrA
    refine kidN_tail (kidF_tail ?_)
    have l1 : 1 ≤ m1.length := List.length_pos_of_ne_nil h1
    have l2 : 1 ≤ m2.length := List.length_pos_of_ne_nil h2
    have len : (m1 ++ c :: m2).length + 2 = m1.length + m2.length + 3 := by simp; omega
    rw [shr3, len]
    refine mids_hit (j := m1.length - 1) (show m1.length - 1 < m1.length + m2.length + 3 - 4 by omega) 24 fun r' => ?_
    rw [show 24 + 8 * (m1.length - 1) = 8 * (m1.length + 2) by omega]
    have : Nat.land (Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) (8 * (m1.length + 2))) 255 = 8 * c :=
      (by_eq _ _).trans (enc_byt (l := a :: v :: m1) (by simp; exact ⟨a32, v32, fun x hx => m32 x (by simp [hx])⟩) (m32 c (by simp)))
    rw [this]
    exact kidM_ok X E A z1 z2 F ra rb rc (by have := oc c (by simp); omega) (fun x hx => m32 x (by simp [hx])) r'
  · simp at hm

theorem fill_ok (X : Ctx T s C) (E : Enc w V) (R : Real T s V b (fun _ => False) ([a, v, c] :: Os) φ) (r e : Ag) :
    fill (8 * a) (8 * v) (8 * c) (Os.map hole) w b r e = e ∨ (fill (8 * a) (8 * v) (8 * c) (Os.map hole) w b r e).has (St T s) := by
  obtain ⟨ids, sm, -⟩ := R.small E (l := [a, v, c]) (by simp)
  have ia := ids a (by simp); have iv := ids v (by simp)
  unfold fill
  rw [edge_eq E iv ia, sel_eq, nbeq]
  by_cases q : V.τ v a = c
  · left; rw [if_pos (by simp [q])]
  right
  rw [if_neg (by simp; omega)]
  have nd := R.nd _ (List.mem_cons_self ..)
  rcases R.third X.ht X.pure (by simp) E.blank with ⟨t, hv, et, -⟩ | ⟨c', m2, h, h2, -⟩ |
    ⟨c', m1, h, h1, -⟩ | ⟨c', m1, m2, h, h1, h2, -⟩ | ⟨c', h, A, F⟩
  · -- a new vertex inside a triangle of labels: not in a triangulation without separating triangles
    have ed : ∀ x y, (x, y) ∈ ([a, v, c] :: Os).flatMap ring → V.τ y x ≠ 0 ∧ T.edge (φ x) (φ y) := fun x y h => by
      have := ((R.map.bd _ _).mp h).2; exact ⟨this, X.ht.rev (R.map.edge _ _ this).1⟩
    obtain ⟨e1, f1⟩ := ed a v (by simp [ring_two])
    obtain ⟨-, f2⟩ := ed v c (by simp [ring_two, steps])
    obtain ⟨-, f3⟩ := ed c a (by simp [ring_two, steps])
    rcases X.ht.clique _ _ _ f1 f2 f3 with h | h
    · exact absurd (h.a.next.symm.trans et) (hv c (ids c (by simp)))
    · have := (R.map.edge _ _ e1).2.symm.trans h.b.next
      exact absurd (R.map.inj _ _ (R.map.dom _ _ e1).2.2 (ids c (by simp)) this) q
  · simp at h; exact absurd h.2 h2
  · have := congrArg List.length h; simp at this; exact absurd (by simpa using this) h1
  · have := congrArg List.length h; simp at this; exact absurd (List.length_eq_zero_iff.mp (by omega)) h1
  · obtain rfl : c = c' := by simpa using h
    have F := F q
    have oc := R.occ_le E X (x := c) (by simp)
    have E' := E.next (o := 0) (e1 := 0) (e2 := 0) X A (by rw [add_zero, Function.update_eq_self]; exact F) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega)
    rw [add_zero (V.occ c), Function.update_eq_self] at E'
    simp only [mul_zero, zero_mul, add_zero] at E'
    obtain ⟨w1, V1, e1, E1, R1, n1⟩ := cls_ok (v := a) X F E' A.ia (Or.inl rfl) r _
    rw [e1]
    obtain ⟨w2, V2, e2, E2, R2, n2⟩ := cls_ok (v := v) X R1 E1 (by rw [View.id, n1]; exact A.ib) ⟨Or.inr (Or.inl rfl), A.ab.symm⟩ r _
    rw [e2]
    obtain ⟨w3, V3, e3, E3, R3, -⟩ := cls_ok (v := c) X R2 E2 (by rw [View.id, n2, n1]; exact A.ic) ⟨⟨Or.inr (Or.inr rfl), A.ac.symm⟩, A.bc.symm⟩ r _
    rw [e3]
    exact Or.inl ⟨V3, φ, Os, R3.none (by rintro x ⟨⟨⟨h | h | h, h1⟩, h2⟩, h3⟩; exacts [h1 h, h2 h, h3 h]), E3, rfl⟩

end T21.Gen
