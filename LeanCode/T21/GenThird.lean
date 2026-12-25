import T21.GenMove

/-! # The third vertex at a boundary dart: all possibilities -/

noncomputable section
open Finset
open scoped Classical
namespace T21.Gen
open Hull27 Hull27.Atlas

variable {T : Atlas} {s : Label → ℕ} {V V' : View} {φ : ℕ → Label} {P : ℕ → Prop}
  {a b c x y β r : ℕ} {H m m1 m2 : List ℕ} {hs os : List (List ℕ)} {v : Label}

/-- `V` with an isolated new label -/
def View.new (V : View) (r : ℕ) : View := { V with n := V.n + 1, rm := Function.update V.rm (V.n + 1) r }

/-- Nothing is known about labels that do not exist yet. -/
def View.Blank (V : View) : Prop := ∀ x, V.n < x → V.lab x = 0 ∧ V.kn x = 0 ∧ V.mark x = 0

theorem Real.zero (R : Real T s V β P hs φ) (h : V.n < x) : V.τ x y = 0 ∧ V.τ y x = 0 := by
  constructor <;> by_contra k
  · have := (R.map.dom _ _ k).1.2; omega
  · have := (R.map.dom _ _ k).2.1.2; omega

theorem Real.new (R : Real T s V β (fun _ => False) hs φ) (bl : V.Blank) (hv : ∀ x, V.id x → φ x ≠ v)
    (hr : deg T v ≤ r) : V.n < 21 ∧
    Pre T s (V.new r) β (fun _ => False) hs (Function.update φ (V.n + 1) v) ∧
    (∀ x, V.id x → Function.update φ (V.n + 1) v x = φ x) := by
  set φ' := Function.update φ (V.n + 1) v with hφ
  have old : ∀ x, V.id x → φ' x = φ x := fun x i => Function.update_of_ne (by have := i.2; omega) _ _
  have own : φ' (V.n + 1) = v := Function.update_self ..
  have ids : ∀ x, (V.new r).id x ↔ V.id x ∨ x = V.n + 1 := fun x => by simp only [View.id, View.new]; omega
  have inj : ∀ x y, (V.new r).id x → (V.new r).id y → φ' x = φ' y → x = y := by
    intro x y hx hy e
    rcases (ids x).mp hx with hx | rfl <;> rcases (ids y).mp hy with hy | rfl
    · rw [old x hx, old y hy] at e; exact R.map.inj x y hx hy e
    · rw [old x hx, own] at e; exact absurd e (hv x hx)
    · rw [old y hy, own] at e; exact absurd e.symm (hv y hy)
    · rfl
  have ico : Icc 1 (V.new r).n = insert (V.n + 1) (Icc 1 V.n) := by
    ext x; simp only [View.new, mem_Icc, mem_insert]; omega
  have fil (p : ℕ → Prop) [DecidablePred p] (h : ¬p (V.n + 1)) : (Icc 1 (V.new r).n).filter p = (Icc 1 V.n).filter p := by
    rw [ico, filter_insert, if_neg h]
  obtain ⟨b1, b2, b3⟩ := bl (V.n + 1) (by omega)
  have z := fun y => R.zero (x := V.n + 1) (y := y) (by omega)
  refine ⟨?_, ⟨?_, R.nd, ?_, ?_, ?_, ?_, ?_, R.occ, ?_, ?_⟩, old⟩
  · have := card_le_card_of_injOn (s := Icc 1 (V.new r).n) (t := (univ : Finset Label)) φ' (fun _ _ => mem_univ _)
      fun x hx y hy e => inj x y (mem_Icc.mp hx) (mem_Icc.mp hy) e
    simp [View.new, Label] at this
    omega
  · refine ⟨inj, fun x y h => ?_, fun x y h => ?_, R.map.rot, R.map.join, R.map.nodup, R.map.bd⟩
    · obtain ⟨i, j, k⟩ := R.map.dom x y h
      exact ⟨(ids _).mpr (Or.inl i), (ids _).mpr (Or.inl j), (ids _).mpr (Or.inl k)⟩
    · obtain ⟨i, j, k⟩ := R.map.dom x y h
      show T.edge (φ' x) (φ' y) ∧ T.turn (φ' x) (φ' y) = φ' (V.τ x y)
      rw [old x i, old y j, old _ k]; exact R.map.edge x y h
  · intro x hx h
    rcases (ids x).mp hx with hx | rfl
    · rw [old x hx]; exact R.lab x hx h
    · exact absurd b1 h
  · intro x hx
    rcases (ids x).mp hx with hx | rfl
    · rw [old x hx]
      have : (V.new r).rm x = V.rm x := Function.update_of_ne (by have := hx.2; omega) _ _
      rw [this]; exact R.rm x hx
    · rw [own]; simp only [View.new, Function.update_self]; omega
  · intro x hx k h
    rcases (ids x).mp hx with hx | rfl
    · have : (V.new r).rm x = V.rm x := Function.update_of_ne (by have := hx.2; omega) _ _
      rw [this]; exact R.labrm x hx k h
    · exact absurd b1 h
  · intro x hx
    rcases (ids x).mp hx with hx | rfl
    · rw [show (V.new r).kn x = V.kn x from rfl, R.kn x hx]
      refine congrArg (fun t => min (card t) 7) ?_
      ext y; rw [mem_nb, mem_nb, ids]
      constructor
      · rintro ⟨i, h⟩; exact ⟨Or.inl i, h⟩
      · rintro ⟨i | rfl, h⟩
        · exact ⟨i, h⟩
        · rcases h with h | h
          · exact absurd (z x).2 h
          · exact absurd (z x).1 h
    · rw [show (V.new r).kn (V.n + 1) = V.kn (V.n + 1) from rfl, b2]
      suffices h : (nb (V.new r) (V.n + 1)).card = 0 by rw [h]; rfl
      rw [card_eq_zero]
      refine filter_eq_empty_iff.mpr fun y _ h => ?_
      rcases h with h | h
      · exact h (z y).1
      · exact h (z y).2
  · intro h h4 h7
    rw [fil (fun x => (V.new r).lab x = h) (by rw [show (V.new r).lab (V.n + 1) = V.lab (V.n + 1) from rfl, b1]; omega)]
    exact R.q h h4 h7
  · rw [fil (fun x => (V.new r).mark x ≠ 0) (by simpa [View.new] using b3)]
    refine R.bank.trans (le_of_eq (sum_congr rfl fun x hx => ?_))
    rw [old x (mem_Icc.mp (mem_filter.mp hx).1)]
  · intro z hz
    obtain ⟨y, iy, ey, py, off, my⟩ := R.big z hz
    exact ⟨y, (ids y).mpr (Or.inl iy), (old y iy).trans ey, py, off, my⟩

/-- `c` is a label, and the face `a b c` is new. -/
structure Apart (V : View) (a b c : ℕ) : Prop where
  ia : V.id a
  ib : V.id b
  ic : V.id c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  t1 : V.τ a b = 0
  t2 : V.τ b c = 0
  t3 : V.τ c a = 0

theorem ring_two (a b : ℕ) (m : List ℕ) : ring (a :: b :: m) = (a, b) :: steps b m a := rfl

set_option maxHeartbeats 3000000 in
/-- The possibilities for the third vertex at the dart `a b` of the hole `a :: b :: m`. -/
theorem Real.third (R : Real T s V β (fun _ => False) ((a :: b :: m) :: os) φ) (ht : T.Sphere) (pure : T.Pure)
    (hm : m ≠ []) (bl : V.Blank) :
    (∃ v, (∀ x, V.id x → φ x ≠ v) ∧ T.turn (φ a) (φ b) = v ∧ V.n < 21 ∧ V.id a ∧ V.id b ∧ ∀ r, deg T v ≤ r → ∃ φ', Real T s
      ((V.new r).face a b (V.n + 1) 1 1 (Function.update V.occ (V.n + 1) 1)) β (fun _ => False)
      ((a :: (V.n + 1) :: b :: m) :: os) φ' ∧ 1 ≤ V.rm a ∧ 1 ≤ V.rm b) ∨
    (∃ c m2, m = c :: m2 ∧ m2 ≠ [] ∧ Apart V a b c ∧ V.τ a c = 0 ∧
      Real T s (V.face a b c 0 1 V.occ) β (· = b) ((a :: c :: m2) :: os) φ ∧ 1 ≤ V.rm a ∧ 1 ≤ V.rm c) ∨
    (∃ c m1, m = m1 ++ [c] ∧ m1 ≠ [] ∧ Apart V a b c ∧ V.τ c b = 0 ∧
      Real T s (V.face a b c 1 0 V.occ) β (· = a) ((b :: (m1 ++ [c])) :: os) φ ∧ 1 ≤ V.rm b ∧ 1 ≤ V.rm c) ∨
    (∃ c m1 m2, m = m1 ++ c :: m2 ∧ m1 ≠ [] ∧ m2 ≠ [] ∧ Apart V a b c ∧ V.τ c b = 0 ∧ V.τ a c = 0 ∧
      Real T s (V.face a b c 1 1 (Function.update V.occ c (V.occ c + 1))) β (fun _ => False)
        ((b :: (m1 ++ [c])) :: (a :: c :: m2) :: os) φ ∧ 1 ≤ V.rm a ∧ 1 ≤ V.rm b ∧ 2 ≤ V.rm c) ∨
    (∃ c, m = [c] ∧ Apart V a b c ∧ (V.τ b a ≠ c →
      Real T s (V.face a b c 0 0 V.occ) β (fun x => x = a ∨ x = b ∨ x = c) os φ)) := by
  have R' := R.toPre
  have hab : (a, b) ∈ ((a :: b :: m) :: os).flatMap ring := by simp [ring_two]
  obtain ⟨h0, h0'⟩ := (R.map.bd _ _).mp hab
  obtain ⟨ia, ib⟩ := R.map.bd_id hab
  have eab := ht.rev (R.map.edge _ _ h0').1
  obtain ⟨t, q⟩ := pure _ _ eab
  have e : T.turn (φ a) (φ b) = t := q.a.next
  have ndH : (a :: b :: m).Nodup := R.nd _ (by simp)
  have ndo : ∀ H ∈ os, H.Nodup := fun H h => R.nd H (by simp [h])
  have fl : ((a :: b :: m) :: os).flatten = a :: b :: (m ++ os.flatten) := by simp
  have occ : ∀ x, x ∈ a :: b :: (m ++ os.flatten) → V.occ x = (a :: b :: (m ++ os.flatten)).count x := by
    intro x h; have := R.occ x (Or.inr (by rw [fl]; exact h)); simpa [fl] using this
  by_cases old : ∃ c, V.id c ∧ φ c = t
  · right
    obtain ⟨c, ic, rfl⟩ := old
    have ac : a ≠ c := fun h => ht.ne q.c.edge (congrArg φ h.symm)
    have bc : b ≠ c := fun h => ht.ne q.b.edge (congrArg φ h)
    have hH : ∀ p ∈ ring (a :: b :: m), p ∈ ((a :: b :: m) :: os).flatMap ring := fun p h => by
      simp only [List.flatMap_cons, List.mem_append]; exact Or.inl h
    obtain ⟨cH, k1, k2⟩ := R.map.third ht pure hH (by simp [ring_two]) ic (R.cover c ic) e
    obtain ⟨f1, f2⟩ := R.map.free pure ia ib ic h0 eab e
    have ap : Apart V a b c := ⟨ia, ib, ic, fun h => ht.ne eab (congrArg φ h), ac, bc, h0, f1, f2⟩
    have cm : c ∈ m := by simpa [ac.symm, bc.symm] using cH
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem cm
    have cfl : c ∈ ((a :: b :: (m1 ++ c :: m2)) :: os).flatten := by simp
    have nd2 : (b :: (m1 ++ c :: m2)).Nodup := (List.nodup_cons.mp ndH).2
    -- a second edge at `c` only at the ends
    have z1 : m1 ≠ [] → V.τ c b = 0 := fun h => by
      by_contra k
      have k := k1 k
      obtain ⟨d, m1, rfl⟩ := List.exists_cons_of_ne_nil h
      have k' : (b, d) ∈ ring (a :: b :: (d :: m1 ++ c :: m2)) := by simp [ring_two, steps]
      have := steps_unique ndH k k'
      subst this
      simp at nd2
    have z2 : m2 ≠ [] → V.τ a c = 0 := fun h => by
      by_contra k
      have k := k2 k
      obtain ⟨d, m2, rfl⟩ := List.exists_cons_of_ne_nil h
      have k' : (c, d) ∈ ring (a :: b :: (m1 ++ c :: d :: m2)) := by simp [ring_two, steps_append, steps]
      have := steps_unique ndH k k'
      subst this
      simp at ndH
    have go := fun (P : ℕ → Prop) (os' : List (List ℕ)) => @Pre.face' T s V φ P a b c β _ os' R' ht pure ic e ac bc
    have cov : ∀ x, V.id x → x ≠ c → ∃ y, V.τ x y ≠ 0 := fun x i _ => R.cover x i
    rcases eq_or_ne m1 [] with rfl | h1 <;> rcases eq_or_ne m2 [] with rfl | h2
    · right; right; right
      refine ⟨c, rfl, ap, fun _ => ?_⟩
      refine (go (fun x => x = a ∨ x = b ∨ x = c) os (os.flatMap ring) 0 0 (Or.inl rfl) (Or.inl rfl) (by simp) (by simp)
        (by simp [ring_two, steps]) (by simp) ndo V.occ (fun x h => h) ?_ cov (fun _ => cfl)).1
      intro x hx
      rw [occ x (by simp only [List.nil_append, List.mem_cons, List.singleton_append]; tauto)]
      simp only [List.nil_append, List.cons_append, List.count_cons, beq_iff_eq]
      simp only [List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ndH
      split_ifs <;> first | omega | (exfalso; subst_vars; tauto)
    · left
      obtain ⟨F, i⟩ := go (· = b) ((a :: c :: m2) :: os) (steps c m2 a ++ os.flatMap ring) 0 1 (Or.inl rfl) (Or.inr rfl) (by simp)
        (fun _ => z2 h2) (by simp [ring_two, steps]) (by simp [ring_two]) (by
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hH
          · simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at ndH ⊢; tauto
          · exact ndo H hH) V.occ (fun x h => Or.inr (Or.inl h)) (by
          intro x hx
          rw [occ x (by simp at hx ⊢; tauto)]
          simp only [List.nil_append, List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq]
          split_ifs <;> omega) cov (fun _ => cfl)
      have i1 := i a ia
      have i2 := i c ic
      simp only [inc, ac, ac.symm, bc.symm, if_true, if_false] at i1 i2
      exact ⟨c, m2, rfl, h2, ap, z2 h2, F, by split_ifs at i1 <;> omega, by omega⟩
    · right; left
      obtain ⟨F, i⟩ := go (· = a) ((b :: (m1 ++ [c])) :: os) (steps b m1 c ++ os.flatMap ring) 1 0 (Or.inr rfl) (Or.inl rfl)
        (fun _ => z1 h1) (by simp) (by
          simp only [List.flatMap_cons, ring_two, steps_append, steps, one_ne_zero, if_false, if_true, List.nil_append, List.cons_append]
          refine List.Perm.cons _ ?_
          simp only [List.append_assoc, List.singleton_append]
          exact List.perm_middle) (by
          simp only [List.flatMap_cons, ring, steps_append, steps, one_ne_zero, if_false, if_true, List.nil_append, List.append_assoc, List.singleton_append]
          exact List.perm_middle) (by
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hH
          · exact nd2
          · exact ndo H hH) V.occ (fun x h => Or.inl h) (by
          intro x hx
          rw [occ x (by simp at hx ⊢; tauto)]
          simp only [List.cons_append, List.append_assoc, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq]
          split_ifs <;> omega) cov (fun _ => cfl)
      have i1 := i b ib
      have i2 := i c ic
      simp only [inc, ac.symm, bc, bc.symm, if_true, if_false] at i1 i2
      exact ⟨c, m1, rfl, h1, ap, z1 h1, F, by split_ifs at i1 <;> omega, by omega⟩
    · right; right; left
      obtain ⟨F, i⟩ := go (fun _ => False) ((b :: (m1 ++ [c])) :: (a :: c :: m2) :: os) (steps b m1 c ++ (steps c m2 a ++ os.flatMap ring)) 1 1
        (Or.inr rfl) (Or.inr rfl) (fun _ => z1 h1) (fun _ => z2 h2) (by
          simp [ring_two, steps_append]) (by
          simp only [List.flatMap_cons, ring, steps_append, steps, one_ne_zero, if_false, List.append_assoc, List.cons_append]
          refine (List.perm_middle (l₁ := steps b m1 c)).trans (List.Perm.cons _ ?_)
          exact List.perm_middle) (by
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hH
          · rw [← List.cons_append] at nd2 ⊢
            exact nd2.sublist (List.Sublist.append_left (by simp) _)
          rcases List.mem_cons.mp hH with rfl | hH
          · refine ndH.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.sublist_append_right _ _)))
          · exact ndo H hH) (Function.update V.occ c (V.occ c + 1)) (fun x h => h.elim) (by
          intro x hx
          by_cases xc : x = c
          · subst xc
            rw [Function.update_self, occ x (by simp)]
            simp only [List.cons_append, List.append_assoc, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, List.count_nil]
            split_ifs <;> first | omega | (exfalso; subst_vars; tauto)
          · rw [Function.update_of_ne xc, occ x (by simp at hx ⊢; tauto)]
            simp only [List.cons_append, List.append_assoc, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, List.count_nil]
            split_ifs <;> first | omega | (exfalso; subst_vars; tauto)) cov (fun _ => cfl)
      have i1 := i a ia
      have i2 := i b ib
      have i3 := i c ic
      simp only [inc, ac, ac.symm, bc, bc.symm, if_true, if_false] at i1 i2 i3
      exact ⟨c, m1, m2, rfl, h1, h2, ap, z1 h1, z2 h2, F, by split_ifs at i1 <;> omega, by split_ifs at i2 <;> omega, by omega⟩
  · left
    have hv : ∀ x, V.id x → φ x ≠ t := fun x i h => old ⟨x, i, h⟩
    obtain ⟨n28, -, -⟩ := R.new bl hv le_rfl
    refine ⟨t, hv, e, n28, ia, ib, fun r hr => ?_⟩
    obtain ⟨-, N, f⟩ := R.new bl hv hr
    have na : a ≠ V.n + 1 := by have := ia.2; omega
    have nb : b ≠ V.n + 1 := by have := ib.2; omega
    have z := fun y => R.zero (x := V.n + 1) (y := y) (by omega)
    have nf : ∀ x ∈ a :: b :: (m ++ os.flatten), x ≠ V.n + 1 := fun x hx h => by
      have := (N.flat_id (x := x) (by rw [fl]; exact hx))
      have := (R'.flat_id (x := x) (by rw [fl]; exact hx)).2
      omega
    have own : Function.update φ (V.n + 1) t (V.n + 1) = t := Function.update_self ..
    obtain ⟨F, i⟩ := @Pre.face' T s (V.new r) _ (fun _ => False) a b (V.n + 1) β _ ((a :: (V.n + 1) :: b :: m) :: os) N ht pure
      ⟨by omega, le_rfl⟩ (by rw [f a ia, f b ib, own]; exact e) na nb (steps b m a ++ os.flatMap ring) 1 1 (Or.inr rfl) (Or.inr rfl)
      (fun _ => (z b).1) (fun _ => (z a).2) (by simp [ring_two]) (by simp [ring_two, steps]; exact List.Perm.swap _ _ _) (by
        intro H hH
        rcases List.mem_cons.mp hH with rfl | hH
        · have k1 := nf a (by simp)
          have k2 := nf b (by simp)
          have k3 : V.n + 1 ∉ m := fun h => nf _ (by simp [h]) rfl
          simp only [List.nodup_cons, List.mem_cons, not_or] at ndH ⊢
          exact ⟨⟨k1, ndH.1⟩, ⟨k2.symm, k3⟩, ndH.2⟩
        · exact ndo H hH) (Function.update V.occ (V.n + 1) 1) (fun x h => h.elim) (by
        intro x hx
        by_cases xc : x = V.n + 1
        · subst xc
          have k1 := nf a (by simp)
          have k2 := nf b (by simp)
          have k3 : (m ++ os.flatten).count (V.n + 1) = 0 := List.count_eq_zero.mpr fun h => nf _ (by simp only [List.mem_cons]; exact Or.inr (Or.inr h)) rfl
          rw [List.count_append] at k3
          rw [Function.update_self]
          simp only [List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, k1, k2, if_true, if_false]
          omega
        · rw [Function.update_of_ne xc, occ x (by simp at hx ⊢; tauto)]
          simp only [List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, if_neg (Ne.symm xc), if_false]
          rfl) (by
        intro x i xc
        exact R.cover x ⟨i.1, by have := i.2; simp only [View.new] at this; omega⟩) (by
        intro h; exact absurd (bl (V.n + 1) (by omega)).1 h)
    have i1 := i a ⟨ia.1, Nat.le_succ_of_le ia.2⟩
    have i2 := i b ⟨ib.1, Nat.le_succ_of_le ib.2⟩
    have ab : a ≠ b := fun h => ht.ne eab (congrArg φ h)
    simp only [inc, na, nb, ab, ab.symm, if_true, if_false, View.new, Function.update_of_ne na, Function.update_of_ne nb] at i1 i2
    exact ⟨_, F, by omega, by omega⟩

end T21.Gen
