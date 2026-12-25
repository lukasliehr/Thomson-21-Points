import T21.QuadTrip
import T21.QuadInj
import T21.QuadTab3

/-! # The tables of the four-point checker, tests of lists of quadruples and triples, relabellings -/
namespace T21.Quad
namespace K
/-- `f (S ∪ l)` if the numbers of `l` are different and not in the bit set `S` -/
noncomputable def maskK (f : Nat → Bool) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun S => f S) (fun k _ ih S => frc (Nat.pow 2 k) fun b => and (Nat.beq (Nat.land S b) 0) (frc (Nat.lor S b) ih)) l
/-- two lists without repetitions have the same elements -/
noncomputable def permK (l l' : List Nat) : Bool := maskK (fun S => maskK (fun S' => Nat.beq S S') l' 0) l 0
/-- `∀ i < n, p i` -/
noncomputable def allN (n : Nat) (p : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and (p i) ih) n
/-- the window of a pair of labels in any order -/
def win (Bx : List (Nat × Nat)) (i j : Nat) : Nat × Nat := List.getD Bx (cond (Nat.blt i j) (pno i j) (pno j i)) (0, 0)
/-- a relabelling: permutation of the labels that preserves the box -/
noncomputable def symK (Bx : List (Nat × Nat)) (P : Nat) : Bool :=
  and (allN 21 fun i => Nat.blt (pl P i) 21) (allN 21 fun j => allN j fun i => and (not (Nat.beq (pl P i) (pl P j)))
    ((fun a b : Nat × Nat => and (Nat.beq a.1 b.1) (Nat.beq a.2 b.2)) (win Bx (pl P i) (pl P j)) (List.getD Bx (pno i j) (0, 0))))
/-- the list `G` is a group of such relabellings, the identity is the first -/
noncomputable def grpK (Bx : List (Nat × Nat)) (G : List Nat) : Bool :=
  and (and (Nat.blt 0 (List.length G)) (allN 21 fun i => Nat.beq (pl (List.getD G 0 0) i) i))
    (and (List.all G (symK Bx)) (List.all G fun P => List.all G fun Q => List.any G fun R => allN 21 fun i => Nat.beq (pl R i) (pl P (pl Q i))))
end K
noncomputable section
open Finset K

/-! ### Tables, once for all certificates -/
theorem tb6_ok : tbOk 160 16 tb6 tM = true := by decide +kernel
theorem tb3_ok : tcOk 256 tb3 = true := by decide +kernel
theorem inj3 : Inj 3 g3 6 169 := inj_of (by decide +kernel)
theorem tb3_M : tb3.M = tM := rfl

theorem ones_eq (f : List ℕ → Bool) : ∀ Ts : List Ht, ones Ts f = f (Ts.map one)
  | [] => rfl
  | t :: Ts => by change ones Ts (fun l => f (one t :: l)) = _; rw [ones_eq _ Ts]; rfl
theorem allQ_mem {g : QD → Bool} : ∀ {l : List QD}, allQ l g = true → ∀ q ∈ l, g q = true
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: l, h, q, hq => by
    have h' : (g x && allQ l g) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h'.1
    · exact allQ_mem h'.2 q hq
theorem allT_mem {g : TD → Bool} : ∀ {l : List TD}, allT l g = true → ∀ q ∈ l, g q = true
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: l, h, q, hq => by
    have h' : (g x && allT l g) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h'.1
    · exact allT_mem h'.2 q hq
theorem quadsK_mem {Bx : List (ℕ × ℕ)} {l : List QD} (h : quadsK 160 16 Bx tb6 tM l = true) :
    ∀ q ∈ l, quadK 160 16 Bx tb6 tM (top 160 8407) (tb6.T3.map one) (tb6.T2.map one) (tb6.T1.map one) q = true := by
  simp only [quadsK, frc_eq, ones_eq] at h; exact allQ_mem h
theorem tripsK_mem {Bx : List (ℕ × ℕ)} {G : List ℕ} {Qs : List (List QD)} {Rt : List RD} {l : List TD} (h : tripsK 256 Bx G Qs Rt tb3 l = true) :
    ∀ t ∈ l, tripK 256 Bx G Qs Rt tb3 (top 256 169) (tb3.T3.map one) (tb3.T2.map one) (tb3.T1.map one) t = true := by
  simp only [tripsK, frc_eq, ones_eq] at h; exact allT_mem h

/-! ### Permutations of lists -/
theorem mask_sound {f : ℕ → Bool} : ∀ {l : List ℕ} {S : ℕ}, maskK f l S = true →
    ∃ S', f S' = true ∧ l.Nodup ∧ (∀ k ∈ l, S.testBit k = false) ∧ ∀ k, S'.testBit k = (S.testBit k || decide (k ∈ l))
  | [], S, h => ⟨S, h, List.nodup_nil, by simp, by simp⟩
  | k :: l, S, h => by
    have h' : (Nat.beq (S &&& 2 ^ k) 0 && maskK f l (S ||| 2 ^ k)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨S', a, b, c, d⟩ := mask_sound h'.2
    have h0 : S.testBit k = false := by
      have := congrArg (fun x => Nat.testBit x k) (Nat.eq_of_beq_eq_true h'.1)
      simpa using this
    have c' : ∀ i ∈ l, S.testBit i = false ∧ k ≠ i := fun i hi => by
      have := c i hi
      rw [Nat.testBit_lor, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
      exact ⟨this.1, by simpa using this.2⟩
    refine ⟨S', a, List.nodup_cons.2 ⟨fun hk => (c' k hk).2 rfl, b⟩, ?_, fun i => ?_⟩
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact h0
      · exact (c' i hi).1
    · rw [d, Nat.testBit_lor, Nat.testBit_two_pow]
      by_cases e : k = i
      · simp [e]
      · simp [e, Ne.symm e]
theorem perm_sound {l l' : List ℕ} (h : permK l l' = true) : l.Perm l' := by
  obtain ⟨S, h1, n1, -, m1⟩ := mask_sound (f := fun S => maskK (fun S' => Nat.beq S S') l' 0) h
  obtain ⟨S', h2, n2, -, m2⟩ := mask_sound h1
  refine (List.perm_ext_iff_of_nodup n1 n2).2 fun k => ?_
  have e := (m1 k).symm.trans ((congrArg (fun x => Nat.testBit x k) (Nat.eq_of_beq_eq_true h2)).trans (m2 k))
  simpa using e

/-! ### Relabellings -/
theorem allN_iff {p : ℕ → Bool} : ∀ {n : ℕ}, allN n p = true → ∀ i < n, p i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : (p n && allN n p) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact allN_iff h'.2 i hi
    · exact h'.1
open scoped Classical in
/-- the relabelling with the digits `P` -/
def sym (P : ℕ) : Sym := if h : Function.Bijective (fun i : Label => lb (pl P i.val)) then Equiv.ofBijective _ h else 1

theorem win_lt (Bx : List (ℕ × ℕ)) {i j : ℕ} (h : i < j) : win Bx i j = Bx.getD (pno i j) (0, 0) := by
  rw [win, show Nat.blt i j = true from by simpa using h]; rfl
theorem win_comm (Bx : List (ℕ × ℕ)) {i j : ℕ} (h : i ≠ j) : win Bx i j = win Bx j i := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [win_lt _ h, win, show Nat.blt j i = false from Bool.eq_false_iff.2 fun e => by rw [Nat.blt_eq] at e; omega]; rfl
  · rw [win_lt _ h, win, show Nat.blt i j = false from Bool.eq_false_iff.2 fun e => by rw [Nat.blt_eq] at e; omega]; rfl
theorem lohi_win (Bx : List (ℕ × ℕ)) {i j : ℕ} (hi : i < 21) (hj : j < 21) (h : i ≠ j) :
    (bx Bx).lo (lb i) (lb j) = ((win Bx i j).1 : ℤ) - 1000000 ∧ (bx Bx).hi (lb i) (lb j) = ((win Bx i j).2 : ℤ) - 1000000 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [win_lt _ h']; exact lohi h' hj
  · rw [win_comm _ h, win_lt _ h', Box.lo_comm, Box.hi_comm]; exact lohi h' hi

structure SymOk (Bx : List (ℕ × ℕ)) (P : ℕ) : Prop where
  lt : ∀ i < 21, pl P i < 21
  app : ∀ i < 21, sym P (lb i) = lb (pl P i)
  inv : (bx Bx).Inv (sym P)
  win : ∀ i < 21, ∀ j < 21, i ≠ j → win Bx (pl P i) (pl P j) = win Bx i j
  inj : ∀ i < 21, ∀ j < 21, i ≠ j → pl P i ≠ pl P j

theorem symK_sound {Bx : List (ℕ × ℕ)} {P : ℕ} (h : symK Bx P = true) : SymOk Bx P := by
  simp only [symK, Bool.and_eq_true] at h
  have h1 : ∀ i < 21, pl P i < 21 := fun i hi => by simpa using allN_iff h.1 i hi
  have h2 : ∀ j < 21, ∀ i < j, pl P i ≠ pl P j ∧ win Bx (pl P i) (pl P j) = Bx.getD (pno i j) (0, 0) := fun j hj i hi => by
    have := allN_iff (allN_iff h.2 j hj) i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨Nat.ne_of_beq_eq_false this.1, Prod.ext (Nat.eq_of_beq_eq_true this.2.1) (Nat.eq_of_beq_eq_true this.2.2)⟩
  have h3 : ∀ i < 21, ∀ j < 21, i ≠ j → pl P i ≠ pl P j := fun i hi j hj hij => by
    rcases lt_or_gt_of_ne hij with e | e
    · exact (h2 j hj i e).1
    · exact (h2 i hi j e).1.symm
  have h4 : ∀ i < 21, ∀ j < 21, i ≠ j → win Bx (pl P i) (pl P j) = win Bx i j := fun i hi j hj hij => by
    rcases lt_or_gt_of_ne hij with e | e
    · rw [(h2 j hj i e).2, win_lt _ e]
    · rw [win_comm _ (h3 i hi j hj hij), (h2 i hi j e).2, win_comm _ hij, win_lt _ e]
  have hb : Function.Bijective (fun i : Label => lb (pl P i.val)) := Finite.injective_iff_bijective.1 fun i j e => by
    by_contra hij
    exact h3 i i.2 j j.2 (fun e' => hij (Fin.ext e')) (by rw [← lb_val (h1 i i.2), ← lb_val (h1 j j.2)]; exact congrArg Fin.val e)
  have ha : ∀ i < 21, sym P (lb i) = lb (pl P i) := fun i hi => by
    rw [sym, dif_pos hb]; change lb (pl P (lb i).val) = _; rw [lb_val hi]
  have lv : ∀ i : Label, lb i.val = i := fun i => Fin.ext (lb_val i.2)
  refine ⟨h1, ha, fun i j hij => ?_, h4, h3⟩
  have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have a1 := lohi_win Bx (h1 i i.2) (h1 j j.2) (h3 i i.2 j j.2 hv)
  have a2 := lohi_win Bx i.2 j.2 hv
  rw [h4 i i.2 j j.2 hv] at a1
  rw [← ha i i.2, ← ha j j.2, lv, lv] at a1
  rw [lv, lv] at a2
  exact ⟨a1.1.trans a2.1.symm, a1.2.trans a2.2.symm⟩

open scoped Classical in
def Gs (G : List ℕ) : Finset Sym := (G.map sym).toFinset
structure GrpOk (Bx : List (ℕ × ℕ)) (G : List ℕ) : Prop where
  ok : ∀ P ∈ G, SymOk Bx P
  one : (1 : Sym) ∈ Gs G
  mul : ∀ p ∈ Gs G, ∀ q ∈ Gs G, p * q ∈ Gs G
  inv : ∀ p ∈ Gs G, (bx Bx).Inv p
theorem mem_Gs {G : List ℕ} {P : ℕ} (h : P ∈ G) : sym P ∈ Gs G := by classical exact List.mem_toFinset.2 (List.mem_map_of_mem h)
theorem of_Gs {G : List ℕ} {p : Sym} (h : p ∈ Gs G) : ∃ P ∈ G, sym P = p := by classical exact List.mem_map.1 (List.mem_toFinset.1 h)
theorem grpK_sound {Bx : List (ℕ × ℕ)} {G : List ℕ} (h : grpK Bx G = true) : GrpOk Bx G := by
  simp only [grpK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  have ok : ∀ P ∈ G, SymOk Bx P := fun P hP => symK_sound (h2 P hP)
  have lv : ∀ i : Label, lb i.val = i := fun i => Fin.ext (lb_val i.2)
  refine ⟨ok, ?_, ?_, ?_⟩
  · have hm : G.getD 0 0 ∈ G := by rw [List.getD_eq_getElem _ _ h0]; exact List.getElem_mem h0
    have : sym (G.getD 0 0) = 1 := Equiv.ext fun i => by
      have := (ok _ hm).app i i.2
      rw [lv, Nat.eq_of_beq_eq_true (allN_iff h1 i i.2), lv] at this
      exact this
    exact this ▸ mem_Gs hm
  · intro p hp q hq
    obtain ⟨P, hP, rfl⟩ := of_Gs hp
    obtain ⟨Q, hQ, rfl⟩ := of_Gs hq
    obtain ⟨R, hR, e⟩ := h3 P hP Q hQ
    have : sym P * sym Q = sym R := Equiv.ext fun i => by
      have a := (ok R hR).app i i.2
      rw [Nat.eq_of_beq_eq_true (allN_iff e i i.2), lv] at a
      have b := (ok Q hQ).app i i.2
      rw [lv] at b
      rw [Equiv.Perm.mul_apply, b, (ok P hP).app _ ((ok Q hQ).lt i i.2), a]
    exact this ▸ mem_Gs hR
  · intro p hp
    obtain ⟨P, hP, rfl⟩ := of_Gs hp
    exact (ok P hP).inv
end
end T21.Quad
#print axioms T21.Quad.tb6_ok
#print axioms T21.Quad.tb3_ok
#print axioms T21.Quad.grpK_sound
#print axioms T21.Quad.perm_sound
