import T21.EightWin
import T21.GenHull

/-! # Every hull degree of a minimizer is at most 7: the combination of the certificates

Three parts: no degree is 9 or more; not two vertices of degree 8; one vertex of degree 8 and all others at most 7, by rectangles for the numbers of vertices of
degree 4 and 7, and for `n7 = 0` also by conditions on the neighbours of the vertex of degree 8 (`ShutW`). -/
noncomputable section
namespace T21.C8
open Finset T21.CaseGeometry T21.Hull27
open scoped Classical

/-- the numbers of vertices of degree 4, 7, 8 in a rectangle `[a, b, d, e]`: `a ≤ n4 ≤ b`, `d ≤ n7 ≤ e`, one vertex of degree 8 -/
def Rect (r : ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → Prop := fun x y z => (r.1 ≤ x ∧ x ≤ r.2.1) ∧ (r.2.2.1 ≤ y ∧ y ≤ r.2.2.2) ∧ z = 1

/-- the rectangle `r` contains the pair `x, y` -/
def inR (x y : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool := Nat.ble r.1 x && (Nat.ble x r.2.1 && (Nat.ble r.2.2.1 y && Nat.ble y r.2.2.2))
/-- the certificate `e = (a, b, W)` applies to `n4 = x`, `k` neighbours of degree 4 and the sum `s` of the letters at the vertex of degree 8, and,
if `x = 1`, the sum `q` of the letters at the vertex of degree 4 -/
def inW (x k s q : ℕ) (e : ℕ × ℕ × Win) : Bool := Nat.ble e.1 x && (Nat.ble x e.2.1 && (Nat.ble e.2.2.l k && (Nat.ble k e.2.2.u && (Nat.ble e.2.2.L s && (Nat.ble s e.2.2.U &&
  ((Nat.beq x 1 && (Nat.ble e.2.2.t q && Nat.ble q e.2.2.v)) || (Nat.beq e.2.2.t 0 && Nat.ble 12 e.2.2.v)))))))
/-- all possible stars for `n4 = x`, `n7 = 0`: `k ≤ x`, the other `8 - k` neighbours have the letters 1, 2; for `x = 1` the vertex of degree 4 has the letters 1, 2, and once 3 if `k = 1` -/
def winOK (LW : List (ℕ × ℕ × Win)) (x : ℕ) : Bool :=
  (List.range 9).all fun k => Nat.blt x k || (List.range 17).all fun s => Nat.blt (k + s) 8 || (Nat.blt 16 (s + 2 * k) ||
    (List.range 13).all fun q => (Nat.beq x 1 && (Nat.blt q (4 + 2 * k) || Nat.blt (8 + k) q)) || LW.any (inW x k s q))
/-- the certificates cover all possible pairs: `n5 = 14 - 2 n4 + n7` and `n6 = 13 + n4 - 2 n7` are not negative -/
def coverOK (L : List (ℕ × ℕ × ℕ × ℕ)) (LW : List (ℕ × ℕ × Win)) : Bool :=
  (List.range 14).all fun x => (List.range 14).all fun y => Nat.blt (14 + y) (2 * x) || (Nat.blt (13 + x) (2 * y) || (L.any (inR x y) || (Nat.beq y 0 && winOK LW x)))

/-- sum of the letters of the neighbours -/
def nsum (T : Atlas) (v : Label) : ℕ := ∑ x ∈ T.nbr v, dc T x

theorem deg_le_of (h07 : Known) (nine : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Label), (A.atlas.nbr v).card < 9)
    (two : Shut8 fun x y z => 0 ≤ x ∧ 0 ≤ y ∧ 2 ≤ z) {L : List (ℕ × ℕ × ℕ × ℕ)} {LW : List (ℕ × ℕ × Win)} (ok : coverOK L LW = true)
    (one : ∀ r ∈ L, Shut8 (Rect r)) (win : ∀ e ∈ LW, ShutW e.1 e.2.1 e.2.2) : T21.Gen.SDeg := by
  intro Y hY A v
  by_contra no
  have le v : (A.atlas.nbr v).card ≤ 8 := Nat.le_of_lt_succ (nine Y hY A v)
  have v8 : (A.atlas.nbr v).card = 8 := by have := le v; omega
  have p := nd_pos A v8
  have q : nd A 8 = 1 := by
    by_contra h
    exact two Y hY A le ⟨Nat.zero_le _, Nat.zero_le _, by omega⟩
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have e1 := sum_deg A deg le (fun _ => 1)
  have e2 := sum_deg A deg le (fun h => h)
  rw [Icc48] at e1 e2
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  have c := List.all_eq_true.mp (List.all_eq_true.mp ok (nd A 4) (List.mem_range.mpr (by omega))) (nd A 7) (List.mem_range.mpr (by omega))
  have lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.ble_eq.mp h
  have be {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at c
  rcases c with c | c | c | ⟨n7, c⟩
  · have := lt c; omega
  · have := lt c; omega
  · obtain ⟨r, hr, c⟩ := List.any_eq_true.mp c
    unfold inR at c
    simp only [Bool.and_eq_true] at c
    exact one r hr Y hY A le ⟨⟨be c.1, be c.2.1⟩, ⟨be c.2.2.1, be c.2.2.2⟩, q⟩
  have n7 := Nat.eq_of_beq_eq_true n7
  -- the letters
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have r := A.regular hY.1 (by norm_num : (0 : ℝ) ≤ cap%) cap fac deg
  have eight := three_iff A le v8 q n7
  generalize hT : A.atlas = T at *
  have four x : dc T x = 0 ↔ (T.nbr x).card = 4 := by have := deg x; unfold dc; omega
  have parts (S : Finset Label) : S.card = (S.filter fun x => dc T x = 0).card + ((S.filter fun x => dc T x = 1).card +
      ((S.filter fun x => dc T x = 2).card + (S.filter fun x => dc T x = 3).card)) := by
    simp only [card_filter, ← sum_add_distrib]
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun x _ => ?_
    have := dc_lt T x
    generalize dc T x = a at *
    interval_cases a <;> rfl
  have self x : x ∉ T.nbr x := fun h => r.ne (Atlas.mem_nbr.mp h) rfl
  have sym {x y : Label} (h : x ∈ T.nbr y) : y ∈ T.nbr x := Atlas.mem_nbr.mpr (r.rev (Atlas.mem_nbr.mp h))
  -- the vertex of degree 8
  have pv := parts (T.nbr v)
  have sv : nsum T v = _ := sum_letters (T := T) (T.nbr v)
  have v3 : ((T.nbr v).filter fun x => dc T x = 3).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx h => self v (by have := (eight x).mp h; subst this; exact hx))
  rw [v8, v3] at pv
  rw [v3] at sv
  have fk : ((T.nbr v).filter fun x => dc T x = 0).card ≤ nd A 4 := by
    refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, ?_⟩
    rw [hT]; exact (four x).mp (mem_filter.mp hx).2
  -- the vertices of degree 4
  have s4 x (hx : (T.nbr x).card = 4) : nsum T x ≤ 12 := by
    have a := parts (T.nbr x); have b : nsum T x = _ := sum_letters (T := T) (T.nbr x); omega
  obtain ⟨z, z12, z1⟩ : ∃ z ≤ 12, nd A 4 = 1 → (∀ x, (T.nbr x).card = 4 → nsum T x = z) ∧
      4 + 2 * ((T.nbr v).filter fun x => dc T x = 0).card ≤ z ∧ z ≤ 8 + ((T.nbr v).filter fun x => dc T x = 0).card := by
    by_cases o : nd A 4 = 1
    · obtain ⟨x, hx⟩ := card_eq_one.mp o
      rw [hT] at hx
      have mx : (T.nbr x).card = 4 := (mem_filter.mp (by rw [hx]; exact mem_singleton_self x : x ∈ univ.filter fun v => (T.nbr v).card = 4)).2
      have un y (h : (T.nbr y).card = 4) : y = x := mem_singleton.mp (by rw [← hx]; exact mem_filter.mpr ⟨mem_univ y, h⟩)
      refine ⟨nsum T x, s4 x mx, fun _ => ⟨fun y hy => by rw [un y hy], ?_⟩⟩
      have a := parts (T.nbr x); have b : nsum T x = _ := sum_letters (T := T) (T.nbr x)
      have x0 : ((T.nbr x).filter fun y => dc T y = 0).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy h => self x (by have := un y ((four y).mp h); subst this; exact hy))
      have same : ((T.nbr x).filter fun y => dc T y = 3).card = ((T.nbr v).filter fun y => dc T y = 0).card := by
        by_cases m : x ∈ T.nbr v
        · rw [show ((T.nbr x).filter fun y => dc T y = 3) = {v} from by
              ext y; rw [mem_filter, mem_singleton, eight]; exact ⟨fun h => h.2, fun h => ⟨h ▸ sym m, h⟩⟩,
            show ((T.nbr v).filter fun y => dc T y = 0) = {x} from by
              ext y; rw [mem_filter, mem_singleton, four]; exact ⟨fun h => un y h.2, fun h => ⟨h ▸ m, h ▸ mx⟩⟩, card_singleton, card_singleton]
        · rw [filter_eq_empty_iff.mpr fun y hy h => m (sym (by have := (eight y).mp h; subst this; exact hy)),
            filter_eq_empty_iff.mpr fun y hy h => m (by have := un y ((four y).mp h); subst this; exact hy)]
      omega
    · exact ⟨0, by norm_num, fun h => absurd h o⟩
  -- the certificate
  have c := List.all_eq_true.mp c ((T.nbr v).filter fun x => dc T x = 0).card (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true _ _ ▸ c with c | c
  · have := lt c; omega
  have c := List.all_eq_true.mp c (nsum T v) (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, Bool.or_eq_true] at c
  rcases c with c | c | c
  · have := lt c; omega
  · have := lt c; omega
  have c := List.all_eq_true.mp c z (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at c
  rcases c with ⟨o, c⟩ | c
  · obtain ⟨-, z2, z3⟩ := z1 (Nat.eq_of_beq_eq_true o)
    rcases c with c | c <;> have := lt c <;> omega
  obtain ⟨e, he, c⟩ := List.any_eq_true.mp c
  unfold inW at c
  simp only [Bool.and_eq_true, Bool.or_eq_true] at c
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
  refine win e he Y hY A (by rw [hT]; exact le) v (by rw [hT]; exact v8) q n7 (be c1) (be c2) (hT ▸ ⟨be c3, be c4, be c5, be c6, fun x hx => ?_⟩)
  show _ ≤ nsum T x ∧ nsum T x ≤ _
  rcases c7 with ⟨o, t1, t2⟩ | ⟨t1, t2⟩
  · rw [(z1 (Nat.eq_of_beq_eq_true o)).1 x hx]; exact ⟨be t1, be t2⟩
  · rw [Nat.eq_of_beq_eq_true t1]; exact ⟨Nat.zero_le _, (s4 x hx).trans (be t2)⟩

end T21.C8
#print axioms T21.C8.deg_le_of
