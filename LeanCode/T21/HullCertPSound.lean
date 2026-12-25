import T21.HullCertPGeo
import T21.HullCertFaces

/-! # Meaning of the priced test: one inequality for all sets of long edges

`cutV`: the values of the faces are at most the energy bound, the angles and the changes `4 p - 2 C` of the long sides. `cut_real` is the case of a library of
face types. If the two prices of every edge have the sum `C`, the changes cancel and `hull` excludes the hull (`hull_sound`). -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Gen
open T21.Cls hiding byt lab1 byt_lt force_eq
open T21.Face.K (Pr)
open T21.Face (VecP edgeOK)
open scoped Classical

/-! ### The general inequality -/
theorem sum3 (g : ℕ → ℝ) : ∀ n, ∑ x ∈ range (3 * n), g x = ∑ i ∈ range n, (g (3 * i) + g (3 * i + 1) + g (3 * i + 2))
  | 0 => by simp
  | n + 1 => by rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum3 g n, sum_range_succ]; ring

/-- change of the bound of a face when a side with the price `p` is long -/
def ch (p : ℕ) (l : Bool) : ℝ := if l = true then 4 * (p : ℝ) - 2097150 else 0
/-- **One certificate, all sets of long edges.** `s i` is at most the bounds of the face `i` with the changes. -/
theorem cutV (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {p : Pr} {m b : ℕ} {H : List ℕ} (ok : Core p m H b) {T : Atlas}
    (hT : T = A.atlas ∨ T = flip A.atlas) {F : ℕ} (D : Darts F) {φ : ℕ → Label} (L : Lay T F φ) (X d : ℕ → ℕ) (vec : ∀ x < 114, VecP (X x))
    (op : ∀ x < 114, ∀ x' < 114, fv F (nx x) = fv F (nx (nx x')) → fv F (nx (nx x)) = fv F (nx x') → edgeOK b (X x) (X x') = true)
    (pr s : ℕ → ℕ) (w : ℕ → Bool → Bool → Bool → ℕ)
    (good : ∀ i < 38, GoodV p m (d (fv F (3 * i))) (d (fv F (3 * i + 1))) (d (fv F (3 * i + 2))) (X (3 * i)) (X (3 * i + 1)) (X (3 * i + 2)) (w i))
    (le : ∀ i < 38, ∀ l0 l1 l2, ¬ (l0 = true ∧ l1 = true ∧ l2 = true) →
      (s i : ℝ) ≤ w i l0 l1 l2 + 4194300 + (ch (pr (3 * i)) l0 + ch (pr (3 * i + 1)) l1 + ch (pr (3 * i + 2)) l2)) :
    ∑ i ∈ range 38, (s i : ℝ) < 2 ^ 20 * (2 * T21.U + 456 - Face.e0 H) + 2 * Real.pi * ∑ v ∈ range 21, ((m : ℝ) + d (v + 1)) + 159383400
      + ∑ x ∈ range 114, ch (pr x) (lg Y F φ x) := by
  have key := fit_boundV h07 hY A ok hT D L X d vec op
    (fun i => (w i (lg Y F φ (3 * i)) (lg Y F φ (3 * i + 1)) (lg Y F φ (3 * i + 2)) : ℕ) / 2 ^ 20 - 12) fun i hi => ⟨w i, good i hi, le_rfl⟩
  have e := (h07.s07 Y hY).1
  have s' := sum_le_sum fun i hi => le i (mem_range.mp hi) (lg Y F φ (3 * i)) (lg Y F φ (3 * i + 1)) (lg Y F φ (3 * i + 2)) (by
    have := lay_short h07 hY A hT L (x := 3 * i) (by have := mem_range.mp hi; omega)
    rwa [nx_0, nx_1] at this)
  rw [sum_add_distrib, sum_add_distrib, ← sum3 (fun x => ch (pr x) (lg Y F φ x)) 38, sum_const, card_range] at s'
  rw [sum_sub_distrib, ← sum_div, sum_const, card_range] at key
  have q : ∑ v ∈ range 21, ((m : ℝ) / 2 ^ 20 + d (v + 1) / 2 ^ 20) = (∑ v ∈ range 21, ((m : ℝ) + d (v + 1))) / 2 ^ 20 := by
    rw [sum_div]; exact sum_congr rfl fun v _ => by ring
  rw [q] at key
  generalize ∑ v ∈ range 21, ((m : ℝ) + d (v + 1)) = W at *
  generalize ∑ x ∈ range (3 * 38), ch (pr x) (lg Y F φ x) = Z at *
  generalize ∑ i ∈ range 38, ((w i (lg Y F φ (3 * i)) (lg Y F φ (3 * i + 1)) (lg Y F φ (3 * i + 2)) : ℕ) : ℝ) = Q at *
  generalize ∑ i ∈ range 38, (s i : ℝ) = S at *
  norm_num at s' key ⊢
  have : 2 * Real.pi * (W / 1048576) = 2 * Real.pi * W / 1048576 := by ring
  rw [this] at key
  linarith

/-- the bounds of a face with their numbers -/
def v7 (f : ℕ → ℕ) : Bool → Bool → Bool → ℕ
  | false, false, false => f 0
  | true, false, false => f 1
  | true, true, false => f 2
  | false, true, false => f 3
  | false, true, true => f 4
  | false, false, true => f 5
  | true, false, true => f 6
  | true, true, true => 0
theorem le7 {s p0 p1 p2 : ℕ} {f : ℕ → ℕ} (b0 : s ≤ f 0 + 4194300) (b1 : s ≤ f 1 + 4 * p0 + 2097150) (b2 : s ≤ f 2 + 4 * p0 + 4 * p1)
    (b3 : s ≤ f 3 + 4 * p1 + 2097150) (b4 : s ≤ f 4 + 4 * p1 + 4 * p2) (b5 : s ≤ f 5 + 4 * p2 + 2097150) (b6 : s ≤ f 6 + 4 * p2 + 4 * p0)
    (l0 l1 l2 : Bool) (ns : ¬ (l0 = true ∧ l1 = true ∧ l2 = true)) : (s : ℝ) ≤ v7 f l0 l1 l2 + 4194300 + (ch p0 l0 + ch p1 l1 + ch p2 l2) := by
  have b0 : (s : ℝ) ≤ f 0 + 4194300 := by exact_mod_cast b0
  have b1 : (s : ℝ) ≤ f 1 + 4 * p0 + 2097150 := by exact_mod_cast b1
  have b2 : (s : ℝ) ≤ f 2 + 4 * p0 + 4 * p1 := by exact_mod_cast b2
  have b3 : (s : ℝ) ≤ f 3 + 4 * p1 + 2097150 := by exact_mod_cast b3
  have b4 : (s : ℝ) ≤ f 4 + 4 * p1 + 4 * p2 := by exact_mod_cast b4
  have b5 : (s : ℝ) ≤ f 5 + 4 * p2 + 2097150 := by exact_mod_cast b5
  have b6 : (s : ℝ) ≤ f 6 + 4 * p2 + 4 * p0 := by exact_mod_cast b6
  unfold ch
  cases l0 <;> cases l1 <;> cases l2 <;> simp only [v7, if_true, Bool.false_eq_true, if_false] <;> first | linarith | exact absurd ⟨rfl, rfl, rfl⟩ ns

/-! ### Fields -/
/-- price and number of the vector of the side `x`, number of the weight of the vertex `v` -/
def pri (U x : ℕ) : ℕ := bt U (40 * x + 20) 20
def kn (U x : ℕ) : ℕ := bt U (40 * x + 16) 4
def lw (A v : ℕ) : ℕ := ax A (8 * v)
theorem kn_lt (U x : ℕ) : kn U x < 16 := bt_lt _ _ 4
theorem bt_byt (F k : ℕ) : bt F (8 * k) 8 = byt F k := by rw [← fld_eq F (8 * k) 8 (m := 255) (by norm_num), by_eq]

/-- the library `P` with `n` types is correct for the data `C` -/
def LibOK (C : Dat) (P n : ℕ) : Prop := ∀ j < n, (∀ l < 7, vb (typ P j) l < 2 ^ 26) ∧
  Good C (bt (typ P j) 16 12) (bt (typ P j) 56 12) (bt (typ P j) 96 12) (v7 (vb (typ P j)))

/-! ### The loop over the faces -/
/-- all seven choices -/
abbrev H0 : ℕ := 13479973336713870765757598744263302691024331148677648317163446992896
/-- sum of the values -/
def sv (V : ℕ) : ℕ := ∑ i ∈ range 38, bt V (48 * i) 47 / 2 ^ 16
def FacesOK (P n A F U V : ℕ) : Prop := ∀ i < 38, face P n A (bt F (24 * i) 24) (bt U (120 * i) 120) (bt V (48 * i) 47) H0 = true

theorem faces_ex {P n A F U V : ℕ} {k : ℕ → Bool} : ∀ {N S : ℕ}, faces P n A F U V (fun _ => H0) k N S = true →
    (∀ i < N, face P n A (bt F (24 * i) 24) (bt U (120 * i) 120) (bt V (48 * i) 47) H0 = true) ∧ k (S + ∑ i ∈ range N, bt V (48 * i) 47 / 2 ^ 16) = true
  | 0, S, h => ⟨fun _ h => absurd h (by omega), by rw [range_zero, sum_empty, add_zero]; exact h⟩
  | N + 1, S, h => by
    have h : (Bool.rec (motive := fun _ => Bool) false
        (faces P n A F U V (fun _ => H0) k N (Nat.add S (Nat.shiftRight (Nat.land (Nat.shiftRight V (Nat.mul 48 N)) 140737488355327) 16)))
        (face P n A (Nat.land (Nat.shiftRight F (Nat.mul 24 N)) 16777215) (Nat.land (Nat.shiftRight U (Nat.mul 120 N)) 1329227995784915872903807060280344575)
          (Nat.land (Nat.shiftRight V (Nat.mul 48 N)) 140737488355327) H0)) = true := h
    rw [fld_eq V _ 47 (by norm_num), fld_eq F _ 24 (by norm_num), fld_eq U _ 120 (by norm_num)] at h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    obtain ⟨g1, g2⟩ := faces_ex h2
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact g1 i hi
      · exact h1
    · rw [sum_range_succ, Nat.add_comm (∑ i ∈ range N, _), ← Nat.add_assoc]
      rwa [show Nat.shiftRight (bt V (Nat.mul 48 N) 47) 16 = bt V (48 * N) 47 / 2 ^ 16 from Nat.shiftRight_eq_div_pow _ _] at g2

section cut
variable {C : Dat} {Y : Config} {T : Atlas} {F P n A' U' V : ℕ} {φ : ℕ → Label}

/-- the labels in `U` are those of the sides -/
def Labs2 (F U : ℕ) : Prop := ∀ x < 114, bt U (40 * x) 8 = byt F (nx x) ∧ bt U (40 * x + 8) 8 = byt F (nx (nx x))
theorem labs_of (small : ∀ j < n, ∀ l < 7, vb (typ P j) l < 2 ^ 26) (h : FacesOK P n A' F U' V) : Labs2 F U' := by
  intro x hx
  obtain ⟨j, -, s, -, ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩, -⟩ := face_sound (bt_lt _ _ 24) (bt_lt _ _ 120) (bt_lt _ _ 47) small (h (x / 3) (by omega))
  have : x = 3 * (x / 3) ∨ x = 3 * (x / 3) + 1 ∨ x = 3 * (x / 3) + 2 := by omega
  generalize x / 3 = i at *
  rw [bt_bt _ _ _ _ _ (by norm_num), bt_bt _ _ _ _ _ (by norm_num)] at a b c d e f
  have z (t : ℕ) : bt F (24 * i + 8 * t) 8 = byt F (3 * i + t) := by rw [← bt_byt]; congr 1; ring
  have z0 := z 0; have z1 := z 1; have z2 := z 2
  norm_num at z0 z1 z2 a
  rcases this with rfl | rfl | rfl
  · rw [nx_0, nx_1, show 40 * (3 * i) = 120 * i by ring]; exact ⟨a.trans z1, b.trans z2⟩
  · rw [nx_1, nx_2, show 40 * (3 * i + 1) = 120 * i + 40 by ring, show 120 * i + 40 + 8 = 120 * i + 48 by ring]
    exact ⟨c.trans z2, d.trans (by rw [add_zero]; exact z0)⟩
  · rw [nx_2, nx_0, show 40 * (3 * i + 2) = 120 * i + 80 by ring, show 120 * i + 80 + 8 = 120 * i + 88 by ring]
    exact ⟨e.trans (by rw [add_zero]; exact z0), f.trans z1⟩

/-- the numbers of the vectors of the two sides of an edge fit together -/
def Pairs (F U : ℕ) : Prop := ∀ x < 114, ∀ x' < 114, fv F (nx x) = fv F (nx (nx x')) → fv F (nx (nx x)) = fv F (nx x') → kn U x' = sw (kn U x)

/-- change of the sum of the bounds of the faces when the side `x` is long -/
def chg (U : ℕ) (l : ℕ → Bool) (x : ℕ) : ℝ := ch (pri U x) (l x)

/-- one certificate with a library of face types -/
theorem cut_real (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (ok : C.OK) (hT : T = A.atlas ∨ T = flip A.atlas) (D : Darts F) (L : Lay T F φ)
    (lib : LibOK C P n) (h : FacesOK P n A' F U' V) (op : Pairs F U') :
    (sv V : ℝ) < 2 ^ 20 * (2 * T21.U + 456 - Face.e0 C.H) + 2 * Real.pi * ∑ v ∈ range 21, ((C.m : ℝ) + wt C.T.d (16 * lw A' (v + 1))) + 159383400
      + ∑ x ∈ range 114, chg U' (lg Y F φ) x := by
  have small : ∀ j < n, ∀ l < 7, vb (typ P j) l < 2 ^ 26 := fun j hj => (lib j hj).1
  have one : ∀ i < 38, ∃ w, GoodV C.p C.m (wt C.T.d (16 * lw A' (fv F (3 * i)))) (wt C.T.d (16 * lw A' (fv F (3 * i + 1)))) (wt C.T.d (16 * lw A' (fv F (3 * i + 2))))
      (vx C.T.X (kn U' (3 * i))) (vx C.T.X (kn U' (3 * i + 1))) (vx C.T.X (kn U' (3 * i + 2))) w ∧
      ∀ l0 l1 l2, ¬ (l0 = true ∧ l1 = true ∧ l2 = true) → ((bt V (48 * i) 47 / 2 ^ 16 : ℕ) : ℝ) ≤ w l0 l1 l2 + 4194300
        + (ch (pri U' (3 * i)) l0 + ch (pri U' (3 * i + 1)) l1 + ch (pri U' (3 * i + 2)) l2) := by
    intro i hi
    obtain ⟨j, hj, s, es, -, ⟨q0, q1, q2⟩, c0, c1, c2, c3, c4, c5, c6⟩ := face_sound (bt_lt _ _ 24) (bt_lt _ _ 120) (bt_lt _ _ 47) small (h i hi)
    rw [bt_bt _ _ _ _ _ (by norm_num), bt_bt _ _ _ _ _ (by norm_num)] at q0 q1 q2
    rw [bt_bt _ _ _ _ _ (by norm_num)] at c1 c2 c3 c4 c5 c6
    rw [bt_bt _ _ _ _ _ (by norm_num)] at c2 c4 c6
    have b0 := c0 (by decide +kernel); have b1 := c1 (by decide +kernel); have b2 := c2 (by decide +kernel); have b3 := c3 (by decide +kernel)
    have b4 := c4 (by decide +kernel); have b5 := c5 (by decide +kernel); have b6 := c6 (by decide +kernel)
    have z (t : ℕ) (ht : t < 3) : ax A' (bt F (24 * i + 8 * t) 8) = lw A' (fv F (3 * i + t)) := by
      rw [show 24 * i + 8 * t = 8 * (3 * i + t) by ring, bt_byt, (D.1 (3 * i + t) (by omega)).2.2]; rfl
    have z0 := z 0 (by norm_num); have z1 := z 1 (by norm_num); have z2 := z 2 (by norm_num)
    norm_num at z0 z1 z2 q0
    rw [z0] at q0; rw [z1] at q1; rw [z2] at q2
    refine ⟨v7 (vb (typ P j)), Good.toQ (kn_lt U') ?_, ?_⟩
    · have g := (lib j hj).2
      rw [q0, q1, q2] at g
      have e0 : qk F (kn U') (lw A') (3 * i) = bt U' (120 * i + 16) 4 + 16 * lw A' (fv F (3 * i)) := by unfold qk kn; rw [show 40 * (3 * i) + 16 = 120 * i + 16 by ring]
      have e1 : qk F (kn U') (lw A') (3 * i + 1) = bt U' (120 * i + 56) 4 + 16 * lw A' (fv F (3 * i + 1)) := by
        unfold qk kn; rw [show 40 * (3 * i + 1) + 16 = 120 * i + 56 by ring]
      have e2 : qk F (kn U') (lw A') (3 * i + 2) = bt U' (120 * i + 96) 4 + 16 * lw A' (fv F (3 * i + 2)) := by
        unfold qk kn; rw [show 40 * (3 * i + 2) + 16 = 120 * i + 96 by ring]
      rw [e0, e1, e2]; exact g
    · rw [← es]
      have p0 : pri U' (3 * i) = bt U' (120 * i + 20) 20 := by unfold pri; rw [show 40 * (3 * i) + 20 = 120 * i + 20 by ring]
      have p1 : pri U' (3 * i + 1) = bt U' (120 * i + 60) 20 := by unfold pri; rw [show 40 * (3 * i + 1) + 20 = 120 * i + 60 by ring]
      have p2 : pri U' (3 * i + 2) = bt U' (120 * i + 100) 20 := by unfold pri; rw [show 40 * (3 * i + 2) + 20 = 120 * i + 100 by ring]
      rw [← p0] at b1 b2 b6; rw [← p1] at b2 b3 b4; rw [← p2] at b4 b5 b6
      exact le7 b0 b1 b2 b3 b4 b5 b6
  choose! w g le using one
  have key := cutV h07 hY A ok.core hT D L (fun x => vx C.T.X (kn U' x)) (fun v => wt C.T.d (16 * lw A' v)) (fun x _ => ok.vec (kn_lt U' x))
    (fun x hx x' hx' h1 h2 => by have := ok.pair (kn_lt U' x); rwa [← op x hx x' hx' h1 h2] at this) (pri U') (fun i => bt V (48 * i) 47 / 2 ^ 16) w g le
  have sv' : (sv V : ℝ) = ∑ i ∈ range 38, ((bt V (48 * i) 47 / 2 ^ 16 : ℕ) : ℝ) := by unfold sv; push_cast; rfl
  rw [sv']; exact key

end cut
end T21.HC1
#print axioms T21.HC1.cut_real
