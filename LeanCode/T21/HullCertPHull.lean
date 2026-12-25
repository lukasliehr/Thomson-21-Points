import T21.HullCertPSound
import T21.HullCertPKernel

/-! # The priced test: a hull whose prices cancel is impossible -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Gen
open T21.Cls hiding byt lab1 byt_lt force_eq
open scoped Classical
variable {Y : Config} {F U' : ℕ} {φ : ℕ → Label}

/-! ### Prices that cancel -/
theorem pairs_of {R : ℕ} (hU : U' < 2 ^ 4560) (D : Darts F) (l : Labs2 F U') (e : edges U' R = true) : Pairs F U' ∧
    ∀ x < 114, ∃ x' < 114, fv F (nx x) = fv F (nx (nx x')) ∧ fv F (nx (nx x)) = fv F (nx x') ∧ pri U' x + pri U' x' = 1048575 := by
  have fb (y : ℕ) (hy : y < 114) : byt F y = 8 * fv F y := (D.1 y hy).2.2
  have ex : ∀ x < 114, ∃ x' < 114, fv F (nx x) = fv F (nx (nx x')) ∧ fv F (nx (nx x)) = fv F (nx x') ∧ pri U' x + pri U' x' = 1048575 ∧ kn U' x = sw (kn U' x') := by
    intro x hx
    have a := l x hx
    have p := (D.1 _ (nx_lt hx)).1
    obtain ⟨y, hy, e1, e2, e3, e4⟩ := edges_sound hU e hx (by rw [a.1, fb _ (nx_lt hx)]; omega)
    have b := l y hy
    rw [a.1, b.2, fb _ (nx_lt hx), fb _ (nx_lt (nx_lt hy))] at e1
    rw [a.2, b.1, fb _ (nx_lt (nx_lt hx)), fb _ (nx_lt hy)] at e2
    exact ⟨y, hy, by omega, by omega, e4, e3⟩
  refine ⟨fun x hx x' hx' h1 h2 => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, e1, e2, -, e3⟩ := ex x hx
    have : y = x' := nx_inj (D.2 _ (nx_lt hy) _ (nx_lt hx') (e2.symm.trans h2) (e1.symm.trans h1))
    rw [e3, ← this, sw_sw (kn_lt _ _)]
  · obtain ⟨y, hy, e1, e2, e3, -⟩ := ex x hx
    exact ⟨y, hy, e1, e2, e3⟩

theorem lg_partner {x x' : ℕ} (h1 : fv F (nx x) = fv F (nx (nx x'))) (h2 : fv F (nx (nx x)) = fv F (nx x')) : lg Y F φ x = lg Y F φ x' := by
  unfold lg; rw [h1, h2, long_symm]

/-- the changes of the two sides of every edge cancel -/
theorem chg_zero (D : Darts F) (h : ∀ x < 114, ∃ x' < 114, fv F (nx x) = fv F (nx (nx x')) ∧ fv F (nx (nx x)) = fv F (nx x') ∧ pri U' x + pri U' x' = 1048575) :
    ∑ x ∈ range 114, chg U' (lg Y F φ) x = 0 := by
  choose! g g1 g2 g3 g4 using h
  have inv (x : ℕ) (hx : x < 114) : g (g x) = x := by
    have a := g1 x hx; have b := g1 _ a
    exact nx_inj (D.2 _ (nx_lt b) _ (nx_lt hx) ((g3 _ a).symm.trans (g2 x hx).symm) ((g2 _ a).symm.trans (g3 x hx).symm))
  refine sum_involution (fun x _ => g x) (fun x hx => ?_) (fun x hx ne => ?_) (fun x hx => mem_range.mpr (g1 x (mem_range.mp hx))) (fun x hx => inv x (mem_range.mp hx))
  · have hx := mem_range.mp hx
    have e : (pri U' x : ℝ) + pri U' (g x) = 1048575 := by exact_mod_cast g4 x hx
    unfold chg ch
    rw [← lg_partner (Y := Y) (φ := φ) (g2 x hx) (g3 x hx)]
    split_ifs
    · linarith
    · norm_num
  · intro e
    have := g4 x (mem_range.mp hx)
    have e : g x = x := e
    rw [e] at this; omega

/-! ### One hull -/
theorem block_eq (w H k : ℕ) : block w H k = bt H (w * k) w := by
  show (H >>> (w * k)) % 2 ^ w = _; rw [Nat.shiftRight_eq_div_pow]; rfl
theorem shr_bt (D s t w : ℕ) : bt (Nat.shiftRight D s) t w = bt D (s + t) w := by
  rw [show Nat.shiftRight D s = D / 2 ^ s from Nat.shiftRight_eq_div_pow D s, bt, bt, Nat.div_div_eq_div_mul, ← pow_add]

/-- sum of the weights of the vertices -/
theorem weights_eq (dd A : ℕ) : ∀ n, weights dd A n = ∑ v ∈ range n, wt dd (16 * lw A (v + 1))
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, ← weights_eq dd A n]
    show weights dd A n + wt dd (16 * ax A (8 + 8 * n)) = _
    rw [show 8 + 8 * n = 8 * (n + 1) by ring]; rfl

/-- the number `th` is at least the bound for the sum of the values without the angles -/
def ThOK (C : Dat) (th : ℕ) : Prop :=
  (1000000 : ℝ) * (2 ^ 20 * (2 * T21.U + 456 - Face.e0 C.H) + 159383400) + 6283186 * (21 * C.m) ≤ th

/-- the parts of the data of one hull -/
abbrev dA (D : ℕ) : ℕ := bt D 0 176
abbrev dU (D : ℕ) : ℕ := bt D 176 4560
abbrev dV (D : ℕ) : ℕ := bt D 4736 1824

theorem angle_le (m W : ℕ) (dd A : ℕ) (hW : W = weights dd A 21) : 1000000 * (2 * Real.pi * ∑ v ∈ range 21, ((m : ℝ) + wt dd (16 * lw A (v + 1)))) ≤
    6283186 * (21 * m) + 6283186 * W := by
  rw [sum_add_distrib, sum_const, card_range, hW, weights_eq]
  push_cast
  have p := Real.pi_lt_d6
  have h : (0 : ℝ) ≤ ∑ v ∈ range 21, (wt dd (16 * lw A (v + 1)) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  generalize ∑ v ∈ range 21, (wt dd (16 * lw A (v + 1)) : ℝ) = Q at *
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr p.le) hm, mul_nonneg (sub_nonneg.mpr p.le) h]

theorem frc (e : ℕ) (f : ℕ → Bool) : T21.Cls.force e f = f e := by unfold T21.Cls.force; rfl
/-- The parts of `hullH`, with variables for `edges`, `faces`, `weights`: the kernel evaluates the condition of a `Bool.rec` as soon as it
compares two different terms, and with the real functions this never ends. -/
theorem hullH_abs (e : ℕ → ℕ → Bool) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ → ℕ → ℕ)
    (P n dd th F a u y r : ℕ) (H : ℕ → ℕ) (h : (T21.Cls.force a fun A => T21.Cls.force u fun U => T21.Cls.force y fun Y =>
      Bool.rec (motive := fun _ => Bool) false (g P n A F U Y H (fun S => Nat.ble (Nat.add th (Nat.mul 6283186 (w dd A 21))) (Nat.mul 1000000 S)) 38 0)
        (T21.Cls.force r fun R => e U R)) = true) :
    e u r = true ∧ g P n a F u y H (fun S => Nat.ble (Nat.add th (Nat.mul 6283186 (w dd a 21))) (Nat.mul 1000000 S)) 38 0 = true := by
  simp only [frc] at h
  exact and2_iff.mp h
theorem hullH_ex (P n dd th F D : ℕ) (H : ℕ → ℕ) (h : hullH P n dd th H F D = true) :
    edges (block 4560 (Nat.shiftRight D 176) 0) (block 912 (Nat.shiftRight D 6560) 0) = true ∧
    faces P n (block 176 D 0) F (block 4560 (Nat.shiftRight D 176) 0) (block 1824 (Nat.shiftRight D 4736) 0) H
      (fun S => Nat.ble (Nat.add th (Nat.mul 6283186 (weights dd (block 176 D 0) 21))) (Nat.mul 1000000 S)) 38 0 = true := by
  unfold hullH at h
  exact hullH_abs edges faces weights P n dd th F _ _ _ _ H h
theorem ble_mul {a b c x y : ℕ} (h : Nat.ble (Nat.add a (Nat.mul x b)) (Nat.mul y c) = true) : a + x * b ≤ y * c := Nat.le_of_ble_eq_true h
theorem hull_ex {P n dd th F D : ℕ} (h : hull P n dd th F D = true) : ∃ R, edges (dU D) R = true ∧ FacesOK P n (dA D) F (dU D) (dV D) ∧
    th + 6283186 * weights dd (dA D) 21 ≤ 1000000 * sv (dV D) := by
  unfold hull at h
  obtain ⟨h1, h2⟩ := hullH_ex _ _ _ _ _ _ _ h
  rw [block_eq, shr_bt] at h1
  rw [block_eq, block_eq, block_eq, shr_bt, shr_bt] at h2
  obtain ⟨f1, f2⟩ := faces_ex h2
  have f2 := ble_mul f2
  rw [Nat.zero_add] at f2
  exact ⟨_, h1, f1, f2⟩

/-- **The priced test excludes the hull**, with the orientation of the code or the other one. -/
theorem hull_sound (h07 : Known) {C : Dat} (ok : C.OK) {P n th : ℕ} (lib : LibOK C P n) (hth : ThOK C th) {F D : ℕ} (h : hull P n C.T.d th F D = true)
    (dF : darts 38 F 0 = true) {Y : Config} (hY : minimizes Y) (A : Faceted Y) : ¬ (Fit A.atlas F ∨ Fit (flip A.atlas) F) := by
  intro fit
  obtain ⟨T, hT, φ, inj, tri⟩ : ∃ T, (T = A.atlas ∨ T = flip A.atlas) ∧ Fit T F := by
    rcases fit with f | f
    · exact ⟨_, .inl rfl, f⟩
    · exact ⟨_, .inr rfl, f⟩
  have L := lay_of inj tri
  have DF := darts_of dF
  obtain ⟨R, h1, f1, f2⟩ := hull_ex h
  have small : ∀ j < n, ∀ l < 7, vb (typ P j) l < 2 ^ 26 := fun j hj => (lib j hj).1
  obtain ⟨op, can⟩ := pairs_of (bt_lt _ _ 4560) DF (labs_of small f1) h1
  have key := cut_real h07 hY A ok hT DF L lib f1 op
  rw [chg_zero DF can] at key
  have an := angle_le C.m _ C.T.d (dA D) rfl
  have f2 : (th : ℝ) + 6283186 * weights C.T.d (dA D) 21 ≤ 1000000 * sv (dV D) := by exact_mod_cast f2
  unfold ThOK at hth
  linarith

/-! ### Loops -/
theorem allN_ex {f : ℕ → Bool} : ∀ {m k : ℕ}, allN f m k = true → ∀ j, k ≤ j → j < k + m → f j = true
  | 0, k, _, j, h1, h2 => by omega
  | m + 1, k, h, j, h1, h2 => by
    obtain ⟨a, b⟩ := and2_iff.mp h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact a
    · exact allN_ex (k := k + 1) b j h1 (by omega)
theorem allL_ex {f : ℕ → ℕ → Bool} : ∀ {l : List ℕ} {i : ℕ}, allL f l i = true → ∀ k ∈ l, ∃ j, f j k = true
  | [], _, _, k, hk => by simp at hk
  | a :: l, i, h, k, hk => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨i, h1⟩
    · exact allL_ex (i := i + 1) h2 k hk

/-- the hulls of a list -/
theorem hulls_none (h07 : Known) {C : Dat} (ok : C.OK) {P n th : ℕ} (lib : LibOK C P n) (hth : ThOK C th) {HH DD i : ℕ} {l : List ℕ}
    (h : allL (hullAt1 P n C.T.d th HH DD) l i = true) : ∀ k ∈ l, darts 38 (block 912 HH k) 0 = true → ∀ Y, minimizes Y → ∀ A : Faceted Y,
      ¬ (Fit A.atlas (block 912 HH k) ∨ Fit (flip A.atlas) (block 912 HH k)) := by
  intro k hk d Y hY A
  obtain ⟨j, e⟩ := allL_ex h k hk
  unfold hullAt1 at e
  rw [frc, frc] at e
  exact hull_sound h07 ok lib hth e d hY A
end T21.HC1
#print axioms T21.HC1.hull_sound
#print axioms T21.HC1.hulls_none
