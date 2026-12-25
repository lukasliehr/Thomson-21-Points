import T21.HullCertNine
import T21.GenNineUse
import T21.FaceOuter

/-! # Nine labels: any number of tables

`TabOK C P dl th n DT h0` collects the checks of one table: `C` is the certificate (weights, series, vectors), `P` the table with `n` entries, `dl` the
differences of the weights of the labels, `th` the threshold, `DT` the colours of the labels, `h0` the common part of the bounds. All of them are parameters, so
every group of classes can have its own table with its own colours. `TabOK.none` is the statement that the search uses: the test of the table excludes hulls of
minimizers. Several tests can be used in one search (`None9.or`, `None9.pick`). There is no condition on the degrees of the hull. -/
noncomputable section
namespace T21.HC1
open T21.Cls T21.Face T21.Face.K

/-- the checks of a certificate `⟨p, m, H, b, T⟩`, all by the kernel -/
theorem Dat.ok_of {p : Pr} {m : ℕ} {H : List ℕ} {b : ℕ} {T : Tab} {X Y : ℤ} {c0 c1 c2 c3 : List ℤ} (len : Nat.ble H.length 35 = true)
    (lam : Nat.ble m p.lam = true) (sS : chkS p (K.sum H) H rowS (vS b) = true) (sL : chkL p (K.sum H) H rowL (vL b) = true)
    (ou : outOK X Y p H c0 c1 c2 c3 = true) (ve : vecs T.X b [0, 1, 2, 3] = true) : Dat.OK ⟨p, m, H, b, T⟩ where
  len := Nat.le_of_ble_eq_true len
  side := ⟨(Nat.le_of_ble_eq_true len).trans (by norm_num), sS, sL⟩
  out := outer_of ou
  lam := Nat.le_of_ble_eq_true lam
  vb := (vecs_sound ve).1
  vx := fun c hc o ho => (vecs_sound ve).2.1 c (by simp; omega) o (by simp; omega)
  edge := fun c hc o ho => (vecs_sound ve).2.2 c (by simp; omega) o (by simp; omega)

/-! Joining the checks of the parts `a ≤ i < b`: `upto_step (upto_step upto_zero h0) h1 ...` -/
theorem upto_zero {Q : ℕ → Prop} : ∀ i < 0, Q i := fun _ h => absurd h (Nat.not_lt_zero _)
theorem upto_step {Q : ℕ → Prop} {a n : ℕ} (h : ∀ i < a, Q i) (k : ∀ i, a ≤ i → i < a + n → Q i) : ∀ i < a + n, Q i := fun i hi =>
  (Nat.lt_or_ge i a).elim (h i) fun l => k i l hi
end T21.HC1

namespace T21.HC9
open Finset T21.Hull27 CaseGeometry T21.Gen
open T21.Cls (wt)
open T21.HC1 (Dat)

/-- **All checks of one table with nine labels** -/
structure TabOK (C : Dat) (P dl th n DT h0 : ℕ) : Prop where
  ok : C.OK
  num : n ≤ 16384
  small : ∀ r ≤ 8, ww dl r < 798915
  wts : ∀ r ≤ 8, wt C.T.d (16 * r) = ww dl r
  thr : 2 ^ 26 * 791283245 + 64 * 6283186 * (21 * C.m) + 21000000 * Face.K.sum C.H ≤ 64 * (th + 38000000 * h0) + 441000000 * C.H.getD 0 0
  ent : ∀ i < n, Ent C DT h0 (entry P i)

/-- **A hull that passes the test of a table is not the hull of a minimizer, and neither is its mirror image.** -/
theorem TabOK.none {C : Dat} {P dl th n DT h0 : ℕ} (t : TabOK C P dl th n DT h0) (h07 : Known) : None9 (hull9n P dl th n) := by
  intro Y hY A _ F D h g
  have key {T : Atlas} (hT : T = A.atlas ∨ T = flip A.atlas) := nine_none h07 hY A t.ok t.num t.small t.ent t.wts (thr_of t.thr) h g hT
  exact ⟨key (.inl rfl), key (.inr rfl)⟩

end T21.HC9

namespace T21.Gen
open CaseGeometry
/-- one hull -/
theorem None9.noHull {H : ℕ → ℕ → Bool} (no : None9 H) {F D : ℕ} (h : H F D = true) (g : darts 38 F 0 = true) : NoHull F := fun Y hY A d f =>
  f.elim (no Y hY A d F D h g).1 (no Y hY A d F D h g).2

/-- two tests with the same data -/
theorem None9.or {H1 H2 : ℕ → ℕ → Bool} (h1 : None9 H1) (h2 : None9 H2) : None9 fun F D => Bool.rec (motive := fun _ => Bool) (H2 F D) true (H1 F D) := by
  intro Y hY A d F D h g
  replace h : Bool.rec (motive := fun _ => Bool) (H2 F D) true (H1 F D) = true := h
  cases e : H1 F D
  · rw [e] at h; exact h2 Y hY A d F D h g
  · exact h1 Y hY A d F D e g

/-- Two tables in one search: the bit `k` of the data tells which one is meant. The labels fill the bits `24 v + 6 .. 24 v + 9` of `D` only for `v < 21`, so that
`k = 510` (`v = 21`) and `k = 511` are free and can choose between four tables; the position of a type in `D` belongs to the chosen table. -/
def pick (k : ℕ) (H1 H2 : ℕ → ℕ → Bool) (F D : ℕ) : Bool := Bool.rec (motive := fun _ => Bool) (H1 F D) (H2 F D) (Nat.testBit D k)
theorem None9.pick {H1 H2 : ℕ → ℕ → Bool} (h1 : None9 H1) (h2 : None9 H2) (k : ℕ) : None9 (pick k H1 H2) := by
  intro Y hY A d F D h g
  unfold Gen.pick at h
  cases e : Nat.testBit D k <;> rw [e] at h
  · exact h1 Y hY A d F D h g
  · exact h2 Y hY A d F D h g
end T21.Gen
#print axioms T21.HC1.Dat.ok_of
#print axioms T21.HC9.TabOK.none
#print axioms T21.Gen.None9.pick
