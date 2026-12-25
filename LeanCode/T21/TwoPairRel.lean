import T21.TwoPair
import T21.TwoTableMain
import T21.TwoRadial
import T21.TwoMarks

/-! The packed polynomials of `TwoPair.lean` have the values of the same formulas over the reals. -/
noncomputable section
namespace T21.Two
open Finset Zonal

section
variable {X : ℤ} {a b : PK} {F G : ℝ → ℝ}
theorem Rel.add' (h : Rel X a F) (g : Rel X b G) :
    Rel X ((pk X).add a b) fun x => (at' x).add (F x) (G x) := h.add g
theorem Rel.mul' (h : Rel X a F) (g : Rel X b G) :
    Rel X ((pk X).mul a b) fun x => (at' x).mul (F x) (G x) := h.mul g
theorem Rel.smul' (c : ℤ) (h : Rel X a F) :
    Rel X ((pk X).smul c a) fun x => (at' x).smul c (F x) := h.smul c
theorem Rel.of' (X : ℤ) (p : Poly) : Rel X ((pk X).of p) fun x => (at' x).of p := Rel.of X p
end

macro "rel" : tactic => `(tactic| repeat first
  | exact Rel.of' _ _ | assumption | refine Rel.add' ?_ ?_ | refine Rel.mul' ?_ ?_ | refine Rel.smul' _ ?_)

/-- Componentwise relation. -/
structure QRel (X : ℤ) (q : Quad PK) (F : ℝ → Quad ℝ) : Prop where
  h0 : Rel X q.a0 fun x => (F x).a0
  h1 : Rel X q.a1 fun x => (F x).a1
  h2 : Rel X q.a2 fun x => (F x).a2
  h3 : Rel X q.a3 fun x => (F x).a3

theorem zO_rel (X S : ℤ) (H0 H1 H2 H3 : Poly) (c C0 E1 E2 E3 : ℤ) :
    QRel X (zO (pk X) S H0 H1 H2 H3 c C0 E1 E2 E3) fun x => zO (at' x) S H0 H1 H2 H3 c C0 E1 E2 E3 := by
  constructor <;> simp only [zO] <;> rel

theorem qadd_rel {X : ℤ} {p q : Quad PK} {F G : ℝ → Quad ℝ} (hp : QRel X p F) (hq : QRel X q G)
    (i j : ℤ) {k : PK} {K : ℝ → ℝ} (hk : Rel X k K) :
    QRel X (qadd (pk X) p q i j k) fun x => qadd (at' x) (F x) (G x) i j (K x) := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  obtain ⟨q0, q1, q2, q3⟩ := hq
  constructor <;> simp only [qadd] <;> rel

theorem costRow_rel {X : ℤ} (r : PairRow) (g : GramRow) {xa xb : PK} {A B : ℝ → ℝ} (hA : Rel X xa A)
    (hB : Rel X xb B) : Rel X (costRow (pk X) r g xa xb) fun x => costRow (at' x) r g (A x) (B x) := by
  simp only [costRow]; rel

theorem costO_rel {X : ℤ} (rs : List PairRow) (gs : List GramRow) {xa xb : PK} {A B : ℝ → ℝ}
    (hA : Rel X xa A) (hB : Rel X xb B) :
    Rel X (costO (pk X) xa xb rs gs) fun x => costO (at' x) (A x) (B x) rs gs := by
  induction rs generalizing gs with
  | nil => simp only [costO]; rel
  | cons r rs ih =>
    cases gs with
    | nil => simp only [costO]; rel
    | cons g gs =>
      have := costRow_rel r g hA hB
      have := ih gs
      simp only [costO]; rel

theorem kapO_rel {X : ℤ} (k : List ℤ) {xa xb : PK} {A B : ℝ → ℝ}
    (hA : Rel X xa A) (hB : Rel X xb B) :
    Rel X (kapO (pk X) xa xb k) fun x => kapO (at' x) (A x) (B x) k := by
  simp only [kapO]; rel

theorem scalO_rel (X : ℤ) (D : PairData) (g : List GramRow) :
    Rel X (scalO (pk X) D g) fun x => scalO (at' x) D g := by
  have hA := Rel.of' X [-D.a, D.Dt]
  have hB := Rel.of' X [D.b, -D.Dt]
  have := costO_rel D.rows g hA hB
  have := kapO_rel D.kap hA hB
  simp only [scalO]; rel

/-- The polynomials read from the packed numbers of a layer. -/
def shiftPoly (G : Grid) (f : PairRow → ℤ) (rad : List Poly) (D : PairData) : Poly :=
  (read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map f) rad)).1

theorem read_sound {X H : ℤ} (hX : X = 2 * H) {n : ℕ} {a : PK} {F : ℝ → ℝ} (h : Rel X a F)
    (k : (read X H n a).2 = true) (x : ℝ) : ev (read X H n a).1 x = F x := by
  simp only [read, Bool.and_eq_true] at k ⊢
  exact h.unp hX k.1 n k.2 x

theorem shift_ev {G : Grid} (hX : G.X = 2 * G.H) (f : PairRow → ℤ) {D : PairData} (hD : D.rows.length = 15)
    (k : ℕ) (hk : k ≤ 3) (h : (read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map f) (rads k))).2 = true) (r : ℝ) :
    ev (shiftPoly G f (rads k) D) r = 4398046511104 *
      ∑ l ∈ Icc 1 15, ((D.rows.map f).getD (l - 1) 0 : ℝ) * Zonal.D l k (1 - r ^ 2 / 2) := by
  rw [shiftPoly, read_sound hX (Rel.lin G.X _ _) h, lin_rad k hk _ (by simp [hD]), serD]
  congr 1
  rw [List.length_cons, List.length_map, hD, sum_range_succ']
  have : Icc 1 15 = (range 15).image (· + 1) := by decide
  rw [this, sum_image (by intro a _ b _ h; simpa using h)]
  simp

/-- The layer over the reals. -/
def layerR (G : Grid) (D : PairData) (m : ℕ) (r : ℝ) : Quad ℝ :=
  qadd (at' r)
    (zO (at' r) D.S (shiftPoly G PairRow.a0 rad0 D) (shiftPoly G PairRow.a1 rad1 D)
      (shiftPoly G PairRow.a2 rad2 D) (shiftPoly G PairRow.a3 rad3 D) D.cA (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m))
    (zO (at' r) D.S (shiftPoly G PairRow.b0 rad0 D) (shiftPoly G PairRow.b1 rad1 D)
      (shiftPoly G PairRow.b2 rad2 D) (shiftPoly G PairRow.b3 rad3 D) D.cB (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)))
    (4 - m) m ((at' r).of [0, 0, 0, 16 * 4398046511104 * (3 * D.Dt ^ 3) * D.kap.getD m 0])

/-- What the reading of the shift polynomials needs. -/
def readsOk (G : Grid) (D : PairData) : Prop :=
  G.X = 2 * G.H ∧ (∀ p ∈ [(PairRow.a0, 0), (PairRow.a1, 1), (PairRow.a2, 2), (PairRow.a3, 3), (PairRow.b0, 0), (PairRow.b1, 1),
    (PairRow.b2, 2), (PairRow.b3, 3)], (read G.X G.H 43 (linO (pk G.X) (0 :: D.rows.map p.1) (rads p.2))).2 = true)

/-- Meaning of the test of one layer. -/
theorem pairFree_sound {G : Grid} {D : PairData} {m : ℕ} (h : pairFree G D m = true) : readsOk G D ∧
    ∀ r s : ℝ, (G.a1 : ℝ) ≤ G.d * r → G.d * r < G.e → (G.a2 : ℝ) ≤ G.d * s → G.d * s < G.e →
    0 ≤ s ^ 3 * ((layerR G D m r).a0 + (layerR G D m r).a1 * s ^ 2 + (layerR G D m r).a2 * s ^ 4 + (layerR G D m r).a3 * s ^ 6) +
      r ^ 3 * ((layerR G D m s).a0 + (layerR G D m s).a1 * r ^ 2 + (layerR G D m s).a2 * r ^ 4 + (layerR G D m s).a3 * r ^ 6) := by
  simp only [pairFree, layer, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hX, ⟨⟨⟨o0, o1, o2, o3, o4, o5, o6, o7⟩, q0⟩, q1, q2, q3⟩, T⟩ := h
  refine ⟨⟨hX, ?_⟩, fun r s r0 r1 s0 s1 => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact o0
    · exact o1
    · exact o2
    · exact o3
    · exact o4
    · exact o5
    · exact o6
    · exact o7
  · have R : QRel G.X _ (layerR G D m) := qadd_rel (zO_rel G.X D.S (shiftPoly G PairRow.a0 rad0 D) (shiftPoly G PairRow.a1 rad1 D)
      (shiftPoly G PairRow.a2 rad2 D) (shiftPoly G PairRow.a3 rad3 D) D.cA (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m))
      (zO_rel G.X D.S (shiftPoly G PairRow.b0 rad0 D) (shiftPoly G PairRow.b1 rad1 D)
      (shiftPoly G PairRow.b2 rad2 D) (shiftPoly G PairRow.b3 rad3 D) D.cB (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)))
      (4 - m) m (Rel.of' G.X [0, 0, 0, 16 * 4398046511104 * (3 * D.Dt ^ 3) * D.kap.getD m 0])
    have t := tableOk_sound (A := ![_, _, _, _]) T r0 r1 s0 s1
    have v0 := read_sound hX R.h0 q0
    have v1 := read_sound hX R.h1 q1
    have v2 := read_sound hX R.h2 q2
    have v3 := read_sound hX R.h3 q3
    simp only [shiftPoly] at v0 v1 v2 v3
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, v0, v1, v2, v3] at t
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at t
    have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [e3] at t
    refine le_of_le_of_eq t ?_
    ring
end T21.Two
