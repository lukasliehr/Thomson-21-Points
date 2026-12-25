import T21.HullCertGeo

/-! # The inequality of one hull for a hull code

The darts of the code `F` are numbered `y < 114`: from the corner `y` to the next corner `nx y` of the same face. The side opposite to the corner `x` is the
dart `nx x`. -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Gen
open T21.Cls hiding byt lab1
open T21.Face.K (Fa Pr lane)
open scoped Classical

/-- the next corner of the same face -/
def nx (y : ℕ) : ℕ := 3 * (y / 3) + (y % 3 + 1) % 3
theorem nx_lt {y : ℕ} (h : y < 114) : nx y < 114 := by unfold nx; omega
theorem nx3 (y : ℕ) : nx (nx (nx y)) = y := by unfold nx; omega
theorem nx_inj {x y : ℕ} (h : nx x = nx y) : x = y := by rw [← nx3 x, h, nx3]
theorem nx_0 (i : ℕ) : nx (3 * i) = 3 * i + 1 := by unfold nx; omega
theorem nx_1 (i : ℕ) : nx (3 * i + 1) = 3 * i + 2 := by unfold nx; omega
theorem nx_2 (i : ℕ) : nx (3 * i + 2) = 3 * i := by unfold nx; omega

/-! ### The darts of a code are different -/
theorem testBit_and_one {M k : ℕ} (h : Nat.land (Nat.shiftRight M k) 1 = 0) : M.testBit k = false := by
  have : (M >>> k) &&& 1 = 0 := h
  rw [Nat.and_one_is_mod] at this
  rw [Nat.testBit, Nat.one_and_eq_mod_two, this]; rfl
theorem add_bit {M k : ℕ} (h : M.testBit k = false) (j : ℕ) : (M + 2 ^ k).testBit j = (M.testBit j || decide (j = k)) := by
  obtain ⟨r, e⟩ : ∃ r, M / 2 ^ k = 2 * r := by
    have : M / 2 ^ k % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      have := of_decide_eq_false h; omega
    exact ⟨M / 2 ^ k / 2, by omega⟩
  have lt : M % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have a : M = 2 ^ k * (2 * r) + M % 2 ^ k := by rw [← e]; exact (Nat.div_add_mod M (2 ^ k)).symm
  have b : M + 2 ^ k = 2 ^ k * (2 * r + 1) + M % 2 ^ k := by linarith
  rw [b]
  conv_rhs => rw [a]
  rw [Nat.testBit_two_pow_mul_add _ lt, Nat.testBit_two_pow_mul_add _ lt]
  by_cases hj : j < k
  · simp [hj, hj.ne]
  · rw [if_neg hj, if_neg hj]
    rcases Nat.eq_zero_or_pos (j - k) with h0 | h0
    · rw [show j = k by omega]; simp [Nat.testBit_zero]
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hs, Nat.testBit_succ, Nat.testBit_succ, show (2 * r + 1) / 2 = r by omega, show 2 * r / 2 = r by omega]
      simp [show j ≠ k by omega]

/-- number of a dart -/
def dk (a b : ℕ) : ℕ := 4 * a + b / 8
theorem dart1_sound {a b M : ℕ} {k : ℕ → Bool} (h : dart1 a b k M = true) : M.testBit (dk a b) = false ∧ k (M + 2 ^ dk a b) = true := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  have e : Nat.add (Nat.mul 4 a) (Nat.shiftRight b 3) = dk a b := by
    show 4 * a + b >>> 3 = _; rw [Nat.shiftRight_eq_div_pow]; rfl
  have h1 := testBit_and_one (Nat.eq_of_beq_eq_true h1)
  rw [e] at h1
  refine ⟨h1, ?_⟩
  have h2 : k (M + 1 <<< (Nat.add (Nat.mul 4 a) (Nat.shiftRight b 3))) = true := h2
  rwa [e, Nat.one_shiftLeft] at h2

theorem darts_sound : ∀ {n F M : ℕ}, darts n F M = true → (∀ y < 3 * n, M.testBit (dk (byt F y) (byt F (nx y))) = false) ∧
    ∀ y < 3 * n, ∀ y' < 3 * n, dk (byt F y) (byt F (nx y)) = dk (byt F y') (byt F (nx y')) → y = y'
  | 0, _, _, _ => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | n + 1, F, M, h => by
    obtain ⟨-, h⟩ := and_iff.mp h
    obtain ⟨-, h⟩ := and_iff.mp h
    obtain ⟨-, h⟩ := and_iff.mp h
    have b0 : Nat.land F 255 = byt F 0 := by rw [land255]; simp [byt]
    have b1 : Nat.land (Nat.shiftRight F 8) 255 = byt F 1 := by rw [show Nat.shiftRight F 8 = Nat.shiftRight F (8 * 1) from rfl, by_eq]
    have b2 : Nat.land (Nat.shiftRight F 16) 255 = byt F 2 := by rw [show Nat.shiftRight F 16 = Nat.shiftRight F (8 * 2) from rfl, by_eq]
    obtain ⟨n0, h⟩ := dart1_sound h
    obtain ⟨n1, h⟩ := dart1_sound h
    obtain ⟨n2, h⟩ := dart1_sound h
    rw [b0, b1] at n0; rw [b0, b1, b2] at n1; rw [b0, b1, b2] at n2 h
    have h : darts n (Nat.shiftRight F (8 * 3)) (M + 2 ^ dk (byt F 0) (byt F 1) + 2 ^ dk (byt F 1) (byt F 2) + 2 ^ dk (byt F 2) (byt F 0)) = true := h
    obtain ⟨g1, g2⟩ := darts_sound h
    have sh (y : ℕ) : byt (Nat.shiftRight F (8 * 3)) y = byt F (y + 3) := by rw [shr, byt_div, Nat.add_comm]
    have nn (y : ℕ) : nx (y + 3) = nx y + 3 := by unfold nx; omega
    simp only [sh] at g1 g2
    have x0 : nx 0 = 1 := rfl
    have x1 : nx 1 = 2 := rfl
    have x2 : nx 2 = 0 := rfl
    rw [add_bit n0, Bool.or_eq_false_iff] at n1
    rw [add_bit (by rw [add_bit n0, Bool.or_eq_false_iff]; exact n1), add_bit n0, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at n2
    have g1' (y : ℕ) (hy : y < 3 * n) := g1 y hy
    have full (j : ℕ) : (M + 2 ^ dk (byt F 0) (byt F 1) + 2 ^ dk (byt F 1) (byt F 2) + 2 ^ dk (byt F 2) (byt F 0)).testBit j =
        (((M.testBit j || decide (j = dk (byt F 0) (byt F 1))) || decide (j = dk (byt F 1) (byt F 2))) || decide (j = dk (byt F 2) (byt F 0))) := by
      rw [add_bit (by rw [add_bit (by rw [add_bit n0, Bool.or_eq_false_iff]; exact n1), add_bit n0, Bool.or_eq_false_iff, Bool.or_eq_false_iff]; exact n2),
        add_bit (by rw [add_bit n0, Bool.or_eq_false_iff]; exact n1), add_bit n0]
    simp only [full, Bool.or_eq_false_iff, decide_eq_false_iff_not] at g1'
    simp only [decide_eq_false_iff_not] at n1 n2
    have big (y : ℕ) (hy : y < 3 * (n + 1)) : y = 0 ∨ y = 1 ∨ y = 2 ∨ ∃ z < 3 * n, y = z + 3 := by
      rcases Nat.lt_or_ge y 3 with h | h
      · omega
      · exact .inr (.inr (.inr ⟨y - 3, by omega, by omega⟩))
    constructor
    · intro y hy
      rcases big y hy with rfl | rfl | rfl | ⟨z, hz, rfl⟩
      · exact n0
      · exact n1.1
      · exact n2.1.1
      · rw [nn]; exact (g1' z hz).1.1.1
    · intro y hy y' hy' e
      rcases big y hy with rfl | rfl | rfl | ⟨z, hz, rfl⟩ <;> rcases big y' hy' with rfl | rfl | rfl | ⟨z', hz', rfl⟩ <;> try simp only [x0, x1, x2, nn] at e
      · rfl
      · exact absurd e.symm n1.2
      · exact absurd e.symm n2.1.2
      · exact absurd e.symm (g1' z' hz').1.1.2
      · exact absurd e n1.2
      · rfl
      · exact absurd e.symm n2.2
      · exact absurd e.symm (g1' z' hz').1.2
      · exact absurd e n2.1.2
      · exact absurd e n2.2
      · rfl
      · exact absurd e.symm (g1' z' hz').2
      · exact absurd e (g1' z hz).1.1.2
      · exact absurd e (g1' z hz).1.2
      · exact absurd e (g1' z hz).2
      · have := g2 z hz z' hz' e; omega

/-- the darts of the code are different, and the labels are in `1 .. 21` -/
def Darts (F : ℕ) : Prop := (∀ y < 114, 1 ≤ fv F y ∧ fv F y ≤ 21 ∧ byt F y = 8 * fv F y) ∧
  ∀ y < 114, ∀ y' < 114, fv F y = fv F y' → fv F (nx y) = fv F (nx y') → y = y'
theorem darts_of {F : ℕ} (h : darts 38 F 0 = true) : Darts F := by
  have l := darts_labs h
  have k (y : ℕ) (hy : y < 114) : 1 ≤ fv F y ∧ fv F y ≤ 21 ∧ byt F y = 8 * fv F y := by
    obtain ⟨a, h1, h2, h3⟩ := l y hy
    have : fv F y = a := by unfold fv; omega
    rw [this]; exact ⟨h1, h2, h3⟩
  refine ⟨k, fun y hy y' hy' e1 e2 => (darts_sound h).2 y hy y' hy' ?_⟩
  rw [(k y hy).2.2, (k y' hy').2.2, (k _ (nx_lt hy)).2.2, (k _ (nx_lt hy')).2.2, e1, e2]

/-! ### The code and the triangulation -/
section fit
variable {T : Atlas} {F : ℕ} {φ : ℕ → Label}

/-- what `Gen.Fit` says about the darts -/
structure Lay (T : Atlas) (F : ℕ) (φ : ℕ → Label) : Prop where
  inj : ∀ x y, 1 ≤ x → x ≤ 21 → 1 ≤ y → y ≤ 21 → φ x = φ y → x = y
  tri : ∀ y < 114, T.Tri (φ (fv F y)) (φ (fv F (nx y))) (φ (fv F (nx (nx y))))
theorem lay_of (inj : ∀ x y, 1 ≤ x → x ≤ 21 → 1 ≤ y → y ≤ 21 → φ x = φ y → x = y)
    (h : ∀ i < 38, T.Tri (φ (fv F (3 * i))) (φ (fv F (3 * i + 1))) (φ (fv F (3 * i + 2)))) : Lay T F φ := by
  refine ⟨inj, fun y hy => ?_⟩
  have t := h (y / 3) (by omega)
  have : y = 3 * (y / 3) ∨ y = 3 * (y / 3) + 1 ∨ y = 3 * (y / 3) + 2 := by omega
  generalize y / 3 = i at *
  rcases this with rfl | rfl | rfl
  · rw [nx_0, nx_1]; exact t
  · rw [nx_1, nx_2]; exact t.rot
  · rw [nx_2, nx_0]; exact t.rot.rot

variable (L : Lay T F φ) (D : Darts F)
/-- the dart `y` of the code in the triangulation -/
def dt (y : Fin 114) : Ends T := ⟨(φ (fv F y), φ (fv F (nx y))), (L.tri y y.2).a.edge⟩
include D in
theorem dt_inj : Function.Injective (dt L) := by
  intro y y' h
  have h := Subtype.ext_iff.mp h
  have e1 : φ (fv F y) = φ (fv F y') := congrArg Prod.fst h
  have e2 : φ (fv F (nx y)) = φ (fv F (nx y')) := congrArg Prod.snd h
  have a := D.1 y y.2; have a' := D.1 y' y'.2
  have b := D.1 _ (nx_lt y.2); have b' := D.1 _ (nx_lt y'.2)
  exact Fin.ext (D.2 y y.2 y' y'.2 (L.inj _ _ a.1 a.2.1 a'.1 a'.2.1 e1) (L.inj _ _ b.1 b.2.1 b'.1 b'.2.1 e2))
include D in
theorem dt_surj (cnt : Fintype.card (Ends T) = 114) : Function.Surjective (dt L) :=
  ((Fintype.bijective_iff_injective_and_card (dt L)).mpr ⟨dt_inj L D, by rw [cnt, Fintype.card_fin]⟩).2

include L D in
/-- The other side of an edge is a dart of the code too, and its third vertex is the one behind the edge. -/
theorem partner (r : T.Regular) (cnt : Fintype.card (Ends T) = 114) {y : ℕ} (hy : y < 114) :
    ∃ y' < 114, fv F y' = fv F (nx y) ∧ fv F (nx y') = fv F y ∧ T.turn (φ (fv F (nx y))) (φ (fv F y)) = φ (fv F (nx (nx y'))) := by
  obtain ⟨y', e⟩ := dt_surj L D cnt ⟨(φ (fv F (nx y)), φ (fv F y)), r.rev (L.tri y hy).a.edge⟩
  have h := Subtype.ext_iff.mp e
  have e1 : φ (fv F y') = φ (fv F (nx y)) := congrArg Prod.fst h
  have e2 : φ (fv F (nx y')) = φ (fv F y) := congrArg Prod.snd h
  have a := D.1 y hy; have a' := D.1 y' y'.2
  have b := D.1 _ (nx_lt hy); have b' := D.1 _ (nx_lt y'.2)
  refine ⟨y', y'.2, L.inj _ _ a'.1 a'.2.1 b.1 b.2.1 e1, L.inj _ _ b'.1 b'.2.1 a.1 a.2.1 e2, ?_⟩
  rw [← e1, ← e2]; exact (L.tri y' y'.2).a.next

/-- the face `i` -/
def fc (F : ℕ) (φ : ℕ → Label) (i : ℕ) : Finset Label := {φ (fv F (3 * i)), φ (fv F (3 * i + 1)), φ (fv F (3 * i + 2))}
theorem fc_dt (y : Fin 114) : T.tile (dt L y) = fc F φ (y / 3) := by
  have t := (L.tri y y.2).a.next
  show ({φ (fv F y), φ (fv F (nx y)), T.turn (φ (fv F y)) (φ (fv F (nx y)))} : Finset Label) = _
  rw [t, fc]
  have : (y : ℕ) = 3 * (y / 3) ∨ (y : ℕ) = 3 * (y / 3) + 1 ∨ (y : ℕ) = 3 * (y / 3) + 2 := by omega
  generalize (y : ℕ) / 3 = i at *
  rcases this with h | h | h <;> rw [h]
  · rw [nx_0, nx_1]
  · rw [nx_1, nx_2]; exact set_zxy ..
  · rw [nx_2, nx_0]; exact set_yzx ..

include L D in
theorem surface_eq (cnt : Fintype.card (Ends T) = 114) : T.surface = (range 38).image (fc F φ) := by
  ext t; constructor
  · intro h
    obtain ⟨e, -, rfl⟩ := mem_image.mp h
    obtain ⟨y, rfl⟩ := dt_surj L D cnt e
    rw [fc_dt]; exact mem_image_of_mem _ (mem_range.mpr (by omega))
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have hi := mem_range.mp hi
    have := fc_dt L ⟨3 * i, by omega⟩
    rw [show ((⟨3 * i, by omega⟩ : Fin 114) : ℕ) / 3 = i by show 3 * i / 3 = i; omega] at this
    rw [← this]; exact mem_image_of_mem _ (mem_univ _)
include L D in
theorem fc_inj (r : T.Regular) (pure : T.Pure) (cnt : Fintype.card (Ends T) = 114) : Set.InjOn (fc F φ) (range 38) := by
  have c := Atlas.Regular.face_count r pure
  rw [cnt, Fintype.card_coe, surface_eq L D cnt] at c
  exact card_image_iff.mp (by rw [card_range]; omega)
end fit

variable {C : Dat} {Y : Config} {T : Atlas} {F : ℕ}
/-- is the side of the code opposite to the corner `x` long? -/
def lg (Y : Config) (F : ℕ) (φ : ℕ → Label) (x : ℕ) : Bool := long Y (φ (fv F (nx x))) (φ (fv F (nx (nx x))))

/-- number of the corner `x` with the colour `o` behind the opposite side; `cl` and `la` are the colours and the labels of the vertices of the code -/
def qn (F : ℕ) (cl la : ℕ → ℕ) (o : ℕ) (x : ℕ) : ℕ := cl (fv F x) + 4 * o + 16 * la (fv F x)

/-- **The inequality of one hull.** The colours and labels are given on the vertices `1 .. 21` of the code, `o x` is the colour behind the side opposite to
the corner `x`, and `val i` is a lower bound for the face `i`. -/
theorem fit_bound (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (ok : C.OK) (hT : T = A.atlas ∨ T = flip A.atlas) (D : Darts F) (fit : Fit T F)
    (cl la o : ℕ → ℕ) (small : ∀ v, cl v < 4)
    (op : ∀ x < 114, ∀ x' < 114, fv F (nx x) = fv F (nx (nx x')) → fv F (nx (nx x)) = fv F (nx x') → o x = cl (fv F x')) :
    ∃ φ : ℕ → Label, ∀ val : ℕ → ℝ,
      (∀ i < 38, ∃ v, Good C (qn F cl la (o (3 * i)) (3 * i)) (qn F cl la (o (3 * i + 1)) (3 * i + 1)) (qn F cl la (o (3 * i + 2)) (3 * i + 2)) v ∧
        val i ≤ (v (lg Y F φ (3 * i)) (lg Y F φ (3 * i + 1)) (lg Y F φ (3 * i + 2)) : ℕ) / 2 ^ 20 - 12) →
      Face.e0 C.H + ∑ i ∈ range 38, val i - 2 * Real.pi * ∑ v ∈ range 21, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la (v + 1)) / 2 ^ 20) ≤ 2 * energy Y := by
  obtain ⟨φ, inj, tri⟩ := fit
  have L := lay_of inj tri
  refine ⟨φ, fun val hv => ?_⟩
  -- the labels as functions on the points
  have card : ((Finset.Icc 1 21).image φ) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn fun x hx y hy e => by
      have hx := Finset.mem_Icc.mp hx; have hy := Finset.mem_Icc.mp hy
      exact inj x y hx.1 hx.2 hy.1 hy.2 e]
    simp
  have ex (p : Label) : ∃ v, 1 ≤ v ∧ v ≤ 21 ∧ φ v = p := by
    have := mem_univ p; rw [← card] at this
    obtain ⟨v, h, e⟩ := mem_image.mp this
    exact ⟨v, (Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2, e⟩
  choose ψ p1 p2 p3 using ex
  have back (v : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 21) : ψ (φ v) = v := inj _ _ (p1 _) (p2 _) h1 h2 (p3 _)
  have bk (y : ℕ) (hy : y < 114) : ψ (φ (fv F y)) = fv F y := back _ (D.1 y hy).1 (D.1 y hy).2.1
  let f : Finset Label → ℝ := fun t => if h : ∃ i < 38, fc F φ i = t then val h.choose else 0
  -- all three positions of a face
  have face3 : ∀ y < 114, ∃ v, Good C (qn F cl la (o y) y) (qn F cl la (o (nx y)) (nx y)) (qn F cl la (o (nx (nx y))) (nx (nx y))) v ∧
      val (y / 3) ≤ (v (lg Y F φ y) (lg Y F φ (nx y)) (lg Y F φ (nx (nx y))) : ℕ) / 2 ^ 20 - 12 := by
    intro y hy
    obtain ⟨v, g, h⟩ := hv (y / 3) (by omega)
    have : y = 3 * (y / 3) ∨ y = 3 * (y / 3) + 1 ∨ y = 3 * (y / 3) + 2 := by omega
    generalize y / 3 = i at *
    rcases this with rfl | rfl | rfl
    · rw [nx_0, nx_1]; exact ⟨v, g, h⟩
    · rw [nx_1, nx_2]; exact ⟨_, g.rot, h⟩
    · rw [nx_2, nx_0]; exact ⟨_, g.rot.rot, h⟩
  have tb0 := fun (face : _) => tri_bound (C := C) (T := T) (col := fun p => cl (ψ p)) (lb := fun p => la (ψ p)) h07 hY A ok hT (fun _ => small _) f face
  -- the triangulation is regular (needed before the faces are known)
  obtain ⟨r, pure, cnt⟩ : T.Regular ∧ T.Pure ∧ Fintype.card (Ends T) = 114 := tri_facts h07 hY A hT
  have fcv (i : ℕ) (hi : i < 38) : f (fc F φ i) = val i := by
    have h : ∃ j < 38, fc F φ j = fc F φ i := ⟨i, hi, rfl⟩
    show (if h : ∃ j < 38, fc F φ j = fc F φ i then val h.choose else 0) = _
    rw [dif_pos h]; congr 1
    exact fc_inj L D r pure cnt (mem_range.mpr h.choose_spec.1) (mem_range.mpr hi) h.choose_spec.2
  have behind (y : ℕ) (hy : y < 114) : ∃ x' < 114, T.turn (φ (fv F (nx (nx y)))) (φ (fv F (nx y))) = φ (fv F x') ∧ o y = cl (fv F x') := by
    obtain ⟨y', hy', e1, e2, e3⟩ := partner L D r cnt (nx_lt hy)
    refine ⟨nx (nx y'), nx_lt (nx_lt hy'), e3, op y hy _ (nx_lt (nx_lt hy')) ?_ ?_⟩
    · rw [show nx (nx (nx (nx y'))) = nx y' from nx3 _, e2]
    · rw [nx3, e1]
  have num (y : ℕ) (hy : y < 114) : cq (fun p => cl (ψ p)) (fun p => la (ψ p)) (φ (fv F y)) (T.turn (φ (fv F (nx (nx y)))) (φ (fv F (nx y)))) = qn F cl la (o y) y := by
    obtain ⟨x', hx', e1, e2⟩ := behind y hy
    rw [e1]
    show cl (ψ (φ (fv F y))) + 4 * cl (ψ (φ (fv F x'))) + 16 * la (ψ (φ (fv F y))) = cl (fv F y) + 4 * o y + 16 * la (fv F y)
    rw [e2, bk y hy, bk x' hx']
  have key := (tb0 fun x y z t => by
    obtain ⟨y0, e⟩ := dt_surj L D cnt ⟨(x, y), t.a.edge⟩
    have h := Subtype.ext_iff.mp e
    have e1 : φ (fv F y0) = x := congrArg Prod.fst h
    have e2 : φ (fv F (nx y0)) = y := congrArg Prod.snd h
    have e3 : φ (fv F (nx (nx y0))) = z := by rw [← t.a.next, ← e1, ← e2]; exact (L.tri y0 y0.2).a.next.symm
    subst e1 e2 e3
    obtain ⟨v, g, h⟩ := face3 y0 y0.2
    have n0 := num y0 y0.2
    have n1 := num _ (nx_lt y0.2)
    have n2 := num _ (nx_lt (nx_lt y0.2))
    rw [nx3] at n1; rw [nx3, nx3] at n2
    refine ⟨v, by rw [n0, n1, n2]; exact g, ?_⟩
    have s : ({φ (fv F y0), φ (fv F (nx y0)), φ (fv F (nx (nx y0)))} : Finset Label) = fc F φ (y0 / 3) := by
      rw [← fc_dt L y0]; show _ = ({φ (fv F y0), φ (fv F (nx y0)), T.turn (φ (fv F y0)) (φ (fv F (nx y0)))} : Finset Label)
      rw [(L.tri y0 y0.2).a.next]
    rw [s, fcv _ (by omega)]
    have l1 : lg Y F φ (nx y0) = long Y (φ (fv F y0)) (φ (fv F (nx (nx y0)))) := by unfold lg; rw [nx3, long_symm]
    have l2 : lg Y F φ (nx (nx y0)) = long Y (φ (fv F y0)) (φ (fv F (nx y0))) := by unfold lg; rw [nx3]
    rw [← l1, ← l2]; exact h).2.2.2
  rw [surface_eq L D cnt, sum_image (fc_inj L D r pure cnt), sum_congr rfl fun i hi => fcv i (mem_range.mp hi)] at key
  have w : ∑ p, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la (ψ p)) / 2 ^ 20) = ∑ v ∈ range 21, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la (v + 1)) / 2 ^ 20) := by
    refine sum_nbij' (fun p => ψ p - 1) (fun v => φ (v + 1)) (fun p _ => mem_range.mpr ?_) (fun _ _ => mem_univ _) (fun p _ => ?_) (fun v hv => ?_) (fun p _ => ?_)
    · have := p1 p; have := p2 p; omega
    · show φ (ψ p - 1 + 1) = p
      rw [Nat.sub_add_cancel (p1 p), p3]
    · show ψ (φ (v + 1)) - 1 = v
      rw [back _ (by omega) (by have := mem_range.mp hv; omega)]; rfl
    · show _ = (C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la (ψ p - 1 + 1)) / 2 ^ 20
      rw [Nat.sub_add_cancel (p1 p)]
  rw [w] at key; exact key
end T21.HC1
