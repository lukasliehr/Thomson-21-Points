import T21.FaceRow
import T21.FaceLoop
import T21.FaceKernel6
import T21.TwoShift
import Mathlib.Analysis.Calculus.MeanValue

/-! # Tables of the Legendre polynomials and of their negatives -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K Finset

/-- `P_l` for `l < 35` and `-P_{l-35}` for `35 ≤ l < 70`. -/
def leg2 (l : ℕ) (t : ℝ) : ℝ := if l < 35 then Zonal.P l t else -Zonal.P (l - 35) t

theorem SS_pos : (0 : ℝ) < (SS : ℕ) := by
  have : 0 < SS := Nat.pow_pos (by norm_num)
  exact_mod_cast this
attribute [local irreducible] K.SS K.OO
theorem band {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by cases b <;> simp_all

theorem tpA_eq (n k : ℕ) (h : k ≤ n) : ((tpA n k : ℕ) : ℝ) = ∏ j ∈ range k, Zonal.μ n j := by
  induction k with
  | zero => simp [tpA]
  | succ k ih =>
    have e : tpA n (k+1) = tpA n k * ((n - k) * (n + k + 1)) := rfl
    rw [e, prod_range_succ, ← ih (by omega), Zonal.μ]; push_cast [Nat.cast_sub (by omega : k ≤ n)]; ring
theorem tpB_eq (k : ℕ) : ((tpB k : ℕ) : ℝ) = ∏ j ∈ range k, (2 * ((j : ℝ) + 1)) := by
  induction k with
  | zero => simp [tpB]
  | succ k ih =>
    have e : tpB (k+1) = tpB k * (2 * (k + 1)) := rfl
    rw [e, prod_range_succ, ← ih]; push_cast; ring
theorem tpK_eq (n : ℕ) (f : ℕ → Bool) : tpK n f =
    (Nat.beq (Nat.mul (Nat.div (Nat.mul SS (tpA n n)) (tpB n)) (tpB n)) (Nat.mul SS (tpA n n)) && f (Nat.add (Nat.div (Nat.mul SS (tpA n n)) (tpB n)) OO)) := by
  rw [tpK, force_eq, force_eq, force_eq, force_eq]
theorem tpK_sound {n : ℕ} {f : ℕ → Bool} (h : tpK n f = true) :
    ∃ a : ℕ, (a : ℝ) = (SS : ℕ) * Zonal.top n n + (OO : ℕ) ∧ f a = true := by
  rw [tpK_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e := congrArg (Nat.cast (R := ℝ)) (Nat.eq_of_beq_eq_true h1)
  generalize Nat.div _ _ = q at e h2
  refine ⟨_, ?_, h2⟩
  have p : (0 : ℝ) < (tpB n : ℕ) := by rw [tpB_eq]; exact prod_pos fun j _ => by positivity
  have t : Zonal.top n n = (tpA n n : ℕ) / (tpB n : ℕ) := by rw [Zonal.top, prod_div_distrib, tpA_eq n n le_rfl, tpB_eq]
  rw [Nat.mul_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_mul] at e
  rw [Nat.add_eq, Nat.cast_add, t, ← mul_div_assoc, add_left_inj, eq_div_iff p.ne']; exact e

theorem st_sound {α β m o a b : ℕ} {f : ℕ → Bool} (h : st α β m o a b f = true) :
    ∃ d : ℕ, ((d : ℝ) - o) * m = α * ((a : ℝ) - o) - β * ((b : ℝ) - o) ∧ f d = true := by
  have h : (Bool.rec false (f (Nat.div (Nat.sub (Nat.add (Nat.mul α a) (Nat.mul (Nat.add β m) o)) (Nat.add (Nat.mul α o) (Nat.mul β b))) m))
      (Nat.beq (Nat.add (Nat.mul (Nat.div (Nat.sub (Nat.add (Nat.mul α a) (Nat.mul (Nat.add β m) o)) (Nat.add (Nat.mul α o) (Nat.mul β b))) m) m)
        (Nat.add (Nat.mul α o) (Nat.mul β b))) (Nat.add (Nat.mul α a) (Nat.mul (Nat.add β m) o))) : Bool) = true := by rw [st, force_eq] at h; exact h
  have h := band h
  generalize Nat.div _ _ = d at h
  have e' := congrArg (Nat.cast (R := ℝ)) (Nat.eq_of_beq_eq_true h.1)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at e'
  exact ⟨d, by linear_combination e', h.2⟩

/-- The derivatives at `Z / 2^15` and the bound on the interval. -/
theorem lg_sound {o n Z δ lo : ℕ} (hZ : Z ≤ 32768) {f : ℕ → ℕ → Bool} {S : ℝ} (S0 : 0 < S) : ∀ (j : ℕ) (a b : ℕ) (B : ℕ), lo + j ≤ n →
    (a : ℝ) = S * Zonal.D n (lo + j) (Z / 32768) + o → (b : ℝ) = S * Zonal.D n (lo + j + 1) (Z / 32768) + o →
    (∀ t ∈ Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768), S * |Zonal.D n (lo + j + 1) t| ≤ B) →
    lg o n Z δ lo f j a b B = true →
    ∃ (a' : ℕ) (B' : ℕ), (a' : ℝ) = S * Zonal.D n lo (Z / 32768) + o ∧
      (∀ t ∈ Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768), S * |Zonal.D n (lo + 1) t| ≤ B') ∧ f a' B' = true := by
  intro j
  induction j with
  | zero => intro a b B _ ha hb hB h; exact ⟨a, B, ha, hB, h⟩
  | succ j ih =>
    intro a b B hj ha hb hB h
    rw [lg_succ] at h
    obtain ⟨d, e, h⟩ := st_sound h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at e
    have m := Zonal.μ_pos (n := n) (k := lo + j) (by omega)
    have r := Zonal.D_rec (n := n) (k := lo + j) (by omega) (Z / 32768)
    have ha' : (a : ℝ) - o = S * Zonal.D n (lo + j + 1) (Z / 32768) := by rw [ha]; ring_nf
    have hb' : (b : ℝ) - o = S * Zonal.D n (lo + j + 2) (Z / 32768) := by rw [hb]; ring_nf
    refine ih d a _ (by omega) ?_ ha ?_ h
    · have z2 : Z * Z ≤ 1073741824 := (Nat.mul_le_mul hZ hZ).trans (by norm_num)
      push_cast [Nat.cast_sub (show lo + j ≤ n by omega), Nat.cast_sub z2] at e
      rw [ha', hb'] at e
      have e2 : ((d : ℝ) - o) * Zonal.μ n (lo + j) = (S * Zonal.D n (lo + j) (Z / 32768)) * Zonal.μ n (lo + j) := by
        rw [mul_assoc, mul_comm (Zonal.D _ _ _), r]
        unfold Zonal.μ
        push_cast
        linear_combination e / 1073741824
      linear_combination mul_right_cancel₀ m.ne' e2
    · intro t ht
      have cv : Convex ℝ (Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768)) := convex_Icc _ _
      have d0 : (0 : ℝ) ≤ δ / 32768 := by positivity
      have mt := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Zonal.D n (lo + j + 1)) (f' := Zonal.D n (lo + j + 1 + 1)) (C := B / S)
        (fun x _ => (Two.D_deriv_all n (lo + j + 1) x).hasDerivWithinAt)
        (fun x hx => by rw [Real.norm_eq_abs, le_div_iff₀ S0, mul_comm]; exact hB x hx) (x := Z / 32768) (y := t) ⟨by linarith, by linarith⟩ ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at mt
      have w : |t - Z / 32768| ≤ δ / 32768 := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have mt := mt.trans (mul_le_mul_of_nonneg_left w (by positivity))
      have ab : |Zonal.D n (lo + j + 1) t| ≤ |Zonal.D n (lo + j + 1) (Z / 32768)| + B / S * (δ / 32768) := by
        have := abs_sub_abs_le_abs_sub (Zonal.D n (lo + j + 1) t) (Zonal.D n (lo + j + 1) (Z / 32768)); linarith
      have ab := mul_le_mul_of_nonneg_left ab S0.le
      have ea : S * |Zonal.D n (lo + j + 1) (Z / 32768)| ≤ ((a - o : ℕ) : ℝ) + ((o - a : ℕ) : ℝ) := by
        rw [show S * |Zonal.D n (lo + j + 1) (Z / 32768)| = |S * Zonal.D n (lo + j + 1) (Z / 32768)| by rw [abs_mul, abs_of_pos S0], ← ha']
        have h1 : (a : ℝ) - o ≤ ((a - o : ℕ) : ℝ) := sub_ge a o
        have h2 : (o : ℝ) - a ≤ ((o - a : ℕ) : ℝ) := sub_ge o a
        have h3 : (0 : ℝ) ≤ ((a - o : ℕ) : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ ((o - a : ℕ) : ℝ) := Nat.cast_nonneg _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have dv := div_ge (Nat.mul δ B) 32768
      rw [mul_add] at ab
      have : S * ((B : ℝ) / S * (δ / 32768)) = δ * B / 32768 := by field_simp [S0.ne']
      rw [this] at ab
      refine ab.trans ?_
      have k1 : ((Nat.mul δ B : ℕ) : ℝ) = δ * B := by rw [Nat.mul_eq, Nat.cast_mul]
      rw [k1] at dv
      simp only [Nat.add_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_one]
      have k3 : ((32768 : ℕ) : ℝ) = 32768 := by norm_num
      rw [k3] at dv
      linarith

/-- The whole computation. -/
theorem run_sound {n Z δ lo j : ℕ} (hZ : Z ≤ 32768) (hj : lo + j = n) {f : ℕ → ℕ → Bool}
    (h : tpK n (fun t => lg OO n Z δ lo f j t OO 0) = true) : ∃ (a B : ℕ), (a : ℝ) = (SS : ℕ) * Zonal.D n lo (Z / 32768) + (OO : ℕ) ∧
      (∀ t ∈ Set.Icc ((Z : ℝ) / 32768 - δ / 32768) (Z / 32768 + δ / 32768), (SS : ℕ) * |Zonal.D n (lo + 1) t| ≤ B) ∧ f a B = true := by
  obtain ⟨t, ht, h⟩ := tpK_sound h
  have S0 := SS_pos
  revert ht h S0
  generalize OO = o
  generalize SS = s
  intro ht h S0
  refine lg_sound hZ S0 j t o 0 hj.le ?_ ?_ ?_ h
  · rw [hj, ht, Zonal.D_eq_top]
  · rw [Zonal.D_hi (by omega), mul_zero, zero_add]
  · intro x _; rw [Zonal.D_hi (by omega), abs_zero, mul_zero, Nat.cast_zero]

theorem valOne_sound {x n p q : ℕ} (hx : x ≤ 16384) (h : valOne x n p q = true) :
    Zonal.P n (x / 16384) + 1 ≤ p / 2 ^ 24 ∧ -Zonal.P n (x / 16384) + 1 ≤ q / 2 ^ 24 := by
  have h' := run_sound (Z := Nat.mul 2 x) (Nat.mul_le_mul_left 2 hx) (Nat.zero_add n) h
  clear h
  have S0 := SS_pos
  revert h' S0
  generalize OO = o
  generalize SS = s
  intro h' S0
  obtain ⟨a, B, ha, -, h⟩ := h'
  simp only [Bool.and_eq_true] at h
  have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.1)
  have h2 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.2)
  clear h
  have e : (((Nat.mul 2 x : ℕ) : ℝ) / 32768) = x / 16384 := by rw [Nat.mul_eq, Nat.cast_mul]; push_cast; ring
  rw [e] at ha
  change (a : ℝ) = s * Zonal.P n (x / 16384) + o at ha
  simp only [Nat.add_eq, Nat.mul_eq] at h1 h2
  push_cast at h1 h2
  rw [ha] at h1 h2
  generalize Zonal.P n (x / 16384) = v at *
  constructor
  · rw [le_div_iff₀ (by norm_num)]; refine le_of_mul_le_mul_right ?_ S0; linarith
  · rw [le_div_iff₀ (by norm_num)]; refine le_of_mul_le_mul_right ?_ S0; linarith

/-- An interval of an axis: the curvatures of `-P_n` and of `P_n`. -/
def CurP (x y n p q : ℕ) : Prop :=
    (∃ c : ℝ, 1 + c * ((y / 16384 - x / 16384 : ℝ) ^ 2 / 8) ≤ p / 2 ^ 24 ∧ Curved (fun t => -Zonal.P n t) (x / 16384) (y / 16384) c) ∧
    ∃ c : ℝ, 1 + c * ((y / 16384 - x / 16384 : ℝ) ^ 2 / 8) ≤ q / 2 ^ 24 ∧ Curved (fun t => Zonal.P n t) (x / 16384) (y / 16384) c
theorem curOne_sound {x y n p q : ℕ} (hxy : x < y) (hy : y ≤ 16384) (h : curOne x y n p q = true) : CurP x y n p q := by
  have lt : (x / 16384 : ℝ) < y / 16384 := div_lt_div_of_pos_right (by exact_mod_cast hxy) (by norm_num)
  have pos_curved : ∀ m : ℝ, (∀ t ∈ Set.Icc (x / 16384 : ℝ) (y / 16384), Zonal.D n 2 t ≤ m) →
      Curved (fun t => Zonal.P n t) (x / 16384) (y / 16384) m := fun m h =>
    curved_of_deriv lt (fun t _ => Two.D_deriv_all n 0 t) (fun t _ => Two.D_deriv_all n 1 t) h
  have small : n < 2 → 16777216 ≤ p ∧ 16777216 ≤ q → CurP x y n p q := fun hn hpq => by
    have hp : (16777216 : ℝ) ≤ p := by exact_mod_cast hpq.1
    have hq : (16777216 : ℝ) ≤ q := by exact_mod_cast hpq.2
    exact ⟨⟨0, by rw [zero_mul, add_zero, le_div_iff₀ (by norm_num)]; linarith,
        leg_curved n lt fun t _ => by rw [Zonal.D_hi hn]; simp⟩,
      ⟨0, by rw [zero_mul, add_zero, le_div_iff₀ (by norm_num)]; linarith, pos_curved 0 fun t _ => by rw [Zonal.D_hi hn]⟩⟩
  match n with
  | 0 => simp only [curOne, Bool.and_eq_true] at h
         exact small (by norm_num) ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  | 1 => simp only [curOne, Bool.and_eq_true] at h
         exact small (by norm_num) ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  | n + 2 =>
    clear small
    have h' := run_sound (n := n + 2) (Z := Nat.add x y) (δ := Nat.sub y x) (lo := 2) (j := n) (by rw [Nat.add_eq]; omega) (Nat.add_comm 2 n) h
    clear h
    have S0 := SS_pos
    revert h' S0
    generalize OO = o
    generalize SS = s
    intro h' S0
    obtain ⟨a, B, ha, hB, h⟩ := h'
    rw [force_eq, force_eq, Bool.and_eq_true] at h
    have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.1)
    have h2 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h.2)
    clear h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h1 h2 ha hB
    push_cast [Nat.cast_sub hxy.le] at h1 h2 ha hB
    have e1 : ((x : ℝ) + y) / 32768 - (y - x) / 32768 = x / 16384 := by ring
    have e2 : ((x : ℝ) + y) / 32768 + (y - x) / 32768 = y / 16384 := by ring
    rw [e1, e2] at hB
    have w0 : (0 : ℝ) < y - x := sub_pos.mpr (by exact_mod_cast hxy)
    have cv : Convex ℝ (Set.Icc (x / 16384 : ℝ) (y / 16384)) := convex_Icc _ _
    have dev : ∀ t ∈ Set.Icc (x / 16384 : ℝ) (y / 16384), |Zonal.D (n+2) 2 t - Zonal.D (n+2) 2 ((x + y) / 32768)| ≤ B / s * ((y - x) / 32768) := by
      intro t ht
      have mt := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Zonal.D (n+2) 2) (f' := Zonal.D (n+2) (2 + 1)) (C := B / s)
        (fun x _ => (Two.D_deriv_all (n+2) 2 x).hasDerivWithinAt)
        (fun s hs => by rw [Real.norm_eq_abs, le_div_iff₀ S0, mul_comm]; exact hB s hs) (x := (x + y) / 32768) (y := t)
        ⟨by linarith, by linarith⟩ ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at mt
      refine mt.trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by positivity))
    generalize Zonal.D (n+2) 2 ((x + y) / 32768) = d at *
    rw [ha] at h1 h2
    constructor
    · refine ⟨-d + B / s * ((y - x) / 32768), ?_, leg_curved _ lt fun t ht => by have := abs_sub_le_iff.mp (dev t ht); linarith⟩
      rw [le_div_iff₀ (by norm_num)]
      refine le_of_mul_le_mul_right ?_ (mul_pos S0 (by norm_num) : 0 < (s : ℝ) * 70368744177664)
      refine (le_of_sub_nonneg ((sub_nonneg.mpr h1).trans (le_of_eq ?_)))
      field_simp; ring
    · refine ⟨d + B / s * ((y - x) / 32768), ?_, pos_curved _ fun t ht => by have := abs_sub_le_iff.mp (dev t ht); linarith⟩
      rw [le_div_iff₀ (by norm_num)]
      refine le_of_mul_le_mul_right ?_ (mul_pos S0 (by norm_num) : 0 < (s : ℝ) * 70368744177664)
      refine (le_of_sub_nonneg ((sub_nonneg.mpr h2).trans (le_of_eq ?_)))
      field_simp; ring

theorem two_sound {f : ℕ → ℕ → ℕ → Bool} : ∀ {P Q : List ℕ} {n : ℕ}, two f P Q n = true → ∀ i, i < P.length → i < Q.length →
    f (n + i) (P.getD i 0) (Q.getD i 0) = true := by
  intro P
  induction P with
  | nil => intro Q n _ i hi; simp at hi
  | cons p P ih =>
    intro Q n h i hi hi'
    cases Q with
    | nil => simp at hi'
    | cons q Q =>
      rw [two_cons] at h
      have h := band h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := ih h.2 i (by simpa using hi) (by simpa using hi')
        rw [Nat.add_eq] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

def lr0 : LR := ⟨0, [], []⟩
theorem rowsOK_get {L : List LR} (hR : ∀ i < L.length, rowOK (L.getD i lr0) = true)
    (hI : ∀ i, i + 1 < L.length → intOK (L.getD i lr0) (L.getD (i+1) lr0) = true) : ∀ i < L.length,
    ((L.getD i lr0).P.length = 70 ∧ (L.getD i lr0).Q.length = 70) ∧
    two (valOne (L.getD i lr0).x) (L.getD i lr0).P ((L.getD i lr0).P.drop 35) 0 = true ∧
    (i + 1 < L.length → (L.getD i lr0).x < (L.getD (i+1) lr0).x ∧
      two (curOne (L.getD i lr0).x (L.getD (i+1) lr0).x) (L.getD i lr0).Q ((L.getD i lr0).Q.drop 35) 0 = true) := fun i hi => by
  have h := hR i hi
  simp only [rowOK, Bool.and_eq_true, lenOK] at h
  refine ⟨⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1⟩, h.2.2, fun h1 => ?_⟩
  have h := hI i h1
  simp only [intOK, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, h.2⟩

theorem getD_drop (P : List ℕ) (a i : ℕ) : (P.drop a).getD i 0 = P.getD (a + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The tables of the 70 functions on an axis. -/
theorem basis_of {L : List Nd} {T : List LR} (hl : T.length = L.length) (hx : ∀ i < L.length, (T.getD i lr0).x = (nd L i).x)
    (hR : ∀ i < T.length, rowOK (T.getD i lr0) = true)
    (hI : ∀ i, i + 1 < T.length → intOK (T.getD i lr0) (T.getD (i+1) lr0) = true) (hU : ∀ i < L.length, (nd L i).x ≤ 16384) : Basis leg2 70 L (fun i => (T.getD i lr0).P) (fun i => (T.getD i lr0).Q) where
  len i hi := by
    have := (rowsOK_get hR hI i (by omega)).1
    exact ⟨this.1.ge, this.2.ge⟩
  val i hi l hl' := by
    obtain ⟨⟨a, b⟩, c, -⟩ := rowsOK_get hR hI i (by omega)
    have p0 : pt L i = ((T.getD i lr0).x : ℝ) / 16384 := by rw [hx i hi]; rfl
    rw [p0]
    unfold leg2
    split_ifs with g
    · have := two_sound c l (by omega) (by rw [List.length_drop]; omega)
      rw [Nat.zero_add] at this
      exact (valOne_sound (by rw [hx i hi]; exact hU i hi) this).1
    · have := two_sound c (l - 35) (by omega) (by rw [List.length_drop]; omega)
      rw [Nat.zero_add, getD_drop, show 35 + (l - 35) = l by omega] at this
      exact (valOne_sound (by rw [hx i hi]; exact hU i hi) this).2
  cur i hi l hl' := by
    obtain ⟨⟨a, b⟩, -, c⟩ := rowsOK_get hR hI i (by omega)
    obtain ⟨lt, c⟩ := c (by omega)
    have p0 : pt L i = ((T.getD i lr0).x : ℝ) / 16384 := by rw [hx i (by omega)]; rfl
    have p1 : pt L (i+1) = ((T.getD (i+1) lr0).x : ℝ) / 16384 := by rw [hx (i+1) hi]; rfl
    unfold sq8
    rw [p0, p1]
    unfold leg2
    split_ifs with g
    · have := two_sound c l (by omega) (by rw [List.length_drop]; omega)
      rw [Nat.zero_add] at this
      exact (curOne_sound lt (by rw [hx (i+1) hi]; exact hU (i+1) hi) this).1
    · have := two_sound c (l - 35) (by omega) (by rw [List.length_drop]; omega)
      rw [Nat.zero_add, getD_drop, show 35 + (l - 35) = l by omega] at this
      simpa only [neg_neg] using (curOne_sound lt (by rw [hx (i+1) hi]; exact hU (i+1) hi) this).2
end T21.Face
#print axioms T21.Face.basis_of
