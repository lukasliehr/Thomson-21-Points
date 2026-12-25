import T21.FaceFun
import T21.FaceKernel3

/-! # Meaning of the tests of the side functions -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

/-! ### Sums over lists -/
theorem dot_eq (H P : List ℕ) (h : H.length ≤ P.length) : dot H P = ∑ l ∈ Finset.range H.length, H.getD l 0 * P.getD l 0 := by
  induction H generalizing P with
  | nil => simp [dot]
  | cons a H ih => cases P with
    | nil => simp at h
    | cons p P =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih P (by simpa using h), Nat.add_comm]; rfl
theorem sum_eq (H : List ℕ) : K.sum H = ∑ l ∈ Finset.range H.length, H.getD l 0 := by
  induction H with
  | nil => simp [K.sum]
  | cons a H ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih, Nat.add_comm]; rfl

/-! ### The series -/
/-- `∑ H_l φ_l` with the unit `2^-26`. -/
def ser (φ : ℕ → ℝ → ℝ) (H : List ℕ) (t : ℝ) : ℝ := ∑ l ∈ Finset.range H.length, (H.getD l 0 : ℝ) / 2 ^ 26 * φ l t

/-- Width of an interval in the unit of the corrections. -/
def sq8 (L : List Nd) (i : ℕ) : ℝ := (pt L (i+1) - pt L i) ^ 2 / 8

/-- Table of the basis functions `φ l`, `l < N`, on an axis. -/
structure Basis (φ : ℕ → ℝ → ℝ) (N : ℕ) (L : List Nd) (P Q : ℕ → List ℕ) : Prop where
  len : ∀ i < L.length, N ≤ (P i).length ∧ N ≤ (Q i).length
  val : ∀ i < L.length, ∀ l < N, φ l (pt L i) + 1 ≤ ((P i).getD l 0 : ℝ) / 2 ^ 24
  cur : ∀ i, i + 1 < L.length → ∀ l < N, ∃ c : ℝ, 1 + c * sq8 L i ≤ ((Q i).getD l 0 : ℝ) / 2 ^ 24 ∧
    Curved (fun t => -φ l t) (pt L i) (pt L (i+1)) c

theorem Basis.series {φ : ℕ → ℝ → ℝ} {N : ℕ} {L : List Nd} {P Q : ℕ → List ℕ} (B : Basis φ N L P Q) {H : List ℕ} (hH : H.length ≤ N)
    {i : ℕ} (hi : i + 1 < L.length) : ∃ c : ℝ, One L i (fun t => -ser φ H t) (fun a => -ser φ H (pt L a)) c ∧
      c * sq8 L i ≤ ((dot H (Q i) : ℕ) : ℝ) / 2 ^ 50 - (K.sum H * 16777216 : ℕ) / 2 ^ 50 := by
  have cur := B.cur i hi
  choose! c hc using cur
  have O := One.sum (L := L) (i := i) (Finset.range H.length) (F := fun l t => (H.getD l 0 : ℝ) / 2 ^ 26 * -φ l t)
    (V := fun l a => (H.getD l 0 : ℝ) / 2 ^ 26 * -φ l (pt L a)) (C := fun l => (H.getD l 0 : ℝ) / 2 ^ 26 * c l)
    fun l hl => (One.of_curved (hc l ((Finset.mem_range.mp hl).trans_le hH)).2).smul (by positivity)
  have e : ∀ t, ∑ l ∈ Finset.range H.length, (H.getD l 0 : ℝ) / 2 ^ 26 * -φ l t = -ser φ H t := fun t => by
    unfold ser; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨∑ l ∈ Finset.range H.length, (H.getD l 0 : ℝ) / 2 ^ 26 * c l, ?_, ?_⟩
  · intro t ht
    have := O t ht
    simp only [e] at this
    exact this
  · rw [dot_eq H _ (hH.trans (B.len i (by omega)).2), sum_eq, ← sub_div, le_div_iff₀ (by positivity)]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have := (hc l ((Finset.mem_range.mp hl).trans_le hH)).1
    rw [le_div_iff₀ (by positivity)] at this
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (H.getD l 0))
    nlinarith

theorem Basis.value {φ : ℕ → ℝ → ℝ} {N : ℕ} {L : List Nd} {P Q : ℕ → List ℕ} (B : Basis φ N L P Q) {H : List ℕ} (hH : H.length ≤ N)
    {i : ℕ} (hi : i < L.length) :
    (K.sum H * 16777216 : ℕ) / 2 ^ 50 - ((dot H (P i) : ℕ) : ℝ) / 2 ^ 50 ≤ -ser φ H (pt L i) := by
  rw [dot_eq H _ (hH.trans (B.len i hi).1), sum_eq, ← sub_div, div_le_iff₀ (by positivity), ser]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have := B.val i hi l ((Finset.mem_range.mp hl).trans_le hH)
  rw [le_div_iff₀ (by positivity)] at this
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (H.getD l 0))
  nlinarith

/-! ### The inverse chord -/
theorem two_sub {x : ℕ} (hx : x < 16384) : (2 - 2 * (x / 16384 : ℝ)) = 2 * (Nat.sub 16384 x : ℕ) / 16384 ∧ (0 : ℝ) < (Nat.sub 16384 x : ℕ) := by
  have p : 0 < Nat.sub 16384 x := Nat.sub_pos_of_lt hx
  exact ⟨by rw [sub_eq hx.le]; push_cast; ring, by exact_mod_cast p⟩

theorem invOK_sound {x I : ℕ} (hx : x < 16384) (h : invOK x I = true) : (I : ℝ) / 2 ^ 50 ≤ (√(2 - 2 * (x / 16384)))⁻¹ := by
  have h := Nat.le_of_ble_eq_true h
  obtain ⟨e, p⟩ := two_sub hx
  rw [e]
  generalize Nat.sub 16384 x = r at *
  have h' : (I : ℝ) * I * (2 * r) ≤ 20769187434139310514121985316880384 := by exact_mod_cast h
  have s := sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * r / 16384)
  rw [← one_div, div_le_div_iff₀ (by positivity) s, one_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  have : (I : ℝ) ^ 2 * (2 * r / 16384) = I * I * (2 * r) / 16384 := by ring
  rw [this, div_le_iff₀ (by norm_num)]
  exact h'.trans (by norm_num)

theorem invC_sound {x y C : ℕ} (hxy : x < y) (hy : y < 16384) (h : invC x y C = true) :
    ∃ c : ℝ, c * ((y / 16384 - x / 16384 : ℝ) ^ 2 / 8) ≤ C / 2 ^ 50 ∧ Curved (fun t => (√(2 - 2 * t))⁻¹) (x / 16384) (y / 16384) c := by
  simp only [invC, Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  have h := Nat.le_of_ble_eq_true h
  have h0 : (0 : ℝ) < C := by exact_mod_cast Nat.le_of_ble_eq_true h0
  obtain ⟨e, p⟩ := two_sub hy
  have d : ((Nat.sub y x : ℕ) : ℝ) = y - x := sub_eq hxy.le
  have dp : (0 : ℝ) < (Nat.sub y x : ℕ) := by have : 0 < Nat.sub y x := Nat.sub_pos_of_lt hxy
                                              exact_mod_cast this
  generalize Nat.sub 16384 y = r at *
  generalize Nat.sub y x = w at *
  have h' : (3 * (w * w) * 140737488355328 : ℝ) * (3 * (w * w) * 140737488355328) * 16384 ≤ C * C * (2 * r * (2 * r) * (2 * r * (2 * r)) * (2 * r)) := by
    exact_mod_cast h
  have lt : (x / 16384 : ℝ) < y / 16384 := div_lt_div_of_pos_right (by linarith) (by norm_num)
  have wd : (y / 16384 - x / 16384 : ℝ) = w / 16384 := by rw [d]; ring
  refine ⟨3 / (3 * ((w / 16384 : ℝ) ^ 2 / 8) * 2 ^ 50 / C), ?_, inv_curved lt (by
    have : (y : ℝ) < 16384 := by exact_mod_cast hy
    exact (div_lt_one (by norm_num)).mpr this) (by positivity) ?_⟩
  · rw [wd]; refine le_of_eq ?_; field_simp
  · rw [e, div_pow, div_le_iff₀ (by positivity)]
    have : (3 * ((w / 16384 : ℝ) ^ 2 / 8) * 2 ^ 50) ^ 2 = (3 * (w * w) * 140737488355328) * (3 * (w * w) * 140737488355328) * 16384 / 16384 ^ 5 := by
      ring
    rw [this, div_le_iff₀ (by positivity)]
    refine h'.trans (le_of_eq ?_); field_simp

/-! ### The side property -/
/-- `β` is the table of the side function `f`: with the coefficient `d` of a further correction and weights up to `Λ`. -/
def SideP (L : List Nd) (i : ℕ) (f : ℝ → ℝ) (β : ℕ → ℝ) (Λ d : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (c M : ℝ), One L i f v c ∧ (c + d) * sq8 L i ≤ M ∧ Λ * ((iv L i).e / 2 ^ 30) ≤ M ∧
    β i + M ≤ v i ∧ β (i+1) + M ≤ v (i+1)

/-! ### Short sides -/
def r0 : Row := ⟨0, 0, 0, 0, 0, [], []⟩
/-- The table of the short axis. -/
structure TabS (φ : ℕ → ℝ → ℝ) (N : ℕ) (L : List Nd) (R : List Row) : Prop where
  ax : Axis L
  len : R.length = L.length
  x : ∀ i < L.length, (R.getD i r0).x = (nd L i).x
  e : ∀ i, i + 1 < L.length → (iv L i).e ≤ (R.getD i r0).e
  I : ∀ i < L.length, invOK (R.getD i r0).x (R.getD i r0).I = true
  C : ∀ i, i + 1 < L.length → invC (R.getD i r0).x (R.getD (i+1) r0).x (R.getD i r0).C = true
  B : Basis φ N L (fun i => (R.getD i r0).P) (fun i => (R.getD i r0).Q)

def gf (L : List Nd) (R : List Row) : ℝ → ℝ := plf L fun i => ((R.getD i r0).g : ℝ) / 2 ^ 16
/-- The side function of a short side; `51328 / 8192` is four times the largest square of a side. -/
def sideS (φ : ℕ → ℝ → ℝ) (L : List Nd) (R : List Row) (H : List ℕ) (k : ℝ) (u : ℝ) : ℝ :=
  (√(2 - 2 * u))⁻¹ - ser φ H u + k * (gf L R u * (11796 / 8192 + (2 - 2 * u) - 51328 / 8192))

theorem chkS_get {p : Pr} {hs : ℕ} {H : List ℕ} {R : List Row} {B : List ℕ} (h : chkS p hs H R B = true) :
    ∀ i, i + 1 < R.length → intS p hs H (R.getD i r0) (R.getD (i+1) r0) (B.getD i 0) (B.getD (i+1) 0) = true := by
  induction R generalizing B with
  | nil => intro i hi; simp at hi
  | cons r R ih =>
    cases B with
    | nil => simp [chkS] at h
    | cons b B =>
      rw [chkS.eq_def] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      intro i hi
      cases i with
      | succ i => simpa using ih h.2 i (by simpa using hi)
      | zero =>
        cases R with
        | nil => simp at hi
        | cons r' R =>
          cases B with
          | nil => simp at h
          | cons b' B => simpa using h.1

theorem chkS_sound {φ : ℕ → ℝ → ℝ} {N : ℕ} {L : List Nd} {R : List Row} (T : TabS φ N L R) {p : Pr} {H : List ℕ} (hH : H.length ≤ N)
    {B : List ℕ} (h : chkS p (K.sum H) H R B = true) {i : ℕ} (hi : i + 1 < L.length) :
    SideP L i (sideS φ L R H (p.k / 2 ^ 20)) (fun a => (B.getD a 0 : ℝ) / 2 ^ 50 - 128) (p.lam / 2 ^ 20) 0 := by
  have h := chkS_get h i (by rw [T.len]; exact hi)
  have hi' : i < L.length := by omega
  have ex := T.x i hi'
  have ex' := T.x (i+1) hi
  have he := T.e i hi
  have I0 := invOK_sound (by rw [ex]; exact (lt_of_le_of_lt (T.ax.nice i hi').2.1 (T.ax.nice i hi').2.2)) (T.I i hi')
  have I1 := invOK_sound (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.I (i+1) hi)
  obtain ⟨c1, C1, O1⟩ := invC_sound (by rw [ex, ex']; exact (T.ax.step i hi).2.2.1)
    (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.C i hi)
  obtain ⟨c2, O2, C2⟩ := T.B.series hH hi
  have V0 := T.B.value hH hi'
  have V1 := T.B.value hH hi
  have O3 := (One.pl_mul T.ax (fun i => ((R.getD i r0).g : ℝ) / 2 ^ 16) (11796 / 8192 + 2 - 51328 / 8192) (-2) hi).smul
    (by positivity : (0 : ℝ) ≤ p.k / 2 ^ 20)
  have lt : (nd L i).x < (nd L (i+1)).x := (T.ax.step i hi).2.2.1
  have p0 : pt L i = ((R.getD i r0).x : ℝ) / 16384 := by rw [ex]; rfl
  have p1 : pt L (i+1) = ((R.getD (i+1) r0).x : ℝ) / 16384 := by rw [ex']; rfl
  rw [← ex, ← ex'] at lt
  rw [← p0, ← p1] at O1 C1
  rw [← p0] at I0
  rw [← p1] at I1
  generalize hr : R.getD i r0 = r at *
  generalize hr' : R.getD (i+1) r0 = r' at *
  simp only [intS, nodS, Bool.and_eq_true, Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨h0, h1⟩ := h
  have h0 := Nat.le_of_ble_eq_true h0
  have h1 := Nat.le_of_ble_eq_true h1
  have wp : (0 : ℝ) < pt L (i+1) - pt L i := sub_pos.mpr (pt_lt T.ax hi)
  have wx : ((Nat.sub r'.x r.x : ℕ) : ℝ) = 16384 * (pt L (i+1) - pt L i) := by rw [sub_eq lt.le, p0, p1]; ring
  have G := div_ge (Nat.sub r.g r'.g * Nat.sub r'.x r.x) 2
  have g0 := sub_ge r.g r'.g
  have S := sub_ge (r.C + (dot H r.Q + p.k * (Nat.div (Nat.sub r.g r'.g * Nat.sub r'.x r.x) 2 + 1))) (K.sum H * 16777216)
  have m1 : ((p.lam * r.e : ℕ) : ℝ) ≤ mx (p.lam * r.e) (Nat.sub (r.C + (dot H r.Q + p.k * (Nat.div (Nat.sub r.g r'.g * Nat.sub r'.x r.x) 2 + 1))) (K.sum H * 16777216)) := by
    rw [mx_eq]; exact_mod_cast Nat.le_max_left ..
  have m2 : ((Nat.sub (r.C + (dot H r.Q + p.k * (Nat.div (Nat.sub r.g r'.g * Nat.sub r'.x r.x) 2 + 1))) (K.sum H * 16777216) : ℕ) : ℝ) ≤
      mx (p.lam * r.e) (Nat.sub (r.C + (dot H r.Q + p.k * (Nat.div (Nat.sub r.g r'.g * Nat.sub r'.x r.x) 2 + 1))) (K.sum H * 16777216)) := by
    rw [mx_eq]; exact_mod_cast Nat.le_max_right ..
  have S' := S.trans m2
  clear S m2
  generalize mx (p.lam * r.e) (Nat.sub (r.C + (dot H r.Q + p.k * (Nat.div (Nat.sub r.g r'.g * Nat.sub r'.x r.x) 2 + 1))) (K.sum H * 16777216)) = M at *
  generalize Nat.div (Nat.sub r.g r'.g * Nat.sub r'.x r.x) 2 = G1 at *
  generalize K.sum H = hs at *
  have h0' := (Nat.cast_le (α := ℝ)).mpr h0
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h0' h1' S' m1 G V0 V1 C2
  rw [wx] at G
  have x0 : (r.x : ℝ) = 16384 * pt L i := by rw [p0]; ring
  have x1 : (r'.x : ℝ) = 16384 * pt L (i+1) := by rw [p1]; ring
  rw [x0] at h0'
  rw [x1] at h1'
  have O := ((One.of_curved O1).add O2).add O3
  refine ⟨_, _, (M : ℝ) / 2 ^ 50, O.congr fun t _ => ?_, ?_, ?_, ?_, ?_⟩
  · unfold sideS gf; ring
  · rw [add_zero, le_div_iff₀ (by positivity)]
    unfold sq8 at *
    generalize pt L (i+1) - pt L i = w at *
    have e3 : (p.k / 2 ^ 20 : ℝ) * (2 * -2 * ((r'.g : ℝ) / 2 ^ 16 - r.g / 2 ^ 16) / w) * (w ^ 2 / 8) * 2 ^ 50 =
        p.k * ((r.g - r'.g) * (16384 * w) / 2) := by field_simp; ring
    have e4 : (p.k : ℝ) * ((r.g - r'.g) * (16384 * w) / 2) ≤ p.k * (G1 + 1) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ G) (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g0 (by positivity)) (by norm_num)
    rw [le_div_iff₀ (by positivity)] at C1
    rw [← sub_div, le_div_iff₀ (by positivity)] at C2
    linarith
  · have : ((iv L i).e : ℝ) ≤ r.e := by exact_mod_cast he
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) p.lam)
    rw [le_div_iff₀ (by positivity)]
    calc (p.lam : ℝ) / 2 ^ 20 * ((iv L i).e / 2 ^ 30) * 2 ^ 50 = p.lam * (iv L i).e := by ring
      _ ≤ _ := this.trans m1
  · simp only [hr]
    have : ((B.getD i 0 : ℕ) : ℝ) / 2 ^ 50 - 128 + M / 2 ^ 50 = (B.getD i 0 + M - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I0
    rw [← sub_div, div_le_iff₀ (by positivity)] at V0
    have e : (p.k / 2 ^ 20 * (r.g / 2 ^ 16 * (11796 / 8192 + 2 - 51328 / 8192 + -2 * pt L i)) : ℝ) * 2 ^ 50 =
      -(p.k * (2 * r.g * (23148 + 16384 * pt L i))) := by ring
    linarith
  · simp only [hr']
    have : ((B.getD (i+1) 0 : ℕ) : ℝ) / 2 ^ 50 - 128 + M / 2 ^ 50 = (B.getD (i+1) 0 + M - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I1
    rw [← sub_div, div_le_iff₀ (by positivity)] at V1
    have e : (p.k / 2 ^ 20 * (r'.g / 2 ^ 16 * (11796 / 8192 + 2 - 51328 / 8192 + -2 * pt L (i+1))) : ℝ) * 2 ^ 50 =
      -(p.k * (2 * r'.g * (23148 + 16384 * pt L (i+1)))) := by ring
    linarith

/-! ### Long sides -/
def rl0 : RowL := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩
/-- The table of the long axis. -/
structure TabL (φ : ℕ → ℝ → ℝ) (N : ℕ) (L : List Nd) (R : List RowL) : Prop where
  ax : Axis L
  len : R.length = L.length
  x : ∀ i < L.length, (R.getD i rl0).x = (nd L i).x
  e : ∀ i, i + 1 < L.length → (iv L i).e ≤ (R.getD i rl0).e
  I : ∀ i < L.length, invOK (R.getD i rl0).x (R.getD i rl0).I = true
  C : ∀ i, i + 1 < L.length → invC (R.getD i rl0).x (R.getD (i+1) rl0).x (R.getD i rl0).C = true
  B : Basis φ N L (fun i => (R.getD i rl0).P) (fun i => (R.getD i rl0).Q)

namespace K.Pr
variable (p : Pr) (r : RowL)
def af : ℝ := (p.aa r.s : ℝ) / 2 ^ 30
def bf : ℝ := (p.bb r.s : ℝ) / 2 ^ 30
def kf : ℝ := (p.kk r.s r.l : ℝ) / 2 ^ 37
def cf : ℝ := (p.cc r.s r.l : ℝ) / 2 ^ 44
def mf : ℝ := (p.mm r.B0 r.B1 r.B2 : ℝ) / 2 ^ 30
end K.Pr
/-- The piecewise linear function with the values `f` at the nodes. -/
def pl (L : List Nd) (R : List RowL) (f : RowL → ℝ) : ℝ → ℝ := plf L fun i => f (R.getD i rl0)

/-- The side function of a long side. -/
def sideL (φ : ℕ → ℝ → ℝ) (L : List Nd) (R : List RowL) (H : List ℕ) (p : Pr) (u : ℝ) : ℝ :=
  (√(2 - 2 * u))⁻¹ - ser φ H u + pl L R p.af u - 4 * pl L R p.bf u + (8 - 51328 / 8192) * pl L R p.kf u
    - pl L R p.cf u * (2 + 2 * u) - 4 * pl L R p.mf u

theorem chkL_get {p : Pr} {hs : ℕ} {H : List ℕ} {R : List RowL} {B : List ℕ} (h : chkL p hs H R B = true) :
    ∀ i, i + 1 < R.length → intL p hs H (R.getD i rl0) (R.getD (i+1) rl0) (B.getD i 0) (B.getD (i+1) 0) = true := by
  induction R generalizing B with
  | nil => intro i hi; simp at hi
  | cons r R ih =>
    cases B with
    | nil => simp [chkL] at h
    | cons b B =>
      rw [chkL.eq_def] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      intro i hi
      cases i with
      | succ i => simpa using ih h.2 i (by simpa using hi)
      | zero =>
        cases R with
        | nil => simp at hi
        | cons r' R =>
          cases B with
          | nil => simp at h
          | cons b' B => simpa using h.1

/-- The coefficient that `Tri.quot` needs on the interval `i`. -/
def quoC (L : List Nd) (R : List RowL) (p : Pr) (i : ℕ) : ℝ :=
  4 * (Nat.sub (p.mm (R.getD i rl0).B0 (R.getD i rl0).B1 (R.getD i rl0).B2)
    (p.mm (R.getD (i+1) rl0).B0 (R.getD (i+1) rl0).B1 (R.getD (i+1) rl0).B2) / 2 ^ 30 : ℝ) / ((pt L (i+1) - pt L i) * (6502 / 16384))

theorem chkL_sound {φ : ℕ → ℝ → ℝ} {N : ℕ} {L : List Nd} {R : List RowL} (T : TabL φ N L R) {p : Pr} {H : List ℕ} (hH : H.length ≤ N)
    {B : List ℕ} (h : chkL p (K.sum H) H R B = true) {i : ℕ} (hi : i + 1 < L.length) :
    SideP L i (sideL φ L R H p) (fun a => (B.getD a 0 : ℝ) / 2 ^ 50 - 128) (p.lam / 2 ^ 20) (quoC L R p i) := by
  have h := chkL_get h i (by rw [T.len]; exact hi)
  have hi' : i < L.length := by omega
  have ex := T.x i hi'
  have ex' := T.x (i+1) hi
  have he := T.e i hi
  have I0 := invOK_sound (by rw [ex]; exact (lt_of_le_of_lt (T.ax.nice i hi').2.1 (T.ax.nice i hi').2.2)) (T.I i hi')
  have I1 := invOK_sound (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.I (i+1) hi)
  obtain ⟨c1, C1, O1⟩ := invC_sound (by rw [ex, ex']; exact (T.ax.step i hi).2.2.1)
    (by rw [ex']; exact (lt_of_le_of_lt (T.ax.nice (i+1) hi).2.1 (T.ax.nice (i+1) hi).2.2)) (T.C i hi)
  obtain ⟨c2, O2, C2⟩ := T.B.series hH hi
  have V0 := T.B.value hH hi'
  have V1 := T.B.value hH hi
  have O3 := One.pl_mul T.ax (fun i => p.cf (R.getD i rl0)) (-2) (-2) hi
  have O4 := One.pl_mul T.ax (fun i => p.af (R.getD i rl0)) 1 0 hi
  have O5 := One.pl_mul T.ax (fun i => p.bf (R.getD i rl0)) (-4) 0 hi
  have O6 := One.pl_mul T.ax (fun i => p.kf (R.getD i rl0)) (8 - 51328 / 8192) 0 hi
  have O7 := One.pl_mul T.ax (fun i => p.mf (R.getD i rl0)) (-4) 0 hi
  have lt : (nd L i).x < (nd L (i+1)).x := (T.ax.step i hi).2.2.1
  have p0 : pt L i = ((R.getD i rl0).x : ℝ) / 16384 := by rw [ex]; rfl
  have p1 : pt L (i+1) = ((R.getD (i+1) rl0).x : ℝ) / 16384 := by rw [ex']; rfl
  rw [← ex, ← ex'] at lt
  rw [← p0, ← p1] at O1 C1
  rw [← p0] at I0
  rw [← p1] at I1
  unfold quoC
  generalize hr : R.getD i rl0 = r at *
  generalize hr' : R.getD (i+1) rl0 = r' at *
  simp only [intL, nodL, Bool.and_eq_true, Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨h0, h1⟩ := h
  have h0 := Nat.le_of_ble_eq_true h0
  have h1 := Nat.le_of_ble_eq_true h1
  have wp : (0 : ℝ) < pt L (i+1) - pt L i := sub_pos.mpr (pt_lt T.ax hi)
  have wx : ((Nat.sub r'.x r.x : ℕ) : ℝ) = 16384 * (pt L (i+1) - pt L i) := by rw [sub_eq lt.le, p0, p1]; ring
  simp only [Pr.af, Pr.bf, Pr.kf, Pr.cf, Pr.mf] at O3 O4 O5 O6 O7
  generalize ha : p.aa r.s = a at *
  generalize ha' : p.aa r'.s = a' at *
  generalize hb : p.bb r.s = b at *
  generalize hb' : p.bb r'.s = b' at *
  generalize hk : p.kk r.s r.l = k at *
  generalize hk' : p.kk r'.s r'.l = k' at *
  generalize hc : p.cc r.s r.l = c at *
  generalize hc' : p.cc r'.s r'.l = c' at *
  generalize hm : p.mm r.B0 r.B1 r.B2 = m at *
  generalize hm' : p.mm r'.B0 r'.B1 r'.B2 = m' at *
  have G := div_ge (Nat.sub c c' * Nat.sub r'.x r.x) 512
  have Q := div_ge (Nat.sub m m' * Nat.sub r'.x r.x * 262144) 3251
  have D0 := div_ge (c * (16384 + r.x)) 128
  have D1 := div_ge (c' * (16384 + r'.x)) 128
  have g0 := sub_ge c c'
  generalize Nat.sub m m' = dm at *
  generalize Nat.sub c c' = dc at *
  generalize Nat.div (dc * Nat.sub r'.x r.x) 512 = G1 at *
  generalize Nat.div (dm * Nat.sub r'.x r.x * 262144) 3251 = G2 at *
  generalize Nat.div (c * (16384 + r.x)) 128 = E0 at *
  generalize Nat.div (c' * (16384 + r'.x)) 128 = E1 at *
  have S := sub_ge (r.C + (dot H r.Q + (G1 + 1 + (G2 + 1)))) (K.sum H * 16777216)
  have m1 : ((p.lam * r.e : ℕ) : ℝ) ≤ mx (p.lam * r.e) (Nat.sub (r.C + (dot H r.Q + (G1 + 1 + (G2 + 1)))) (K.sum H * 16777216)) := by
    rw [mx_eq]; exact_mod_cast Nat.le_max_left ..
  have m2 : ((Nat.sub (r.C + (dot H r.Q + (G1 + 1 + (G2 + 1)))) (K.sum H * 16777216) : ℕ) : ℝ) ≤
      mx (p.lam * r.e) (Nat.sub (r.C + (dot H r.Q + (G1 + 1 + (G2 + 1)))) (K.sum H * 16777216)) := by
    rw [mx_eq]; exact_mod_cast Nat.le_max_right ..
  have S' := S.trans m2
  clear S m2
  generalize mx (p.lam * r.e) (Nat.sub (r.C + (dot H r.Q + (G1 + 1 + (G2 + 1)))) (K.sum H * 16777216)) = M at *
  generalize K.sum H = hs at *
  have h0' := (Nat.cast_le (α := ℝ)).mpr h0
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h0' h1' S' m1 G Q D0 D1 V0 V1 C2
  rw [wx] at G Q
  have x0 : (r.x : ℝ) = 16384 * pt L i := by rw [p0]; ring
  have x1 : (r'.x : ℝ) = 16384 * pt L (i+1) := by rw [p1]; ring
  rw [x0] at D0
  rw [x1] at D1
  have O := (((((One.of_curved O1).add O2).add O3).add O4).add O5).add (O6.add O7)
  refine ⟨_, _, (M : ℝ) / 2 ^ 50, O.congr fun t _ => ?_, ?_, ?_, ?_, ?_⟩
  · unfold sideL pl Pr.af Pr.bf Pr.kf Pr.cf Pr.mf; ring
  · rw [le_div_iff₀ (by positivity)]
    unfold sq8 at *
    generalize pt L (i+1) - pt L i = w at *
    have e3 : (2 * -2 * ((c' : ℝ) / 2 ^ 44 - c / 2 ^ 44) / w) * (w ^ 2 / 8) * 2 ^ 50 = (c - c') * (16384 * w) / 512 := by field_simp; ring
    have e4 : ((c : ℝ) - c') * (16384 * w) / 512 ≤ G1 + 1 := by
      refine le_trans ?_ G
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g0 (by positivity)) (by norm_num)
    have e5 : (4 * ((dm : ℝ) / 2 ^ 30) / (w * (6502 / 16384))) * (w ^ 2 / 8) * 2 ^ 50 = dm * (16384 * w) * 262144 / 3251 := by
      field_simp; ring
    rw [le_div_iff₀ (by positivity)] at C1
    rw [← sub_div, le_div_iff₀ (by positivity)] at C2
    simp only [mul_zero, zero_mul, zero_div, add_zero]
    linarith
  · have : ((iv L i).e : ℝ) ≤ r.e := by exact_mod_cast he
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) p.lam)
    rw [le_div_iff₀ (by positivity)]
    calc (p.lam : ℝ) / 2 ^ 20 * ((iv L i).e / 2 ^ 30) * 2 ^ 50 = p.lam * (iv L i).e := by ring
      _ ≤ _ := this.trans m1
  · simp only [hr, ha, hb, hk, hc, hm]
    have : ((B.getD i 0 : ℕ) : ℝ) / 2 ^ 50 - 128 + M / 2 ^ 50 = (B.getD i 0 + M - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I0
    rw [← sub_div, div_le_iff₀ (by positivity)] at V0
    linarith
  · simp only [hr', ha', hb', hk', hc', hm']
    have : ((B.getD (i+1) 0 : ℕ) : ℝ) / 2 ^ 50 - 128 + M / 2 ^ 50 = (B.getD (i+1) 0 + M - 128 * 2 ^ 50) / 2 ^ 50 := by ring
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at I1
    rw [← sub_div, div_le_iff₀ (by positivity)] at V1
    linarith
end T21.Face
#print axioms T21.Face.chkS_sound
#print axioms T21.Face.chkL_sound
