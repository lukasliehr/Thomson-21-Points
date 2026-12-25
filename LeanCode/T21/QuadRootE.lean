import T21.QuadQuad
import T21.QuadK2

/-! # The message of a root: meaning of `rootK` -/
noncomputable section
namespace T21.Quad
open Finset K MvPolynomial

theorem frcN_eq (e : ℕ) (f : ℕ → ℕ) : frcN e f = f e := rfl
theorem sumN_eq (f : ℕ → ℕ) : ∀ n, sumN n f = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by change f n + sumN n f = _; rw [sumN_eq f n, sum_range_succ, add_comm]

/-- scalar product of two columns -/
def dotZ (w : ℕ) (C C' : Col) : ℤ := ∑ i ∈ range (min C.n C'.n), dig w C.D i * dig w C'.D i
theorem dotZ_comm (w : ℕ) (C C' : Col) : dotZ w C C' = dotZ w C' C := by
  rw [dotZ, dotZ, min_comm]; exact sum_congr rfl fun _ _ => mul_comm _ _

theorem half_sq {w : ℕ} (hw : 1 ≤ w) : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) ∧ (2 : ℕ) ^ (2 * w) = 4 * (2 ^ (w - 1) * 2 ^ (w - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hw
  constructor
  · rw [Nat.add_sub_cancel, pow_succ']
  · rw [Nat.add_sub_cancel, show 2 * (k + 1) = k + k + 2 by ring, pow_add, pow_add]; ring

theorem dotP_eq {w : ℕ} (hw : 1 ≤ w) (A B : ℕ) : ∀ n, (dotP w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.mul 2 w)) A B n : ℤ)
    = (∑ i ∈ range n, dig w A i * dig w B i) + n * (2 ^ (2 * w) - 2 ^ (w - 1) * 2 ^ (w - 1))
  | 0 => by simp [dotP]
  | n + 1 => by
    have h : dotP w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.mul 2 w)) A B (n + 1)
      = ((A >>> (w * n)) &&& (2 ^ w - 1)) * ((B >>> (w * n)) &&& (2 ^ w - 1))
        + (2 ^ (2 * w) - 2 ^ (w - 1) * (((A >>> (w * n)) &&& (2 ^ w - 1)) + ((B >>> (w * n)) &&& (2 ^ w - 1))))
        + dotP w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.mul 2 w)) A B n := rfl
    rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, sum_range_succ, dig, dig]
    have ha := Nat.mod_lt (A / 2 ^ (w * n)) (Nat.two_pow_pos w)
    have hb := Nat.mod_lt (B / 2 ^ (w * n)) (Nat.two_pow_pos w)
    generalize A / 2 ^ (w * n) % 2 ^ w = a at ha ⊢
    generalize B / 2 ^ (w * n) % 2 ^ w = b at hb ⊢
    obtain ⟨e1, e2⟩ := half_sq hw
    have hle : 2 ^ (w - 1) * (a + b) ≤ 2 ^ (2 * w) := by rw [e2]; rw [e1] at ha hb; nlinarith [Nat.two_pow_pos (w - 1)]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle, dotP_eq hw A B n]
    push_cast; ring

theorem dotQ_eq {w : ℕ} (hw : 1 ≤ w) (hw' : w ≤ 40) {C C' : Col} (hC : C.n ≤ 64) :
    (dotQ w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.mul 2 w)) (Nat.sub (Nat.pow 2 (Nat.mul 2 w)) (Nat.mul (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.pred w)))) C C' : ℤ)
      = 2 ^ 90 + dotZ w C C' := by
  have hn : cond (Nat.ble C.n C'.n) C.n C'.n = min C.n C'.n := by
    cases h : Nat.ble C.n C'.n
    · have : ¬ C.n ≤ C'.n := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h
      rw [min_eq_right (by omega)]; rfl
    · rw [min_eq_left (Nat.le_of_ble_eq_true h)]; rfl
  have hm : min C.n C'.n ≤ 64 := (min_le_left _ _).trans hC
  rw [dotQ, frcN_eq, hn, dotZ]
  generalize min C.n C'.n = n at hm ⊢
  change ((dotP w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) (Nat.pow 2 (Nat.mul 2 w)) C.D C'.D n
    + (1237940039285380274899124224 - n * (2 ^ (2 * w) - 2 ^ (w - 1) * 2 ^ (w - 1))) : ℕ) : ℤ) = _
  have e2 := (half_sq hw).2
  have h1 : 2 ^ (w - 1) * 2 ^ (w - 1) ≤ 2 ^ (2 * w) := by rw [e2]; omega
  have h2 : n * (2 ^ (2 * w) - 2 ^ (w - 1) * 2 ^ (w - 1)) ≤ 1237940039285380274899124224 := by
    calc _ ≤ 64 * 2 ^ 80 := Nat.mul_le_mul hm ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      _ ≤ _ := by norm_num
  rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub h1, dotP_eq hw]
  push_cast; ring

/-- column of the label `j`, power number `d` -/
def cl (K : RB) (j d : ℕ) : Col := List.getD (List.getD K.C j []) d ⟨0, 0⟩
section
variable {A R' : Type*} [CommRing A] [CommRing R']
def aE (K : RB) (nd a j l : ℕ) (x y : A) : A := ∑ d ∈ range nd, ∑ e ∈ range nd, ((dotZ K.w (cl K j d) (cl K l e) : ℤ) : A) * (x ^ (d + a) * y ^ (e + a))
def rtH (u v w : A) : A := ((2000000 : ℤ) : A) * w - u * v
def rtR (u v : A) : A := (((4000000000000 : ℤ) : A) - u * u) * (((4000000000000 : ℤ) : A) - v * v)
def rt2 (u v w : A) : A := ((2 : ℤ) : A) * (rtH u v w * rtH u v w) - rtR u v
def rt3 (u v w : A) : A := ((2 : ℤ) : A) * (rtH u v w * rt2 u v w) - rtR u v * rtH u v w
def cf (m s : ℕ) (c : ℤ) : ℤ := 2 * m * (2 ^ (2 * s) * c)
/-- message of the root `R` at the labels `j, l` -/
def rtE (R : RD) (j l : ℕ) (x y u v w : A) : A :=
  ((cf R.m R.K0.s 64000000000000000000000000000000000000 : ℤ) : A) * aE R.K0 3 1 j l x y + ((cf R.m R.K1.s 16000000000000000000000000 : ℤ) : A) * (aE R.K1 3 0 j l x y * rtH u v w)
    + ((cf R.m R.K2.s 4000000000000 : ℤ) : A) * (aE R.K2 2 0 j l x y * rt2 u v w) + ((cf R.m R.K3.s 1 : ℤ) : A) * (aE R.K3 1 0 j l x y * rt3 u v w)
variable (φ : A →+* R')
theorem map_aE (K : RB) (nd a j l : ℕ) (x y : A) : φ (aE K nd a j l x y) = aE K nd a j l (φ x) (φ y) := by simp [aE, map_sum]
theorem map_rtE (R : RD) (j l : ℕ) (x y u v w : A) : φ (rtE R j l x y u v w) = rtE R j l (φ x) (φ y) (φ u) (φ v) (φ w) := by
  simp only [rtE, rt3, rt2, rtR, rtH, map_add, map_sub, map_mul, map_aE, map_intCast]
theorem aE_comm (K : RB) (nd a j l : ℕ) (x y : A) : aE K nd a j l x y = aE K nd a l j y x := by
  rw [aE, aE, sum_comm]; exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by rw [dotZ_comm]; ring
end

/-- tests of a block and of a root (once for each root) -/
def rbOk (K : RB) : Bool := Nat.ble 1 K.w && Nat.ble K.w 40 && Nat.ble (K.w + K.s) 44 && K.C.all fun c => c.all fun x => Nat.ble x.n 64
def rdOk (R : RD) : Bool := Nat.ble R.m 64 && rbOk R.K0 && rbOk R.K1 && rbOk R.K2 && rbOk R.K3
theorem getD_ok {α : Type*} {p : α → Bool} {l : List α} (h : l.all p = true) {d : α} (hd : p d = true) (i : ℕ) : p (l.getD i d) = true := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact List.all_eq_true.1 h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact hd
theorem rbOk_spec {K : RB} (h : rbOk K = true) : (1 ≤ K.w ∧ K.w ≤ 40 ∧ K.w + K.s ≤ 44) ∧ ∀ j d, (cl K j d).n ≤ 64 := by
  simp only [rbOk, Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, fun j d => Nat.le_of_ble_eq_true ?_⟩
  exact getD_ok (p := fun x : Col => Nat.ble x.n 64) (getD_ok (p := fun c : List Col => c.all fun x => Nat.ble x.n 64) h.2 rfl j) rfl d

theorem blkA_eq {K : RB} (h : rbOk K = true) (nd a j l sx sy : ℕ) (f : ℤ → Bool) :
    blkA K nd a j l sx sy f = f (aE K nd a j l ((2 : ℤ) ^ sx) (2 ^ sy)) := by
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := rbOk_spec h
  simp only [blkA, frc_eq, frcZ_eq, sumN_eq]
  congr 1
  change ((_ : ℕ) : ℤ) - ((_ : ℕ) : ℤ) = _
  have e : ((Nat.mul 1237940039285380274899124224 (Nat.mul (∑ d ∈ range nd, Nat.pow 2 (Nat.mul sx (Nat.add d a))) (∑ e ∈ range nd, Nat.pow 2 (Nat.mul sy (Nat.add e a)))) : ℕ) : ℤ)
      = ∑ d ∈ range nd, ∑ e ∈ range nd, (2 : ℤ) ^ 90 * (((2 : ℤ) ^ sx) ^ (d + a) * ((2 : ℤ) ^ sy) ^ (e + a)) := by
    change ((1237940039285380274899124224 * ((∑ d ∈ range nd, 2 ^ (sx * (d + a))) * (∑ e ∈ range nd, 2 ^ (sy * (e + a)))) : ℕ) : ℤ) = _
    rw [sum_mul_sum]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [pow_mul, pow_mul]
  rw [e, Nat.cast_sum, ← sum_sub_distrib, aE]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have q := dotQ_eq h1 h2 (C := cl K j d) (C' := cl K l e) (h3 j d)
  change (((dotQ K.w (Nat.pred (Nat.pow 2 K.w)) (Nat.pow 2 (Nat.pred K.w)) (Nat.pow 2 (Nat.mul 2 K.w)) (Nat.sub (Nat.pow 2 (Nat.mul 2 K.w)) (Nat.mul (Nat.pow 2 (Nat.pred K.w)) (Nat.pow 2 (Nat.pred K.w))))
    (cl K j d) (cl K l e)) <<< (sx * (d + a) + sy * (e + a)) : ℕ) : ℤ) - _ = _
  rw [Nat.shiftLeft_eq, Nat.cast_mul, q, Int.cast_id, pow_add, pow_mul, pow_mul]
  push_cast; ring

theorem rootK_eq {R : RD} (h : rdOk R = true) (j l sx sy : ℕ) (u v w Z : ℤ) (f : ℤ → Bool) :
    rootK R j l sx sy u v w Z f = f (Z + rtE R j l ((2 : ℤ) ^ sx) (2 ^ sy) u v w) := by
  simp only [rdOk, Bool.and_eq_true] at h
  simp only [rootK, frc_eq, frcZ_eq, blkA_eq h.1.1.1.2, blkA_eq h.1.1.2, blkA_eq h.1.2, blkA_eq h.2]
  congr 1
  simp only [rtE, rt3, rt2, rtR, rtH, cf, Int.cast_id]
  generalize aE R.K0 3 1 j l ((2 : ℤ) ^ sx) (2 ^ sy) = a0
  generalize aE R.K1 3 0 j l ((2 : ℤ) ^ sx) (2 ^ sy) = a1
  generalize aE R.K2 2 0 j l ((2 : ℤ) ^ sx) (2 ^ sy) = a2
  generalize aE R.K3 1 0 j l ((2 : ℤ) ^ sx) (2 ^ sy) = a3
  change Z + ((2 * R.m * (2 ^ (2 * R.K0.s) * 64000000000000000000000000000000000000) : ℕ) : ℤ) * a0
    + ((2 * R.m * (2 ^ (2 * R.K1.s) * 16000000000000000000000000) : ℕ) : ℤ) * (a1 * (2000000 * w - u * v))
    + ((2 * R.m * (2 ^ (2 * R.K2.s) * 4000000000000) : ℕ) : ℤ) * (a2 * (2 * ((2000000 * w - u * v) * (2000000 * w - u * v)) - (4000000000000 - u * u) * (4000000000000 - v * v)))
    + ((2 * R.m * 2 ^ (2 * R.K3.s) : ℕ) : ℤ) * (a3 * (2 * ((2000000 * w - u * v) * (2 * ((2000000 * w - u * v) * (2000000 * w - u * v)) - (4000000000000 - u * u) * (4000000000000 - v * v)))
      - (4000000000000 - u * u) * (4000000000000 - v * v) * (2000000 * w - u * v))) = _
  push_cast; ring

/-! ### Degree and norm -/
section
variable {n : ℕ}
theorem Bd.sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin n) ℤ} {d : ℕ} {b : ℤ} (h : ∀ i ∈ s, Bd (f i) d b) : Bd (∑ i ∈ s, f i) d (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.zero (n := n) (d := d) le_rfl
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    refine ((h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))).mono le_rfl (le_of_eq ?_)
    push_cast; ring
theorem Bd.xpow (i : ℕ) : ∀ k, Bd (Quad.xv n i ^ k) k 1
  | 0 => by simpa using Bd.int (n := n) 1
  | k + 1 => by rw [pow_succ]; exact ((Bd.xpow i k).mul (Bd.xv i)).mono le_rfl (by norm_num)
theorem dotZ_abs {K : RB} (h : rbOk K = true) (j l d e : ℕ) : |dotZ K.w (cl K j d) (cl K l e)| ≤ 64 * (2 ^ (K.w - 1) * 2 ^ (K.w - 1)) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ (K.w - 1) * 2 ^ (K.w - 1)) fun i _ => ?_).trans ?_)
  · rw [abs_mul]; exact mul_le_mul (dig_abs _ _ _) (dig_abs _ _ _) (abs_nonneg _) (by positivity)
  · rw [card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (min_le_left _ _).trans ((rbOk_spec h).2 j d)
theorem Bd.aE {K : RB} (h : rbOk K = true) {nd a : ℕ} (j l i i' : ℕ) {D : ℕ} (hD : 2 * (nd + a) ≤ D + 2) :
    Bd (Quad.aE K nd a j l (Quad.xv n i) (Quad.xv n i')) D (nd * (nd * (64 * (2 ^ (K.w - 1) * 2 ^ (K.w - 1))))) := by
  have := Bd.sum (range nd) (d := D) (f := fun d => ∑ e ∈ range nd, ((dotZ K.w (cl K j d) (cl K l e) : ℤ) : MvPolynomial (Fin n) ℤ) * (Quad.xv n i ^ (d + a) * Quad.xv n i' ^ (e + a)))
    (b := nd * (64 * (2 ^ (K.w - 1) * 2 ^ (K.w - 1)))) fun d hd => by
      have := Bd.sum (range nd) (d := D) (f := fun e => ((dotZ K.w (cl K j d) (cl K l e) : ℤ) : MvPolynomial (Fin n) ℤ) * (Quad.xv n i ^ (d + a) * Quad.xv n i' ^ (e + a)))
        (b := 64 * (2 ^ (K.w - 1) * 2 ^ (K.w - 1))) fun e he => by
          have h1 := mem_range.1 hd; have h2 := mem_range.1 he
          refine ((Bd.int _).mul ((Bd.xpow i _).mul (Bd.xpow i' _))).mono (by omega) ?_
          rw [mul_one, mul_one]; exact dotZ_abs h j l d e
      rwa [card_range] at this
  rwa [card_range] at this
/-- bound for a root message -/
def rbd : ℤ := 1073152 * 64000000000000000000000000000000000000 * 2 ^ 86
theorem Bd.rtE {R : RD} (h : rdOk R = true) (j l i i' : ℕ) {u v w : MvPolynomial (Fin n) ℤ} (hu : Bd u 1 2000000) (hv : Bd v 1 2000000) (hw : Bd w 1 2000000) :
    Bd (Quad.rtE R j l (Quad.xv n i) (Quad.xv n i') u v w) 6 rbd := by
  simp only [rdOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hm, h0⟩, h1⟩, h2⟩, h3⟩ := h
  have bh : Bd (rtH u v w) 2 8000000000000 := (((Bd.int _).mul hw).mono (d' := 2) (by norm_num) le_rfl).sub (hu.mul hv) |>.mono le_rfl (by norm_num)
  have bc : Bd (((4000000000000 : ℤ)) : MvPolynomial (Fin n) ℤ) 2 4000000000000 := (Bd.int _).mono (by norm_num) (by norm_num)
  have br : Bd (rtR u v) 4 64000000000000000000000000 := ((bc.sub (hu.mul hu)).mul (bc.sub (hv.mul hv))).mono (by norm_num) (by norm_num)
  have b2 : Bd (rt2 u v w) 4 192000000000000000000000000 := (((Bd.int 2).mul (bh.mul bh)).mono (d' := 4) (by norm_num) le_rfl).sub br |>.mono le_rfl (by norm_num)
  have b3 : Bd (rt3 u v w) 6 3584000000000000000000000000000000000000 := (((Bd.int 2).mul (bh.mul b2)).mono (d' := 6) (by norm_num) le_rfl).sub (br.mul bh) |>.mono le_rfl (by norm_num)
  have pw : ∀ {K : RB}, rbOk K = true → (2 : ℤ) ^ (2 * K.s) * (2 ^ (K.w - 1) * 2 ^ (K.w - 1)) ≤ 2 ^ 86 := fun {K} hK => by
    obtain ⟨⟨a, b, c⟩, -⟩ := rbOk_spec hK
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have gen : ∀ {K : RB} (hK : rbOk K = true) {nd a : ℕ} {q : MvPolynomial (Fin n) ℤ} {d1 d2 : ℕ} {c N : ℤ}, 2 * (nd + a) ≤ d1 + 2 → d1 + d2 ≤ 6 → 0 ≤ c → Bd q d2 N →
      Bd (((cf R.m K.s c : ℤ) : MvPolynomial (Fin n) ℤ) * (Quad.aE K nd a j l (Quad.xv n i) (Quad.xv n i') * q)) 6 (8192 * (nd * nd) * (c * N) * 2 ^ 86) := by
    intro K hK nd a q d1 d2 c N e1 e2 hc hq
    refine ((Bd.int _).mul ((Bd.aE hK j l i i' e1).mul hq)).mono (by omega) ?_
    have hN := hq.nonneg
    have hm' : (R.m : ℤ) ≤ 64 := by exact_mod_cast hm
    rw [abs_of_nonneg (by rw [cf]; positivity), cf]
    calc 2 * (R.m : ℤ) * (2 ^ (2 * K.s) * c) * (nd * (nd * (64 * (2 ^ (K.w - 1) * 2 ^ (K.w - 1)))) * N)
        = (R.m : ℤ) * (128 * (nd * nd) * (c * N) * (2 ^ (2 * K.s) * (2 ^ (K.w - 1) * 2 ^ (K.w - 1)))) := by ring
      _ ≤ 64 * (128 * (nd * nd) * (c * N) * 2 ^ 86) := mul_le_mul hm' (mul_le_mul_of_nonneg_left (pw hK) (by positivity)) (by positivity) (by norm_num)
      _ = _ := by ring
  have g0 := gen h0 (nd := 3) (a := 1) (d1 := 6) (q := ((1 : ℤ) : MvPolynomial (Fin n) ℤ)) (c := 64000000000000000000000000000000000000) (by norm_num) (by norm_num) (by norm_num) (Bd.int 1)
  have g1 := gen h1 (nd := 3) (a := 0) (d1 := 4) (c := 16000000000000000000000000) (by norm_num) (by norm_num) (by norm_num) bh
  have g2 := gen h2 (nd := 2) (a := 0) (d1 := 2) (c := 4000000000000) (by norm_num) (by norm_num) (by norm_num) b2
  have g3 := gen h3 (nd := 1) (a := 0) (d1 := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num) b3
  rw [Int.cast_one, mul_one] at g0
  exact (((g0.add g1).add g2).add g3).mono le_rfl (by rw [rbd]; norm_num)
end
end T21.Quad
