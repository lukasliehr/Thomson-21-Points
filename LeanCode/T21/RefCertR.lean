import T21.RefCertB
import T21.RefCertC

/-! From the kernel checks of the pair polynomials to estimates over the real numbers. -/

namespace T21.Ref.Cert
open MvPolynomial Finset Kro
set_option maxRecDepth 100000

variable {n : ℕ}

theorem digits_read {g : Fin n → ℕ} {F : MvPolynomial (Fin n) ℤ} {w N c T M Z : ℕ} (hN : ∀ m ∈ F.support, code g m < N)
    (hM : nrm F ≤ M) (hZ : (Z : ℤ) = eval (fun i => (2 : ℤ) ^ (w * g i)) F + c * CAP.packSum w N fun _ => 1)
    (hl : Z < 2 ^ (w * N)) (hs : ∀ s < N, CAP.slot w Z s < T) (h1 : T + M ≤ 2 ^ w) (h2 : 2 * (c + M) < 2 ^ w) {t : ℕ}
    (ht : t < N) : dig g F t = (CAP.slot w Z t : ℤ) - c := by
  have e : Z + M * CAP.packSum w N (fun _ => 1) = CAP.packSum w N fun s => CAP.slot w Z s + M := by
    rw [CAP.packSum_add_const, CAP.packSum_slot w N Z hl]
  have a := slot_kro w g F (N := N) (O := c + M) (Z := Z + M * CAP.packSum w N fun _ => 1) hN (hM.trans (by push_cast; omega))
    h2 (by push_cast; rw [hZ]; push_cast; ring) ht
  rw [e, CAP.slot_packSum w N _ (fun s hs' => by have := hs s hs'; omega) t ht] at a
  push_cast at a
  linarith

theorem small_read {w t N : ℕ} (hw : t ≤ w) (h0 : 0 < w) {z : ℤ} (h : small w t N z = true) :
    ∃ Z : ℕ, (Z : ℤ) = z + ((2 ^ (t - 1) : ℕ) : ℤ) * (CAP.packSum w N fun _ => 1 : ℕ) ∧ Z < 2 ^ (w * N) ∧
      ∀ s < N, CAP.slot w Z s < 2 ^ t := by
  have key : ∀ y : ℤ, Int.rec (motive := fun _ => Bool)
      (fun n => CAP.frcN n fun n => Nat.beq (Nat.land n (Nat.mul (Nat.sub (Nat.pow 2 w) (Nat.pow 2 t)) (CAP.ones w N))) 0 &&
        Nat.beq (Nat.shiftRight n (Nat.mul w N)) 0) (fun _ => false) y = true →
      ∃ Z : ℕ, (Z : ℤ) = y ∧ Z < 2 ^ (w * N) ∧ ∀ s < N, CAP.slot w Z s < 2 ^ t := by
    intro y hy
    rcases y with Z | Z
    · change CAP.frcN Z _ = true at hy
      rw [frcN_eq] at hy
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp hy
      have b' : Z < 2 ^ (w * N) := CAP.lt_of_shiftRight_eq_zero (Nat.eq_of_beq_eq_true b)
      refine ⟨Z, rfl, b', ?_⟩
      have a' : Z &&& ((2 ^ w - 2 ^ t) * CAP.ones w N) = 0 := Nat.eq_of_beq_eq_true a
      rw [CAP.ones_eq w N h0, ← CAP.packSum_slot w N Z b'] at a'
      exact CAP.slots_lt_of_and_hi w t N _ hw (fun s _ => CAP.slot_lt w Z s) a'
    · exact absurd hy Bool.false_ne_true
  obtain ⟨Z, a, b, c⟩ := key _ h
  refine ⟨Z, ?_, b, c⟩
  rw [a, ← CAP.ones_eq w N h0]
  rfl

/-- The code is injective on the monomials of the degrees two to four, with values below `N`. -/
structure Good (g : Fin n → ℕ) (N : ℕ) : Prop where
  inj : ∀ m k : Fin n →₀ ℕ, (2 ≤ m.degree ∧ m.degree ≤ 4) → (2 ≤ k.degree ∧ k.degree ≤ 4) → code g m = code g k → m = k
  lt : ∀ m : Fin n →₀ ℕ, (2 ≤ m.degree ∧ m.degree ≤ 4) → code g m < N

theorem aeval_small {g : Fin n → ℕ} {N w t : ℕ} (hg : Good g N) {F : MvPolynomial (Fin n) ℤ} {M : ℕ} (hF : B 2 4 M F)
    (h1 : 1 ≤ t) (h2 : t < w) (h3 : 4 * M < 2 ^ w) (h4 : 8 * 2 ^ (t - 1) ≤ 2 ^ w)
    (h : small w t N (eval (fun i => (2 : ℤ) ^ (w * g i)) F) = true) {x : Fin n → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1)
    (hx : ∀ i, |x i| ≤ ρ) : |aeval x F| ≤ N * 2 ^ (t - 1) * ρ ^ 2 := by
  obtain ⟨Z, e, l, s⟩ := small_read h2.le (by omega) h
  have t2 : 2 ^ t = 2 * 2 ^ (t - 1) := CAP.two_pow_pred h1
  have c : ∀ m ∈ F.support, |coeff m F| ≤ 2 ^ (t - 1) := fun m hm => by
    have hm4 := (hF.mem m hm)
    rw [← dig_eq (g := g) (P := fun m => 2 ≤ m.degree ∧ m.degree ≤ 4) (fun m hm => (hF.mem m hm)) hg.inj hm4,
      digits_read (T := 2 ^ t) (M := M) (fun m hm => hg.lt m (hF.mem m hm)) hF.le e l s (by omega) (by omega) (hg.lt m hm4), abs_le]
    have a := s _ (hg.lt m hm4)
    generalize CAP.slot w Z (code g m) = y at a ⊢
    rw [t2] at a
    have q : ((2 ^ (t - 1) : ℕ) : ℤ) = 2 ^ (t - 1) := by push_cast; rfl
    rw [← q]
    generalize 2 ^ (t - 1) = r at a ⊢
    constructor <;> omega
  have card : F.support.card ≤ N := by
    have := card_le_card_of_injOn (s := F.support) (t := range N) (code g) (fun m hm => mem_range.mpr (hg.lt m (hF.mem m hm)))
      fun m hm k hk e => hg.inj m k (hF.mem m hm) (hF.mem k hk) e
    rwa [card_range] at this
  rw [aeval_def, eval₂_eq']
  calc |∑ m ∈ F.support, algebraMap ℤ ℝ (coeff m F) * ∏ i, x i ^ m i|
      ≤ ∑ m ∈ F.support, |algebraMap ℤ ℝ (coeff m F) * ∏ i, x i ^ m i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ F.support, 2 ^ (t - 1) * ρ ^ 2 := by
        refine sum_le_sum fun m hm => ?_
        rw [abs_mul]
        have a : |algebraMap ℤ ℝ (coeff m F)| ≤ 2 ^ (t - 1) := by
          have := c m hm
          rw [algebraMap_int_eq, eq_intCast, ← Int.cast_abs]
          exact_mod_cast this
        have b : |∏ i, x i ^ m i| ≤ ρ ^ 2 := by
          rw [abs_prod]
          calc ∏ i, |x i ^ m i| ≤ ∏ i, ρ ^ m i := prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
            _ = ρ ^ m.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
            _ ≤ ρ ^ 2 := pow_le_pow_of_le_one h0 hρ (hF.mem m hm).1
        exact mul_le_mul a b (abs_nonneg _) (by positivity)
    _ = F.support.card * (2 ^ (t - 1) * ρ ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * 2 ^ (t - 1) * ρ ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

def g6 : Fin 6 → ℕ := ![17, 36, 44, 75, 193, 269]
def g3 : Fin 3 → ℕ := ![1, 5, 25]

/-- The exponents of the monomial with a given code. -/
def tab : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060100000000000b00000000000000000000060020000000000000000000000000000000000000000000000000000000000000000000000000000000001800100000000000000000000000000000000000000000000000000000000000000000000000060001120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044100000000000400000000000000000000044020000000000000000000000000000000000000000000000000000000000000000000000000000000001100100000000000000000000000000000000000000000000000000000000000000000000000044000a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028100000000000000000000000000000000028020000000001040000000000000000000000000000000000000000000000000000000000000000000000a0010000000000000000000000000000000000000000000000000000000000000004090000002800032000000000000000000004082000000000000000000000000000000000000000000000000000000000000000000000000000000000102010000000000000100800000000000c10000000000000000000100480000000000c02000004080094000000100100000000000000000000000000000000000000000000004010400000000030010000000000000000004002400000000000000000000000000000000000100402490000000c000000000000000000001000824821000200000000000000000000000000000000000000000000000000000000000000000000000040004920100000000000000908000000000000000000000000000000000904800000000000001000024800240000000901000000000000000000000000000000000000000000000024104000000000000000000000000000000024024000000000000000000000000000000000000904008900000000000000000000000000000900808820900200000860000000000000000000000000000000000000000000000000000000000000000024004220100000000000000208000000000000000000000000000000000204800000000021100900008800000000000201000000000021020000000000000000000000000000000008104000000000000000000000000000000008024000000000840100000000000000828000000204000000000000000000000000824800000200800000200221000160000000821000000000000000000000000000000000000000000000020904000008004000020300000000000000020824000000000000020220000000000000000000824005100200020140000000000000000000820805020820220060000000000808100000000000000000000000000000000804900000000000000000020804140100000801120200128000000000000000000000000000020120124820108000000000820005000000020040121020028000000000000000000000000000000000000804104904000000000000004300000000000800904824800300000000004220000000000000020100124000000000004140000000000000020020120820008120204060080000000108100000000000000000000000000000000104900000000000000800104804000000000101104200000000000000000000000000000000004120000004108000001900120000000000004040000004028000001820000000000000000000000000000104100000000000000000000000000000000100900000100300000060100000000000000048004100000000000000000000000000000044804020000004008000001800000000000041000000000000000000000000000000000000000000000001104100100000000000b00000000000000001024000000000000000a2000000000000000000004400000000000094000000000000000000004080000004020086000000000002810000000000000001000000000000000002490000000000000000c801004000000000021100a0000000000000900000000000000000000092000000090800580000004000030400000084000000082800200000000000022400000000000000000002410000000000014400c000000000000000020900000020300064008800000008200000000000900000000000005000000004a0000000000082000000080800180000000120020400000000000000000000000000000000012400000010c00000000002010000000000004400800002c000000000000000000000000000004800000004200000000000000000000000001000000000a0000000040000000000000000000000000000010400000000000000000000000000000000002400000000c0000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def tabRow (a b : ℕ) : Bool :=
  (List.range 5).all fun c => (List.range 5).all fun d => (List.range 5).all fun e => (List.range 5).all fun f =>
    Nat.blt 4 (a + b + c + d + e + f) || Nat.blt (a + b + c + d + e + f) 2 ||
      Nat.beq ((tab >>> (18 * (17 * a + 36 * b + 44 * c + 75 * d + 193 * e + 269 * f))) % 262144)
        (a + 8 * b + 64 * c + 512 * d + 4096 * e + 32768 * f)
theorem tab_chk : ((List.range 5).all fun a => (List.range 5).all fun b => tabRow a b) = true := by decide +kernel

theorem tab_ok (a b c d e f : ℕ) (h1 : 2 ≤ a + b + c + d + e + f) (h2 : a + b + c + d + e + f ≤ 4) :
    (tab >>> (18 * (17 * a + 36 * b + 44 * c + 75 * d + 193 * e + 269 * f))) % 262144
      = a + 8 * b + 64 * c + 512 * d + 4096 * e + 32768 * f := by
  have t := tab_chk
  simp only [tabRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at t
  rcases t a (by omega) b (by omega) c (by omega) d (by omega) e (by omega) f (by omega) with (h | h) | h
  · omega
  · omega
  · exact h

theorem oct {x y E : ℕ} (h : x < 8) (e : x + 8 * y = E) : x = E % 8 ∧ y = E / 8 := by omega

theorem oct6 {x y z t v w E : ℕ} (h : x + y + z + t + v + w ≤ 4) (e : x + 8 * y + 64 * z + 512 * t + 4096 * v + 32768 * w = E) :
    x = E % 8 ∧ y = E / 8 % 8 ∧ z = E / 8 / 8 % 8 ∧ t = E / 8 / 8 / 8 % 8 ∧ v = E / 8 / 8 / 8 / 8 % 8 ∧ w = E / 8 / 8 / 8 / 8 / 8 := by
  have a1 := oct (x := x) (y := y + 8 * (z + 8 * (t + 8 * (v + 8 * w)))) (E := E) (by omega) (by omega)
  have a2 := oct (by omega) a1.2
  have a3 := oct (by omega) a2.2
  have a4 := oct (by omega) a3.2
  have a5 := oct (by omega) a4.2
  exact ⟨a1.1, a2.1, a3.1, a4.1, a5.1, a5.2⟩

theorem good6 : Good g6 1077 := by
  have d : ∀ m : Fin 6 →₀ ℕ, m.degree = m 0 + m 1 + m 2 + m 3 + m 4 + m 5 := fun m => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_six]
  have c : ∀ m : Fin 6 →₀ ℕ, code g6 m = 17 * m 0 + 36 * m 1 + 44 * m 2 + 75 * m 3 + 193 * m 4 + 269 * m 5 := fun m => by
    rw [code, Fin.sum_univ_six]; simp only [g6, Matrix.cons_val]; ring
  have r : ∀ m : Fin 6 →₀ ℕ, (2 ≤ m.degree ∧ m.degree ≤ 4) → (tab >>> (18 * code g6 m)) % 262144
      = m 0 + 8 * m 1 + 64 * m 2 + 512 * m 3 + 4096 * m 4 + 32768 * m 5 := fun m hm => by
    rw [d] at hm
    rw [c]
    exact tab_ok _ _ _ _ _ _ hm.1 hm.2
  refine ⟨fun m k hm hk e => ?_, fun m hm => ?_⟩
  · have a := r m hm
    rw [e, r k hk] at a
    rw [d] at hm hk
    generalize hE : k 0 + 8 * k 1 + 64 * k 2 + 512 * k 3 + 4096 * k 4 + 32768 * k 5 = E at a
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := oct6 hm.2 a.symm
    obtain ⟨q0, q1, q2, q3, q4, q5⟩ := oct6 hk.2 hE
    ext i
    fin_cases i
    · exact p0.trans q0.symm
    · exact p1.trans q1.symm
    · exact p2.trans q2.symm
    · exact p3.trans q3.symm
    · exact p4.trans q4.symm
    · exact p5.trans q5.symm
  · rw [d] at hm; rw [c]; omega

theorem good3 : Good g3 101 := by
  have d : ∀ m : Fin 3 →₀ ℕ, m.degree = m 0 + m 1 + m 2 := fun m => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  have c : ∀ m : Fin 3 →₀ ℕ, code g3 m = m 0 + 5 * m 1 + 25 * m 2 := fun m => by
    rw [code, Fin.sum_univ_three]; simp only [g3, Matrix.cons_val]; ring
  refine ⟨fun m k hm hk e => ?_, fun m hm => ?_⟩
  · rw [c, c] at e
    rw [d] at hm hk
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · rw [d] at hm; rw [c]; omega

/-! ### The checks -/

/-- The sizes of the numbers of a certificate. -/
structure Dat.Ok (D : Dat) : Prop where
  a1 : 1 ≤ D.W.a
  a2 : D.W.a ≤ 60
  k : |D.W.kap| ≤ 2 ^ 20
  r : |D.R2| ≤ 2 ^ 20
  l : |D.la| ≤ 2 ^ 20

variable {D : Dat}

theorem bc37 (z k : ℕ) : BC (pt37 z k) (2 ^ 36) :=
  ⟨dec_le (w := 37) (a := 37) (by norm_num), dec_le (w := 37) (a := 37) (by norm_num), dec_le (w := 37) (a := 37) (by norm_num)⟩
theorem bc_ptD (D : Dat) (i : ℕ) : PtOk (ptD D i) := ⟨bc37 _ _, fun _ => bc37 _ _⟩

/-- The constant of a pair is a slot of 40 bits. -/
theorem pr_c (D : Dat) (i j : ℕ) : (prD D i j).c < 2 ^ 40 := CAP.slot_lt _ _ _

theorem pw_cast (k : ℕ) : pw k = 2 ^ k := by rw [show pw k = ((2 ^ k : ℕ) : ℤ) from rfl]; push_cast; rfl

/-- The six numbers of two points. -/
def six (u v : V3 ℝ) : Fin 6 → ℝ := ![u.x, u.y, u.z, v.x, v.y, v.z]
def three (u : V3 ℝ) : Fin 3 → ℝ := ![u.x, u.y, u.z]

theorem mix_sound (hD : D.Ok) {i j : ℕ} (h : mixOk D i j = true) {u v : V3 ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx : ∀ k, |six u v k| ≤ ρ) : |hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) u v| ≤ 1077 * 2 ^ 144 * ρ ^ 2 := by
  let U : V3 (MvPolynomial (Fin 6) ℤ) := ⟨X 0, X 1, X 2⟩
  let V : V3 (MvPolynomial (Fin 6) ℤ) := ⟨X 3, X 4, X 5⟩
  have hU : BV U := ⟨B.var _, B.var _, B.var _⟩
  have hV : BV V := ⟨B.var _, B.var _, B.var _⟩
  have b := hU.hP (hc := pr_c D i j) (W := D.W) (e := prD D i j) hD.a1 hD.a2 hD.k hV (bc_ptD D i) (bc_ptD D j)
  have e : hP intAr D.W (ptD D i) (ptD D j) (prD D i j) (at3 216 17 36 44) (at3 216 75 193 269)
      = eval (fun i => (2 : ℤ) ^ (216 * g6 i)) (hP (ringAr _) D.W (ptD D i) (ptD D j) (prD D i j) U V) := by
    rw [intAr_eq, map_hP]
    congr 1 <;> simp [V3.map, at3, U, V, g6, pw_cast]
  have r : hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) u v
      = aeval (six u v) (hP (ringAr _) D.W (ptD D i) (ptD D j) (prD D i j) U V) := by
    have := map_hP (aeval (six u v) : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] ℝ).toRingHom D.W (ptD D i) (ptD D j) (prD D i j) U V
    refine Eq.trans ?_ this.symm
    congr 1 <;> simp [V3.map, U, V, six]
  rw [r]
  have hk : small 216 145 1077 _ = true := h
  rw [e] at hk
  have := aeval_small (t := 145) (w := 216) good6 (M := 2 ^ 207) (by exact_mod_cast b) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk h0 h1 hx
  simpa using this

theorem one_sound (hD : D.Ok) {i : ℕ} (h : oneOk D i = true) {u : V3 ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx : ∀ k, |three u k| ≤ ρ) : |onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i u| ≤ 101 * 2 ^ 144 * ρ ^ 2 := by
  let U : V3 (MvPolynomial (Fin 3) ℤ) := ⟨X 0, X 1, X 2⟩
  have hU : BV U := ⟨B.var _, B.var _, B.var _⟩
  have b := hU.onP (W := D.W) hD.a1 hD.a2 hD.k (bc_ptD D) (R2 := D.R2) (la := D.la) hD.r hD.l (E := prD D) (pr_c D) (diD D) i
  have e : onP intAr D.W D.R2 D.la (ptD D) (prD D) (diD D) i (at3 216 1 5 25)
      = eval (fun i => (2 : ℤ) ^ (216 * g3 i)) (onP (ringAr _) D.W D.R2 D.la (ptD D) (prD D) (diD D) i U) := by
    rw [intAr_eq, map_onP]
    congr 1
    simp [V3.map, at3, U, g3, pw_cast]
  have r : onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i u = aeval (three u) (onP (ringAr _) D.W D.R2 D.la (ptD D) (prD D) (diD D) i U) := by
    have := map_onP (aeval (three u) : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] ℝ).toRingHom D.W D.R2 D.la (ptD D) (prD D) (diD D) i U
    refine Eq.trans ?_ this.symm
    congr 1
    simp [V3.map, U, three]
  rw [r]
  have hk : small 216 145 101 _ = true := h
  rw [e] at hk
  have := aeval_small (t := 145) (w := 216) good3 (M := 2 ^ 210) (by exact_mod_cast b) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk h0 h1 hx
  simpa using this

end T21.Ref.Cert
