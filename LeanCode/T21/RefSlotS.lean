import T21.RefSlotK
import T21.RefCertR
import T21.RefDuel

/-! Soundness of the kernel checks of the scalar inequalities. -/

namespace T21.Ref.Cert
open MvPolynomial Finset Kro
set_option maxRecDepth 100000

section ring
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

def Bx.map (B : Bx R) : Bx S := ⟨f B.Ns, f B.Nr, f B.D, f B.X, f B.H, f B.P, f B.Q⟩

theorem map_dif0 (g b : ℕ) (B : Bx R) : f (dif0 (ringAr R) g b B) = dif0 (ringAr S) g b (B.map f) := by
  simp [dif0, num, Bx.map, map_ofNat f]
theorem map_dif1 (g b : ℕ) (B : Bx R) : f (dif1 (ringAr R) g b B) = dif1 (ringAr S) g b (B.map f) := by
  simp [dif1, num, Bx.map, map_ofNat f]
theorem map_box0 (V g b N w0 w1 : ℕ) (P0 P1 : ℤ) (x y v : R) :
    f (box0 (ringAr R) V g b N w0 w1 P0 P1 x y v) = box0 (ringAr S) V g b N w0 w1 P0 P1 (f x) (f y) (f v) := by
  simp [box0, boxB, map_dif0, num, Bx.map, map_ofNat f]
theorem map_box1 (V g b N w0 w1 : ℕ) (P0 P1 : ℤ) (x y v : R) :
    f (box1 (ringAr R) V g b N w0 w1 P0 P1 x y v) = box1 (ringAr S) V g b N w0 w1 P0 P1 (f x) (f y) (f v) := by
  simp [box1, boxB, map_dif0, map_dif1, num, Bx.map, map_ofNat f]
end ring

/-! ### Degrees and sizes -/

/-- The degrees in the three variables are at most `a`, `b`, `c`, the coefficients have absolute sum at most `M`. -/
def T (a b c : ℕ) (M : ℤ) (F : MvPolynomial (Fin 3) ℤ) : Prop := Bd (fun m => m 0 ≤ a ∧ m 1 ≤ b ∧ m 2 ≤ c) M F

variable {F G : MvPolynomial (Fin 3) ℤ} {a b c a' b' c' : ℕ} {M M' : ℤ}

theorem T.mono (h : T a b c M F) (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : M ≤ M') : T a' b' c' M' F :=
  Bd.mono h (fun _ hm => ⟨hm.1.trans h1, hm.2.1.trans h2, hm.2.2.trans h3⟩) h4
theorem T.add (h : T a b c M F) (k : T a' b' c' M' G) : T (max a a') (max b b') (max c c') (M + M') (F + G) :=
  Bd.add (T.mono h (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) le_rfl)
    (T.mono k (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) le_rfl)
theorem T.sub (h : T a b c M F) (k : T a' b' c' M' G) : T (max a a') (max b b') (max c c') (M + M') (F - G) :=
  Bd.sub (T.mono h (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) le_rfl)
    (T.mono k (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) le_rfl)
theorem T.mul (h : T a b c M F) (k : T a' b' c' M' G) : T (a + a') (b + b') (c + c') (M * M') (F * G) :=
  Bd.mul h k fun _ _ hm hk => ⟨add_le_add hm.1 hk.1, add_le_add hm.2.1 hk.2.1, add_le_add hm.2.2 hk.2.2⟩
theorem T.int (z : ℤ) (h : |z| ≤ M) : T 0 0 0 M ((z : ℤ) : MvPolynomial (Fin 3) ℤ) := by
  rw [show ((z : ℤ) : MvPolynomial (Fin 3) ℤ) = C z by rw [eq_intCast C z]]
  exact Bd.mono (Bd.C z h) (fun m hm => by subst hm; simp) le_rfl
theorem T.num {n : ℕ} (h : (n : ℤ) ≤ M) : T 0 0 0 M (Cert.num (ringAr (MvPolynomial (Fin 3) ℤ)) n) :=
  T.int _ (by rw [show Int.ofNat n = (n : ℤ) from rfl, abs_of_nonneg (Int.natCast_nonneg n)]; exact h)

theorem T.dif0 {B : Bx (MvPolynomial (Fin 3) ℤ)} {g b : ℕ} (hg : g ≤ 100) (h1 : T 0 0 1 (2 ^ 23) B.Ns) (h2 : T 1 0 1 (2 ^ 24) B.Nr)
    (h3 : T 0 0 1 (2 ^ 21) B.D) (h4 : T 1 0 0 2 B.X) (h5 : T 2 1 1 (2 ^ 51) B.H) (h6 : T 2 1 1 (2 ^ 54) B.P)
    (h7 : T 2 1 1 (2 ^ 55) B.Q) : T 11 4 10 (2 ^ 413) (dif0 (ringAr _) g b B) := by
  have r2 := h2.mul h2
  have s2 := h1.mul h1
  have r3 := r2.mul h2
  have s3 := s2.mul h1
  have d3 := (h3.mul h3).mul h3
  have x3 := (h4.mul h4).mul h4
  have a := (r2.mul s3).mul (h3.mul h4)
  have c := (r3.mul s2).mul h3
  have hh := h5.mul h5
  have p2 := h6.mul h6
  have hg : (g : ℤ) ≤ 100 := by exact_mod_cast hg
  have n := fun k => T.int (M := 2 ^ 43) _ (dec_le (w := 44) (a := 44) (z := b) (i := k) (by norm_num))
  have m1 := T.num (n := 34359738368) (M := 2 ^ 35) (by norm_num)
  have m2 := T.num (n := Nat.mul 8 (Nat.add 100 (Nat.mul 2 g))) (M := 2400) (by
    change ((8 * (100 + 2 * g) : ℕ) : ℤ) ≤ _; push_cast; linarith)
  have m3 := T.num (n := Nat.add 100 g) (M := 200) (by change ((100 + g : ℕ) : ℤ) ≤ _; push_cast; linarith)
  have m4 := T.num (n := 8) (M := 8) (by norm_num)
  have m5 := T.num (n := g) (M := 100) hg
  have m6 := T.num (n := 1600) (M := 1600) (by norm_num)
  exact (((m1.mul (hh.mul h5)).mul (((((m2.mul h5).mul (a.sub c)).add (m3.mul ((h7.mul c).add (m4.mul (h6.mul (r3.mul d3)))))).sub
      (m5.mul ((h7.mul a).sub (m4.mul ((h6.add h7).mul ((d3.mul x3).mul s3)))))))).sub
    ((m6.mul (r3.mul s3)).mul ((h7.mul ((hh.mul ((((n 0).mul h5).add ((n 2).mul h6)).add ((n 4).mul h7))).add ((n 5).mul (p2.mul h5)))).add
      (p2.mul ((((n 1).mul hh).add ((n 3).mul (h6.mul h5))).add ((n 6).mul p2)))))).mono (by decide) (by decide) (by decide)
    (by decide)

theorem T.dif1 {B : Bx (MvPolynomial (Fin 3) ℤ)} {g b : ℕ} (hg : g ≤ 100) (h1 : T 0 0 1 (2 ^ 23) B.Ns) (h2 : T 1 0 1 (2 ^ 24) B.Nr)
    (h3 : T 0 0 1 (2 ^ 21) B.D) (h4 : T 1 0 0 2 B.X) (h5 : T 2 1 1 (2 ^ 51) B.H) (h6 : T 2 1 1 (2 ^ 54) B.P)
    (h7 : T 2 1 1 (2 ^ 55) B.Q) : T 9 3 9 (2 ^ 359) (dif1 (ringAr _) g b B) := by
  have r2 := h2.mul h2
  have s2 := h1.mul h1
  have r3 := r2.mul h2
  have s3 := s2.mul h1
  have a := (r2.mul s3).mul (h3.mul h4)
  have c := (r3.mul s2).mul h3
  have hh := h5.mul h5
  have hg : (g : ℤ) ≤ 100 := by exact_mod_cast hg
  have n := fun k => T.int (M := 2 ^ 43) _ (dec_le (w := 44) (a := 44) (z := b) (i := k) (by norm_num))
  have m1 := T.num (n := 34359738368) (M := 2 ^ 35) (by norm_num)
  have m3 := T.num (n := Nat.add 100 g) (M := 200) (by change ((100 + g : ℕ) : ℤ) ≤ _; push_cast; linarith)
  have m5 := T.num (n := g) (M := 100) hg
  have m6 := T.num (n := 800) (M := 800) (by norm_num)
  exact (((m1.mul (hh.mul h5)).mul ((m3.mul c).sub (m5.mul a))).sub
    ((m6.mul (r3.mul s3)).mul (h5.mul ((h5.mul ((((n 7).mul h5).add ((n 8).mul h6)).add ((n 9).mul h7))).add
      ((n 10).mul (h6.mul h6)))))).mono (by decide) (by decide) (by decide) (by decide)

/-- The numbers of a box have the expected size. -/
structure Sz (V S w0 w1 : ℕ) (P0 P1 : ℤ) : Prop where
  V : V ≤ 2 ^ 40
  S : S ≤ 2 ^ 21
  w0 : w0 ≤ 64
  w1 : w1 ≤ 64
  P0 : |P0| ≤ 2 ^ 20
  P1 : |P1| ≤ 2 ^ 20

theorem T.boxB {V S w0 w1 : ℕ} {P0 P1 : ℤ} (h : Sz V S w0 w1 P0 P1)
    (k : Bx (MvPolynomial (Fin 3) ℤ) → MvPolynomial (Fin 3) ℤ → MvPolynomial (Fin 3) ℤ) {a b c : ℕ} {M : ℤ}
    (hk : ∀ B l, T 0 0 1 (2 ^ 23) B.Ns → T 1 0 1 (2 ^ 24) B.Nr → T 0 0 1 (2 ^ 21) B.D → T 1 0 0 2 B.X → T 2 1 1 (2 ^ 51) B.H →
      T 2 1 1 (2 ^ 54) B.P → T 2 1 1 (2 ^ 55) B.Q → T 2 1 1 (2 ^ 55) l → T a b c M (k B l)) :
    T a b c M (boxB (ringAr _) V S w0 w1 P0 P1 (X 0) (X 1) (X 2) k) := by
  have x : T 1 0 0 1 (X 0) := Bd.mono (Bd.X 0) (fun m hm => by subst hm; simp) le_rfl
  have y : T 0 1 0 1 (X 1) := Bd.mono (Bd.X 1) (fun m hm => by subst hm; simp) le_rfl
  have v : T 0 0 1 1 (X 2) := Bd.mono (Bd.X 2) (fun m hm => by subst hm; simp) le_rfl
  have hV := h.V
  have hS := h.S
  have hw0 := h.w0
  have hw1 := h.w1
  have o := T.num (n := 1) (M := 1) (by norm_num)
  have ds := o.add v
  have dx := o.add x
  have dy := (T.num (n := 64) (M := 64) (by norm_num)).mul (o.add y)
  have ns := (T.num (n := S) (M := 2 ^ 21) (by exact_mod_cast hS)).add ((T.num (n := Nat.add S 2) (M := 2 ^ 21 + 2) (by
    change ((S + 2 : ℕ) : ℤ) ≤ _; push_cast; exact_mod_cast Nat.add_le_add_right hS 2)).mul v)
  have nr := (T.int P0 h.P0).add ((T.int P1 h.P1).mul x)
  have nw := (T.num (n := w0) (M := 64) (by exact_mod_cast hw0)).add ((T.num (n := w1) (M := 64) (by exact_mod_cast hw1)).mul y)
  have mV := T.num (n := V) (M := 2 ^ 40) (by exact_mod_cast hV)
  have m2 := T.num (n := 2) (M := 2) (by norm_num)
  have dx2 := dx.mul dx
  have ρ2 := nr.mul nr
  have vd := mV.mul dx2
  have nt := nw.mul (vd.sub ρ2)
  have nq := (ρ2.mul dy).add nt
  have xy := dx2.mul dy
  exact hk _ _ (ns.mono (by decide) (by decide) (by decide) (by norm_num))
    (((ns.mul dx).add (nr.mul ds)).mono (by decide) (by decide) (by decide) (by norm_num))
    (((T.num (n := 1048576) (M := 2 ^ 20) (by norm_num)).mul ds).mono (by decide) (by decide) (by decide) (by norm_num))
    (dx.mono (by decide) (by decide) (by decide) (by norm_num))
    (((T.num (n := 2199023255552) (M := 2 ^ 41) (by norm_num)).mul (ds.mul xy)).mono (by decide) (by decide) (by decide) (by norm_num))
    (((m2.mul ((ns.mul nr).mul (dx.mul dy))).sub (ds.mul nt)).mono (by decide) (by decide) (by decide) (by norm_num))
    (((m2.mul ds).mul nq).mono (by decide) (by decide) (by decide) (by norm_num))
    (((m2.mul ds).mul ((mV.mul xy).sub nq)).mono (by decide) (by decide) (by decide) (by norm_num))

theorem T.box0 {V g b S w0 w1 : ℕ} {P0 P1 : ℤ} (hg : g ≤ 100) (h : Sz V S w0 w1 P0 P1) :
    T 11 4 10 (2 ^ 415) (box0 (ringAr _) V g b S w0 w1 P0 P1 (X 0) (X 1) (X 2)) :=
  T.boxB h _ fun _ _ h1 h2 h3 h4 h5 h6 h7 _ => (T.dif0 hg h1 h2 h3 h4 h5 h6 h7).mono le_rfl le_rfl le_rfl (pow_le_pow_right₀ (by norm_num) (by norm_num))
theorem T.box1 {V g b S w0 w1 : ℕ} {P0 P1 : ℤ} (hg : g ≤ 100) (h : Sz V S w0 w1 P0 P1) :
    T 11 4 10 (2 ^ 415) (box1 (ringAr _) V g b S w0 w1 P0 P1 (X 0) (X 1) (X 2)) :=
  T.boxB h _ fun _ _ h1 h2 h3 h4 h5 h6 h7 h8 => ((T.dif0 hg h1 h2 h3 h4 h5 h6 h7).add
    (h8.mul (T.dif1 hg h1 h2 h3 h4 h5 h6 h7))).mono (by decide) (by decide) (by decide) (by decide)

/-! ### Signs of the coefficients -/

def gs : Fin 3 → ℕ := ![1, 12, 60]

theorem nonneg_read {w N : ℕ} (h0 : 0 < w) {z : ℤ} (h : nonneg w N z = true) :
    ∃ Z : ℕ, (Z : ℤ) = z ∧ Z < 2 ^ (w * N) ∧ ∀ s < N, CAP.slot w Z s < 2 ^ (w - 1) := by
  have key : ∀ y : ℤ, Int.rec (motive := fun _ => Bool)
      (fun n => CAP.frcN n fun n => Nat.beq (Nat.land n (Nat.mul (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub w 1))) (CAP.ones w N))) 0 &&
        Nat.beq (Nat.shiftRight n (Nat.mul w N)) 0) (fun _ => false) y = true →
      ∃ Z : ℕ, (Z : ℤ) = y ∧ Z < 2 ^ (w * N) ∧ ∀ s < N, CAP.slot w Z s < 2 ^ (w - 1) := by
    intro y hy
    rcases y with Z | Z
    · change CAP.frcN Z _ = true at hy
      rw [frcN_eq] at hy
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp hy
      have b' : Z < 2 ^ (w * N) := CAP.lt_of_shiftRight_eq_zero (Nat.eq_of_beq_eq_true b)
      refine ⟨Z, rfl, b', ?_⟩
      have a' : Z &&& ((2 ^ w - 2 ^ (w - 1)) * CAP.ones w N) = 0 := Nat.eq_of_beq_eq_true a
      rw [CAP.ones_eq w N h0, ← CAP.packSum_slot w N Z b'] at a'
      exact CAP.slots_lt_of_and_hi w (w - 1) N _ (by omega) (fun s _ => CAP.slot_lt w Z s) a'
    · exact absurd hy Bool.false_ne_true
  exact key _ h

theorem nonneg_sound
 {F : MvPolynomial (Fin 3) ℤ} {w k : ℕ} (hF : T 11 4 10 (2 ^ k) F) (hk : k + 2 ≤ w)
    (h : nonneg w 660 (eval (fun i => (2 : ℤ) ^ (w * gs i)) F) = true) {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ aeval x F := by
  have c : ∀ m : Fin 3 →₀ ℕ, code gs m = m 0 + 12 * m 1 + 60 * m 2 := fun m => by
    rw [code, Fin.sum_univ_three]; simp only [gs, Matrix.cons_val]; ring
  have lt : ∀ m ∈ F.support, code gs m < 660 := fun m hm => by
    obtain ⟨h1, h2, h3⟩ := hF.mem m hm
    rw [c]; omega
  obtain ⟨Z, e, l, s⟩ := nonneg_read (by omega) h
  have p1 : 2 ^ (w - 1) + 2 ^ k ≤ 2 ^ w := by
    have a : 2 ^ k ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have b : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have p2 : 2 * (0 + 2 ^ k) < 2 ^ w := by
    rw [zero_add, ← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine aeval_nonneg (fun m hm => ?_) hx
  have d := digits_read (g := gs) (F := F) (w := w) (N := 660) (c := 0) (T := 2 ^ (w - 1)) (M := 2 ^ k) (Z := Z) lt
    (by exact_mod_cast hF.le) (by rw [e, Nat.cast_zero, zero_mul, add_zero]) l s p1 p2 (lt m hm)
  rw [← dig_eq (g := gs) (P := fun m => m 0 ≤ 11 ∧ m 1 ≤ 4 ∧ m 2 ≤ 10) hF.mem (fun m k h1 h2 e => ?_) (hF.mem m hm), d]
  · push_cast; rw [sub_zero]; exact Int.natCast_nonneg _
  · rw [c, c] at e
    ext i
    fin_cases i
    · show m 0 = k 0; omega
    · show m 1 = k 1; omega
    · show m 2 = k 2; omega

end T21.Ref.Cert
