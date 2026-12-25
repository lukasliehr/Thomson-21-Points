import T21.TwoPack
import T21.TwoPolySound

/-! Soundness of the packed polynomials. -/
noncomputable section
namespace T21.Two

/-- `a` is the packed form of a polynomial with the values `F`. -/
def Rel (X : ℤ) (a : PK) (F : ℝ → ℝ) : Prop :=
  ∃ p : Poly, horI X p = a.v ∧ nrm p ≤ a.b ∧ ∀ x, ev p x = F x

theorem horI_add (X : ℤ) (p q : Poly) : horI X (add p q) = horI X p + horI X q := by
  induction p generalizing q with
  | nil => simp [add, horI]
  | cons a p ih =>
    cases q with
    | nil => simp [add, horI]
    | cons b q => simp only [add, horI, ih]; ring

theorem horI_smul (X c : ℤ) (p : Poly) : horI X (smul c p) = c * horI X p := by
  induction p with
  | nil => simp [smul, horI]
  | cons a p ih => simp only [smul, horI, ih]; ring

theorem horI_mul (X : ℤ) (p q : Poly) : horI X (mul p q) = horI X p * horI X q := by
  induction p with
  | nil => simp [mul, horI]
  | cons a p ih => simp only [mul, horI_add, horI_smul, horI, ih]; ring

theorem nrm_add (p q : Poly) : nrm (add p q) ≤ nrm p + nrm q := by
  induction p generalizing q with
  | nil => simp [add, nrm]
  | cons a p ih =>
    cases q with
    | nil => simp [add, nrm]
    | cons b q => simp only [add, nrm]; have := ih q; have := Int.natAbs_add_le a b; omega

theorem nrm_smul (c : ℤ) (p : Poly) : nrm (smul c p) = c.natAbs * nrm p := by
  induction p with
  | nil => simp [smul, nrm]
  | cons a p ih => simp only [smul, nrm, ih, Int.natAbs_mul]; ring

theorem nrm_mul (p q : Poly) : nrm (mul p q) ≤ nrm p * nrm q := by
  induction p with
  | nil => simp [mul, nrm]
  | cons a p ih =>
    have h := nrm_add (smul a q) (0 :: mul p q)
    rw [nrm_smul] at h
    simp only [mul, nrm] at h ⊢
    simp only [Int.natAbs_zero, zero_add] at h
    nlinarith

variable {X : ℤ} {a b : PK} {F G : ℝ → ℝ}

theorem Rel.add (h : Rel X a F) (g : Rel X b G) : Rel X ((pk X).add a b) fun x => F x + G x := by
  obtain ⟨p, p1, p2, p3⟩ := h
  obtain ⟨q, q1, q2, q3⟩ := g
  exact ⟨Two.add p q, by rw [horI_add, p1, q1]; rfl, (nrm_add p q).trans (Nat.add_le_add p2 q2),
    fun x => by rw [ev_add, p3, q3]⟩

theorem Rel.mul (h : Rel X a F) (g : Rel X b G) : Rel X ((pk X).mul a b) fun x => F x * G x := by
  obtain ⟨p, p1, p2, p3⟩ := h
  obtain ⟨q, q1, q2, q3⟩ := g
  exact ⟨Two.mul p q, by rw [horI_mul, p1, q1]; rfl, (nrm_mul p q).trans (Nat.mul_le_mul p2 q2),
    fun x => by rw [ev_mul, p3, q3]⟩

theorem Rel.smul (c : ℤ) (h : Rel X a F) : Rel X ((pk X).smul c a) fun x => c * F x := by
  obtain ⟨p, p1, p2, p3⟩ := h
  exact ⟨Two.smul c p, by rw [horI_smul, p1]; rfl, by rw [nrm_smul]; exact Nat.mul_le_mul_left _ p2,
    fun x => by rw [ev_smul, p3]⟩

theorem Rel.of (X : ℤ) (p : Poly) : Rel X ((pk X).of p) (ev p) := ⟨p, rfl, le_rfl, fun _ => rfl⟩

theorem Rel.congr (h : Rel X a F) (e : ∀ x, F x = G x) : Rel X a G := by
  obtain ⟨p, p1, p2, p3⟩ := h
  exact ⟨p, p1, p2, fun x => (p3 x).trans (e x)⟩

/-- Evaluation at a real point. -/
def at' (x : ℝ) : Ops ℝ where
  add := (· + ·)
  mul := (· * ·)
  smul c a := c * a
  of p := ev p x

theorem Rel.lin (X : ℤ) (c : List ℤ) (ps : List Poly) :
    Rel X (linO (pk X) c ps) fun x => linO (at' x) c ps := by
  induction c generalizing ps with
  | nil => exact Rel.of X []
  | cons a c ih =>
    cases ps with
    | nil => exact Rel.of X []
    | cons p ps => exact ((Rel.of X p).smul a).add (ih ps)

theorem Rel.hom {A B : PK} (hA : Rel X A F) (hB : Rel X B G) (p : Poly) :
    Rel X (homO (pk X) A B p).1 (fun x => (homO (at' x) (F x) (G x) p).1) ∧
    Rel X (homO (pk X) A B p).2 (fun x => (homO (at' x) (F x) (G x) p).2) := by
  induction p with
  | nil => exact ⟨Rel.of X [], Rel.of X [1]⟩
  | cons c l ih => exact ⟨((hB.mul ih.2).smul c).add (hA.mul ih.1), hB.mul ih.2⟩

theorem homO_at (x A B : ℝ) (p : Poly) {y : ℝ} (h : A = B * y) :
    (homO (at' x) A B p).1 = B ^ p.length * ev p y ∧ (homO (at' x) A B p).2 = B ^ p.length := by
  induction p with
  | nil => simp [homO, at']
  | cons c l ih =>
    obtain ⟨i1, i2⟩ := ih
    constructor
    · have : (homO (at' x) A B (c :: l)).1 =
        c * (B * (homO (at' x) A B l).2) + A * (homO (at' x) A B l).1 := rfl
      rw [this, i1, i2, List.length_cons, ev_cons, h]; ring
    · have : (homO (at' x) A B (c :: l)).2 = B * (homO (at' x) A B l).2 := rfl
      rw [this, i2, List.length_cons]; ring

theorem unp_sound {H : ℤ} (hX : X = 2 * H) (n : ℕ) (p : Poly) (hp : (nrm p : ℤ) < H)
    (h : (unp X H n (horI X p)).2 = true) (x : ℝ) : ev (unp X H n (horI X p)).1 x = ev p x := by
  induction n generalizing p with
  | zero =>
    have z : horI X p = 0 := by simpa [unp] using h
    clear h
    show 0 = ev p x
    induction p with
    | nil => rfl
    | cons c p ih =>
      simp only [nrm, Nat.cast_add, Int.natCast_natAbs] at hp
      have c0 : |c| < H := by have : (0 : ℤ) ≤ nrm p := Int.natCast_nonneg _; omega
      have H0 : 0 < H := (abs_nonneg c).trans_lt c0
      simp only [horI] at z
      have k0 : horI X p = 0 := by
        by_contra hk
        have a1 : 1 ≤ |horI X p| := Int.one_le_abs hk
        have a2 : |c| = X * |horI X p| := by
          have : c = -(X * horI X p) := by linarith
          rw [this, abs_neg, abs_mul, abs_of_pos (by omega : 0 < X)]
        have : X * 1 ≤ X * |horI X p| := mul_le_mul_of_nonneg_left a1 (by omega)
        omega
      have cz : c = 0 := by rw [k0] at z; simpa using z
      rw [ev_cons, ← ih (by have := abs_nonneg c; omega) k0, cz]; simp
  | succ n ih =>
    have H0 : 0 < H := (Int.natCast_nonneg _).trans_lt hp
    cases p with
    | nil =>
      have d0 : (0 + H) % X - H = 0 := by rw [zero_add, Int.emod_eq_of_lt H0.le (by omega)]; ring
      have r := ih [] (by simpa [nrm] using H0)
      simp only [unp, horI, d0, sub_zero, Int.zero_ediv] at h r ⊢
      rw [ev_cons, r h]; simp
    | cons c p =>
      simp only [nrm, Nat.cast_add, Int.natCast_natAbs] at hp
      have c0 : |c| < H := by have : (0 : ℤ) ≤ nrm p := Int.natCast_nonneg _; omega
      have c1 := abs_lt.mp c0
      have d0 : (horI X (c :: p) + H) % X - H = c := by
        rw [horI, show c + X * horI X p + H = c + H + X * horI X p by ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]; ring
      have q0 : (horI X (c :: p) - c) / X = horI X p := by
        rw [horI, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by omega)]
      have r := ih p (by have := abs_nonneg c; omega)
      simp only [unp, d0, q0] at h ⊢
      rw [ev_cons, r h, ev_cons]

theorem Rel.unp {H : ℤ} (hX : X = 2 * H) (h : Rel X a F) (hs : small H a = true) (n : ℕ)
    (ok : (unp X H n a.v).2 = true) (x : ℝ) : ev (Two.unp X H n a.v).1 x = F x := by
  obtain ⟨p, p1, p2, p3⟩ := h
  have s : (a.b : ℤ) < H := by simpa [small] using hs
  rw [← p1] at ok ⊢
  rw [unp_sound hX n p (lt_of_le_of_lt (by exact_mod_cast p2) s) ok, p3]

theorem Rel.zero {H : ℤ} (hX : X = 2 * H) (h : Rel X a F) (hs : small H a = true) (z : a.v = 0)
    (x : ℝ) : F x = 0 := by
  have := h.unp hX hs 0 (by simp [Two.unp, z]) x
  simpa [Two.unp] using this.symm

theorem Rel.pos {H : ℤ} (hX : X = 2 * H) (h : Rel X a F) {n : ℕ} (hs : posPK X H n a = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < F x := by
  simp only [posPK, Bool.and_eq_true] at hs
  rw [← h.unp hX hs.1 n hs.2.1]
  exact ev_pos hs.2.2 hx

theorem posCutsK_sound {H : ℤ} (hX : X = 2 * H) (n : ℕ) (p : Poly) {d : ℤ} (hd : 0 < d) (a : ℤ)
    (l : List ℤ) (h : posCutsK X H n p d a l = true) {x : ℝ} (h0 : (a : ℝ) ≤ d * x)
    (h1 : d * x ≤ last a l) : 0 < ev p x := by
  have d0 : (0 : ℝ) < d := Int.cast_pos.mpr hd
  induction l generalizing a with
  | nil =>
    have e : (a : ℝ) = d * x := le_antisymm h0 h1
    have k := (Rel.hom (Rel.of X [a]) (Rel.of X [d]) p).1.pos hX h le_rfl
    rw [(homO_at 0 _ _ p (y := x) (by simp [e])).1] at k
    simp only [ev_cons, ev_nil, mul_zero, add_zero] at k
    exact pos_of_mul_pos_right k (by positivity)
  | cons b l ih =>
    simp only [posCutsK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hp, hl⟩ := h
    rcases lt_or_ge (d * x) (b : ℝ) with g | g
    · have hy : 0 ≤ (d * x - a) / (b - d * x) := div_nonneg (by linarith) (by linarith)
      have k := (Rel.hom (Rel.of X [a, b]) (Rel.of X [d, d]) p).1.pos hX hp hy
      rw [(homO_at _ _ _ p (y := x) (by
        have : (b : ℝ) - d * x ≠ 0 := by linarith
        simp only [ev_cons, ev_nil]; field_simp; ring)).1] at k
      have q : 0 < ev [d, d] ((d * x - a) / (b - d * x)) := by
        simp only [ev_cons, ev_nil]; positivity
      exact pos_of_mul_pos_right k (by positivity)
    · exact ih b hl g h1

theorem Rel.posOn {H : ℤ} (hX : X = 2 * H) (h : Rel X a F) {n : ℕ} {d c : ℤ} {l : List ℤ}
    (hd : 0 < d) (hs : posOn X H n a d c l = true) {x : ℝ} (h0 : (c : ℝ) ≤ d * x)
    (h1 : d * x ≤ last c l) : 0 < F x := by
  simp only [Two.posOn, Bool.and_eq_true] at hs
  rw [← h.unp hX hs.1 n hs.2.1]
  exact posCutsK_sound hX _ _ hd c l hs.2.2 h0 h1

end T21.Two
