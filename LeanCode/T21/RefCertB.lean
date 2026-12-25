import T21.RefCertS

/-! Degrees and sizes of the coefficients of the kernel polynomials. -/

namespace T21.Ref.Cert
open MvPolynomial Finset Kro

variable {n : ℕ}

/-- The degrees of the monomials are between `lo` and `hi`, the coefficients have absolute sum at most `M`. -/
def B (lo hi : ℕ) (M : ℤ) (F : MvPolynomial (Fin n) ℤ) : Prop := Bd (fun m => lo ≤ m.degree ∧ m.degree ≤ hi) M F

variable {F G : MvPolynomial (Fin n) ℤ} {lo hi lo' hi' : ℕ} {M M' : ℤ}

theorem B.mono (h : B lo hi M F) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (h3 : M ≤ M') : B lo' hi' M' F :=
  Bd.mono h (fun _ hm => ⟨h1.trans hm.1, hm.2.trans h2⟩) h3
theorem B.nonneg (h : B lo hi M F) : 0 ≤ M := (nrm_nonneg F).trans h.le
theorem B.add (h : B lo hi M F) (k : B lo' hi' M' G) : B (min lo lo') (max hi hi') (M + M') (F + G) :=
  Bd.add (B.mono h (min_le_left _ _) (le_max_left _ _) le_rfl) (B.mono k (min_le_right _ _) (le_max_right _ _) le_rfl)
theorem B.sub (h : B lo hi M F) (k : B lo' hi' M' G) : B (min lo lo') (max hi hi') (M + M') (F - G) :=
  Bd.sub (B.mono h (min_le_left _ _) (le_max_left _ _) le_rfl) (B.mono k (min_le_right _ _) (le_max_right _ _) le_rfl)
theorem B.mul (h : B lo hi M F) (k : B lo' hi' M' G) : B (lo + lo') (hi + hi') (M * M') (F * G) :=
  Bd.mul h k fun m k hm hk => by
    rw [map_add]
    exact ⟨add_le_add hm.1 hk.1, add_le_add hm.2 hk.2⟩
theorem B.int (z : ℤ) (h : |z| ≤ M) : B 0 0 M ((z : ℤ) : MvPolynomial (Fin n) ℤ) := by
  have e : ((z : ℤ) : MvPolynomial (Fin n) ℤ) = C z := by rw [eq_intCast C z]
  rw [e]
  exact Bd.mono (Bd.C z h) (fun m hm => by subst hm; simp) le_rfl
theorem B.var (i : Fin n) : B 1 1 1 (X i : MvPolynomial (Fin n) ℤ) :=
  Bd.mono (Bd.X i) (fun m hm => by subst hm; simp) le_rfl
theorem B.zero (h : 0 ≤ M) : B lo hi M (0 : MvPolynomial (Fin n) ℤ) := ⟨fun m hm => by simp at hm, by simpa [nrm] using h⟩
theorem B.cast0 (h : 0 ≤ M) : B lo hi M (((0 : ℤ)) : MvPolynomial (Fin n) ℤ) := by rw [Int.cast_zero]; exact B.zero h
theorem B.sum (g : ℕ → MvPolynomial (Fin n) ℤ) (r : ℕ) (h : ∀ k < r, B lo hi M (g k)) :
    B lo hi (r * M) (∑ k ∈ range r, g k) := by
  have := Bd.sum (range r) (M := fun _ => M) (F := g) fun k hk => h k (mem_range.mp hk)
  rwa [sum_const, card_range, nsmul_eq_mul] at this

theorem dec_le {w a z i : ℕ} (ha : 1 ≤ a) : |dec w a z i| ≤ 2 ^ (a - 1) := by
  rw [show (2 : ℤ) ^ (a - 1) = ((2 ^ (a - 1) : ℕ) : ℤ) by push_cast; rfl]
  have e : dec w a z i = ((CAP.slot w z i % 2 ^ a : ℕ) : ℤ) - ((2 ^ (a - 1) : ℕ) : ℤ) := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, ← CAP.mask_eq]; rfl
  have l : CAP.slot w z i % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have t : 2 ^ a = 2 * 2 ^ (a - 1) := CAP.two_pow_pred ha
  rw [e]
  generalize CAP.slot w z i % 2 ^ a = s at l ⊢
  rw [t] at l
  generalize 2 ^ (a - 1) = c at l ⊢
  rw [abs_le]
  constructor <;> omega

theorem B.dots {w a : ℕ} (z : ℕ) (ha : 1 ≤ a) (m : List (MvPolynomial (Fin n) ℤ)) (h0 : 0 ≤ M) (h : ∀ x ∈ m, B lo hi M x) :
    ∀ i, B lo hi (m.length * (2 ^ (a - 1) * M)) (dots (ringAr _) w a z m i) := by
  induction m with
  | nil => intro i; exact B.cast0 (by simp)
  | cons x m ih =>
    intro i
    rw [dots_cons]
    have := ((B.int (n := n) _ (dec_le (w := w) (z := z) (i := i) ha)).mul (h x List.mem_cons_self)).add
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (i + 1))
    refine B.mono this (by omega) (by omega) ?_
    rw [List.length_cons]
    push_cast
    exact le_of_eq (by ring)

/-- The coordinates are variables or zero. -/
def BV (u : V3 (MvPolynomial (Fin n) ℤ)) : Prop := B 1 1 1 u.x ∧ B 1 1 1 u.y ∧ B 1 1 1 u.z
theorem BV.zero : BV (zero3 (ringAr (MvPolynomial (Fin n) ℤ))) := by
  have : B (n := n) 1 1 1 ((ringAr (MvPolynomial (Fin n) ℤ)).int (Int.ofNat 0)) := by
    rw [ar_int, show Int.ofNat 0 = 0 from rfl, Int.cast_zero]; exact B.zero (by norm_num)
  exact ⟨this, this, this⟩

/-- The coordinates of a point of the data. -/
def BC (x : V3 ℤ) (M : ℤ) : Prop := |x.x| ≤ M ∧ |x.y| ≤ M ∧ |x.z| ≤ M

variable {u v : V3 (MvPolynomial (Fin n) ℤ)}

theorem BV.sq3 (h : BV u) : B 2 2 3 (sq3 (ringAr _) u) :=
  (((h.1.mul h.1).add (h.2.1.mul h.2.1)).add (h.2.2.mul h.2.2)).mono (by decide) (by decide) (by norm_num)
theorem BV.bm (h : BV u) : ∀ x ∈ m9 u, B 1 2 1 x := by
  have a : ∀ {F G : MvPolynomial (Fin n) ℤ}, B 1 1 1 F → B 1 1 1 G → B 1 2 1 (F * G) := fun h k =>
    (h.mul k).mono (by decide) (by decide) (by norm_num)
  have b : ∀ {F : MvPolynomial (Fin n) ℤ}, B 1 1 1 F → B 1 2 1 F := fun h => h.mono (by decide) (by decide) le_rfl
  obtain ⟨x, y, z⟩ := h
  simp only [m9, List.forall_mem_cons]
  exact ⟨b x, b y, b z, a x x, a x y, a x z, a y y, a y z, a z z, fun _ h => absurd h List.not_mem_nil⟩
theorem BV.bp (h : BV u) (k : BV v) : ∀ x ∈ p9 u v, B 2 2 1 x := by
  have a : ∀ {F G : MvPolynomial (Fin n) ℤ}, B 1 1 1 F → B 1 1 1 G → B 2 2 1 (F * G) := fun h k =>
    (h.mul k).mono (by decide) (by decide) (by norm_num)
  obtain ⟨x, y, z⟩ := h
  obtain ⟨x', y', z'⟩ := k
  simp only [p9, List.forall_mem_cons]
  exact ⟨a x x', a x y', a x z', a y x', a y y', a y z', a z x', a z y', a z z', fun _ h => absurd h List.not_mem_nil⟩

theorem pw_abs (k : ℕ) : |pw k| = 2 ^ k := by
  rw [show pw k = ((2 ^ k : ℕ) : ℤ) from rfl]; push_cast; exact abs_of_pos (by positivity)
theorem cf_le (b i k : ℕ) : |Int.mul (dec 44 44 b i) (pw k)| ≤ 2 ^ 43 * 2 ^ k := by
  change |dec 44 44 b i * pw k| ≤ _
  rw [abs_mul, pw_abs]
  exact mul_le_mul_of_nonneg_right (dec_le (by norm_num)) (by positivity)

theorem BC.dot {x : V3 ℤ} (hx : BC x M) (h : B 1 1 M' u.x ∧ B 1 1 M' u.y ∧ B 1 1 M' u.z) :
    B 1 1 (3 * (M * M')) (dot3 (ringAr _) (cst3 (ringAr _) x) u) :=
  ((((B.int _ hx.1).mul h.1).add ((B.int _ hx.2.1).mul h.2.1)).add ((B.int _ hx.2.2).mul h.2.2)).mono (by decide) (by decide)
    (le_of_eq (by ring))

/-- A sum of four terms of the degrees 0, 1, 2, 2. -/
theorem BV.polP (hu : BV u) (hv : BV v) (b : ℕ) {xi xj : V3 ℤ} (hi : BC xi (2 ^ 36)) (hj : BC xj (2 ^ 36)) :
    B 2 4 (2 ^ 203) (polP (ringAr _) b xi xj u v) := by
  have hs : B 1 1 2 (sub3 (ringAr _) u v).x ∧ B 1 1 2 (sub3 (ringAr _) u v).y ∧ B 1 1 2 (sub3 (ringAr _) u v).z :=
    ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, hu.2.2.sub hv.2.2⟩
  have ha : B 1 1 2 (add3 (ringAr _) u v).x ∧ B 1 1 2 (add3 (ringAr _) u v).y ∧ B 1 1 2 (add3 (ringAr _) u v).z :=
    ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, hu.2.2.add hv.2.2⟩
  have sq : ∀ {w : V3 (MvPolynomial (Fin n) ℤ)}, (B 1 1 2 w.x ∧ B 1 1 2 w.y ∧ B 1 1 2 w.z) → B 2 2 12 (Cert.sq3 (ringAr _) w) :=
    fun h => (((h.1.mul h.1).add (h.2.1.mul h.2.1)).add (h.2.2.mul h.2.2)).mono (by decide) (by decide) (by norm_num)
  have d : ∀ {a b : ℤ}, |a| ≤ 2 ^ 36 → |b| ≤ 2 ^ 36 → |Int.sub a b| ≤ 2 ^ 37 := fun {a b} ha hb =>
    (abs_sub a b).trans (by linarith)
  have hd : BC (sub3 intAr xi xj) (2 ^ 37) := ⟨d hi.1 hj.1, d hi.2.1 hj.2.1, d hi.2.2 hj.2.2⟩
  have p := BC.dot hd hs
  have q := sq hs
  have l := sq ha
  have r := p.mul p
  have c := fun i k => B.int (n := n) _ (cf_le b i k)
  exact (((q.mul ((((c 0 137).add ((c 2 103).mul p)).add ((c 4 137).mul q)).add ((c 5 69).mul r))).add
    (r.mul (((c 1 69).add ((c 3 35).mul p)).add ((c 6 1).mul r)))).add
    (l.mul ((((c 7 136).add ((c 8 102).mul p)).add ((c 9 136).mul q)).add ((c 10 68).mul r)))).mono (by decide) (by decide)
    (by norm_num)

theorem BV.relP (h : BV u) {x : V3 ℤ} (hx : BC x (2 ^ 36)) : B 1 2 (2 ^ 39) (relP (ringAr _) x u) :=
  (((B.int _ (pw_abs 34).le).mul h.sq3).add ((B.int _ (pw_abs 1).le).mul (BC.dot hx h))).mono (by decide) (by decide) (by norm_num)
theorem BV.nuP (h : BV u) (U : ℕ) : B 2 2 (2 ^ 67) (nuP (ringAr _) U u) := by
  rw [Cert.nuP, sqs_eq]
  refine (B.sum _ 3 (M := 9 * 2 ^ 62) fun k _ => ?_).mono le_rfl le_rfl ?_
  · have := B.dots (w := 32) (a := 32) U (by norm_num) [u.x, u.y, u.z] zero_le_one (lo := 1) (hi := 1)
      (by simp only [List.forall_mem_cons]; exact ⟨h.1, h.2.1, h.2.2, fun _ h => absurd h List.not_mem_nil⟩) (3 * k)
    rw [sq]
    exact (this.mul this).mono le_rfl le_rfl (by norm_num)
  · norm_num

theorem BV.cross (h : BV u) {x : V3 ℤ} (hx : BC x (2 ^ 36)) :
    B 1 1 (2 ^ 37) (cross3 (ringAr _) (cst3 (ringAr _) x) u).x ∧ B 1 1 (2 ^ 37) (cross3 (ringAr _) (cst3 (ringAr _) x) u).y ∧
      B 1 1 (2 ^ 37) (cross3 (ringAr _) (cst3 (ringAr _) x) u).z := by
  have c := fun {a b : ℤ} {F G : MvPolynomial (Fin n) ℤ} (ha : |a| ≤ 2 ^ 36) (hb : |b| ≤ 2 ^ 36) (hF : B 1 1 1 F) (hG : B 1 1 1 G) =>
    (((B.int (n := n) a ha).mul hF).sub ((B.int (n := n) b hb).mul hG)).mono (lo' := 1) (hi' := 1) (M' := 2 ^ 37) (by decide)
      (by decide) (by norm_num)
  exact ⟨c hx.2.1 hx.2.2 h.2.2 h.2.1, c hx.2.2 hx.1 h.1 h.2.2, c hx.1 hx.2.1 h.2.1 h.1⟩

/-- The table and the soft vectors are in slots of 37 bits. -/
structure PtOk (p : PtD) : Prop where
  x : BC p.x (2 ^ 36)
  s : ∀ a, BC (p.s a) (2 ^ 36)

theorem BV.so (h : BV u) {p : PtD} (hp : PtOk p) :
    B 1 1 (2 ^ 38) (so3 (ringAr _) p u).x ∧ B 1 1 (2 ^ 38) (so3 (ringAr _) p u).y ∧ B 1 1 (2 ^ 38) (so3 (ringAr _) p u).z :=
  have c := fun a => (BC.dot (hp.s a) h).mono (lo' := 1) (hi' := 1) (M' := 2 ^ 38) le_rfl le_rfl (by norm_num)
  ⟨c 0, c 1, c 2⟩

theorem B.kap {W : Wd} (hK : |W.kap| ≤ 2 ^ 20) (k : ℕ) : B 0 0 (2 ^ 20 * 2 ^ k) ((W.kap * pw k : ℤ) : MvPolynomial (Fin n) ℤ) :=
  B.int _ (by rw [abs_mul, pw_abs]; exact mul_le_mul_of_nonneg_right hK (by positivity))

theorem B.quad (W : Wd) (hW : 1 ≤ W.a) (r : ℕ → ℕ) (g m : List (MvPolynomial (Fin n) ℤ)) (hg : ∀ x ∈ g, B 1 2 1 x)
    (hm : ∀ x ∈ m, B 1 2 1 x) : ∀ i, B 2 4 (m.length * (g.length * 2 ^ (W.a - 1))) (quad (ringAr _) W r g m i) := by
  induction m with
  | nil => intro i; exact B.cast0 (by simp)
  | cons x m ih =>
    intro i
    rw [quad_cons]
    refine (((hm x List.mem_cons_self).mul (B.dots (w := W.w) (r i) hW g zero_le_one hg 0)).add
      (ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (i + 1))).mono (by decide) (by decide) ?_
    rw [List.length_cons]
    push_cast
    exact le_of_eq (by ring)

theorem B.tri (W : Wd) (hW : 1 ≤ W.a) (r : ℕ → ℕ) (m : List (MvPolynomial (Fin n) ℤ))
    (hm : ∀ x ∈ m, B 1 2 1 x) (N : ℕ) (hN : m.length ≤ N) :
    ∀ i, B 2 4 (m.length * (N * 2 ^ (W.a - 1))) (tri (ringAr _) W r m i) := by
  induction m with
  | nil => intro i; exact B.cast0 (by simp)
  | cons x m ih =>
    intro i
    rw [tri_cons]
    refine (((hm x List.mem_cons_self).mul (B.dots (w := W.w) (r i) hW (x :: m) zero_le_one hm 0)).add
      (ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (Nat.le_of_succ_le hN) (i + 1))).mono (by decide) (by decide) ?_
    have : (((x :: m).length : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    have p : (0 : ℤ) < 2 ^ (W.a - 1) := by positivity
    have e : (((x :: m).length : ℕ) : ℤ) = m.length + 1 := by rw [List.length_cons]; push_cast; rfl
    rw [e] at this ⊢
    generalize (2 : ℤ) ^ (W.a - 1) = c at p ⊢
    nlinarith [mul_le_mul_of_nonneg_right this p.le]

variable {W : Wd} {p q : PtD} {e : PrD}

theorem BV.sigP (hu : BV u) (hv : BV v) (y : ℕ) : B 2 2 (2 ^ 96) (sigP (ringAr _) y u v) := by
  rw [sigP_eq]
  refine (B.sum _ 6 (M := 36 * 2 ^ 86) fun k _ => ?_).mono le_rfl le_rfl (by norm_num)
  have := B.dots (w := 44) (a := 44) y (by norm_num) [u.x, u.y, u.z, v.x, v.y, v.z] zero_le_one (lo := 1) (hi := 1)
    (by simp only [List.forall_mem_cons]; exact ⟨hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, fun _ h => absurd h List.not_mem_nil⟩) (261 + 6 * k)
  rw [sq]
  exact (this.mul this).mono le_rfl le_rfl (by norm_num)

theorem BV.winP (hu : BV u) (hv : BV v) {c : ℕ} (hc : c < 2 ^ 40) {xi xj : V3 ℤ} (hi : BC xi (2 ^ 36)) (hj : BC xj (2 ^ 36)) :
    B 0 2 (2 ^ 107) (winP (ringAr _) c xi xj u v) := by
  have hs : B 1 1 2 (sub3 (ringAr _) u v).x ∧ B 1 1 2 (sub3 (ringAr _) u v).y ∧ B 1 1 2 (sub3 (ringAr _) u v).z :=
    ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, hu.2.2.sub hv.2.2⟩
  have q : B 2 2 12 (Cert.sq3 (ringAr _) (sub3 (ringAr _) u v)) :=
    (((hs.1.mul hs.1).add (hs.2.1.mul hs.2.1)).add (hs.2.2.mul hs.2.2)).mono (by decide) (by decide) (by norm_num)
  have d : ∀ {a b : ℤ}, |a| ≤ 2 ^ 36 → |b| ≤ 2 ^ 36 → |Int.sub a b| ≤ 2 ^ 37 := fun {a b} ha hb =>
    (abs_sub a b).trans (by linarith)
  have hd : BC (sub3 intAr xi xj) (2 ^ 37) := ⟨d hi.1 hj.1, d hi.2.1 hj.2.1, d hi.2.2 hj.2.2⟩
  have p := BC.dot hd hs
  have hc : |Int.mul (Int.ofNat c) (pw 65)| ≤ 2 ^ 105 := by
    change |(c : ℤ) * pw 65| ≤ _
    rw [abs_mul, pw_abs, Nat.abs_cast]
    have : (c : ℤ) ≤ 2 ^ 40 := by exact_mod_cast hc.le
    calc (c : ℤ) * 2 ^ 65 ≤ 2 ^ 40 * 2 ^ 65 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by norm_num
  exact (((B.int _ hc).sub ((B.int _ (pw_abs 66).le).mul p)).sub ((B.int _ (pw_abs 99).le).mul q)).mono (by decide) (by decide) (by norm_num)

theorem BV.zP (hc : e.c < 2 ^ 40) (hW : 1 ≤ W.a) (hW' : W.a ≤ 60) (hK : |W.kap| ≤ 2 ^ 20) (hu : BV u) (hv : BV v) (hp : PtOk p) (hq : PtOk q) :
    B 2 4 (2 ^ 205) (zP (ringAr _) W p q e u v) := by
  rw [zP_eq]
  have i := fun k => B.int (n := n) (pw k) (pw_abs k).le
  have cu := hu.cross hp.x
  have su := hu.so hp
  have cv := hv.cross hq.x
  have sv := hv.so hq
  have uv := hu.bp hv
  have mem : ∀ x ∈ m9 u ++ (m9 v ++ p9 u v), B 1 2 1 x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hu.bm x h
    · rcases List.mem_append.mp h with h | h
      · exact hv.bm x h
      · exact (uv x h).mono (by decide) le_rfl le_rfl
  have s : B 2 4 (2 ^ 100) (sqs (ringAr _) 44 e.y 27 9 (m9 u ++ (m9 v ++ p9 u v))) := by
    rw [sqs_eq]
    refine (B.sum _ 9 (M := 2 ^ 96) fun k _ => ?_).mono le_rfl le_rfl (by norm_num)
    have := B.dots (w := 44) (a := 44) e.y (by norm_num) _ zero_le_one mem (27 * k)
    rw [sq]
    exact (this.mul this).mono le_rfl le_rfl (by simp only [List.length_append, m9, p9, List.length_cons, List.length_nil]; norm_num)
  have d := fun i => B.dots (w := 44) (a := 44) e.y (by norm_num) _ zero_le_one uv i
  have k := B.quad W hW e.k (m9 v) (m9 u) hv.bm hu.bm 0
  have pa : (2 : ℤ) ^ (W.a - 1) ≤ 2 ^ 59 := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (((((hu.polP hv e.b hp.x hq.x).add ((i 123).mul (((hu.nuP p.u).mul hv.sq3).add ((hv.nuP q.u).mul hu.sq3)))).add
    ((i 123).mul (((cu.1.mul cv.1).add (cu.2.1.mul cv.2.1)).add (cu.2.2.mul cv.2.2)))).add
    ((B.kap hK 84).mul (((su.1.mul sv.1).add (su.2.1.mul sv.2.1)).add (su.2.2.mul sv.2.2)))).sub
    ((((i 99).mul s).add ((i 103).mul (((hu.relP hp.x).mul (d 243)).add ((hv.relP hq.x).mul (d 252))))).add
      (((i 137).mul k).add ((hu.winP hv hc hp.x hq.x).mul (hu.sigP hv e.y))))).mono (by decide) (by decide) ?_
  simp only [m9, p9, List.length_cons, List.length_nil]
  push_cast
  linarith

theorem BV.hP (hc : e.c < 2 ^ 40) (hW : 1 ≤ W.a) (hW' : W.a ≤ 60) (hK : |W.kap| ≤ 2 ^ 20) (hu : BV u) (hv : BV v) (hp : PtOk p) (hq : PtOk q) :
    B 2 4 (2 ^ 207) (hP (ringAr _) W p q e u v) := by
  rw [hP_eq]
  exact (((hu.zP hc hW hW' hK hv hp hq).sub (hu.zP hc hW hW' hK BV.zero hp hq)).sub (BV.zero.zP hc hW hW' hK hv hp hq)).mono le_rfl le_rfl
    (by norm_num)

theorem BV.ptP (hW : 1 ≤ W.a) (hW' : W.a ≤ 60) (hK : |W.kap| ≤ 2 ^ 20) (hu : BV u) (hp : PtOk p) {R2 la : ℤ} (h1 : |R2| ≤ 2 ^ 20)
    (h2 : |la| ≤ 2 ^ 20) (k : ℕ → ℕ) : B 2 4 (2 ^ 205) (ptP (ringAr _) W R2 la p k u) := by
  rw [ptP_eq]
  have i := fun k => B.int (n := n) (pw k) (pw_abs k).le
  have cu := hu.cross hp.x
  have su := hu.so hp
  have r := hu.relP hp.x
  have t := B.tri W hW k (m9 u) hu.bm 9 le_rfl 0
  have pa : (2 : ℤ) ^ (W.a - 1) ≤ 2 ^ 59 := pow_le_pow_right₀ (by norm_num) (by omega)
  have j := fun {a : ℤ} (ha : |a| ≤ 2 ^ 20) (k : ℕ) => B.int (n := n) (M := 2 ^ 20 * 2 ^ k) (a * pw k) (by
    rw [abs_mul, pw_abs]; exact mul_le_mul_of_nonneg_right ha (by positivity))
  refine (((((i 122).mul ((r.mul r).add (((cu.1.mul cu.1).add (cu.2.1.mul cu.2.1)).add (cu.2.2.mul cu.2.2)))).add
    ((hu.nuP p.u).mul (((i 123).mul hu.sq3).sub (j h1 107)))).add
    ((B.kap hK 83).mul (((su.1.mul su.1).add (su.2.1.mul su.2.1)).add (su.2.2.mul su.2.2)))).sub
    (((j h2 151).mul hu.sq3).add ((i 137).mul t))).mono (by decide) (by decide) ?_
  simp only [m9, List.length_cons, List.length_nil]
  push_cast
  linarith

theorem BV.onP (hW : 1 ≤ W.a) (hW' : W.a ≤ 60) (hK : |W.kap| ≤ 2 ^ 20) (hu : BV u) {P : ℕ → PtD} (hP : ∀ i, PtOk (P i)) {R2 la : ℤ}
    (h1 : |R2| ≤ 2 ^ 20) (h2 : |la| ≤ 2 ^ 20) {E : ℕ → ℕ → PrD} (hE : ∀ i j, (E i j).c < 2 ^ 40) (K : ℕ → ℕ → ℕ) (i : ℕ) :
    B 2 4 (2 ^ 210) (onP (ringAr _) W R2 la P E K i u) := by
  rw [onP_eq]
  refine ((hu.ptP hW hW' hK (hP i) h1 h2 (K i)).add (B.sum _ 21 (lo := 2) (hi := 4) (M := 2 ^ 205) fun j _ => ?_)).mono (by decide)
    (by decide) (by norm_num)
  split_ifs
  · exact hu.zP (hE i j) hW hW' hK BV.zero (hP i) (hP j)
  · exact BV.zero.zP (hE j i) hW hW' hK hu (hP j) (hP i)
  · exact B.zero (by norm_num)

end T21.Ref.Cert
