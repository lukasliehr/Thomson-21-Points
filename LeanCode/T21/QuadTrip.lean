import T21.QuadRootE

/-! # The test of a triple is sound -/
noncomputable section
namespace T21.Quad
open Finset K MvPolynomial
open scoped RealInnerProductSpace

abbrev P3 := MvPolynomial (Fin 3) ℤ
/-- unit of the messages in the scale of the triples: `2^16 B^6` -/
def um : ℤ := 4194304000000000000000000000000000000000000
theorem frcQ_eq (q : QD) (f : QD → Bool) : frcQ q f = f q := by cases q; rfl
theorem frcR_eq (R : RD) (f : RD → Bool) : frcR R f = f R := by cases R; rfl
theorem p3_lt {a b : ℕ} (ha : a < 3) (hb : b < 3) : p3 a b < 3 := by
  have : ∀ a < 3, ∀ b < 3, p3 a b < 3 := by decide
  exact this a ha b hb
theorem okS_iff {a b c : ℕ} (h : okS a b c = true) : (a < 3 ∧ b < 3 ∧ c < 3) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [okS, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  exact ⟨h.1, Nat.ne_of_beq_eq_false h.2.1, Nat.ne_of_beq_eq_false h.2.2.1, Nat.ne_of_beq_eq_false h.2.2.2⟩

def msgP3 (TM : Ht) (D a b c : ℕ) : P3 := tev (fun i => xv 3 (tri (p3 a b) (p3 a c) (p3 b c) i)) (dig 64 D) TM
theorem kr_msgP3 {L : ℕ} (TM : Ht) (D : ℕ) {a b c : ℕ} (h : okS a b c = true) : kr 3 L g3 (msgP3 TM D a b c)
    = (exv (sh3 L a b c) 64 18446744073709551615 D TM : ℤ) - ((9223372036854775808 * onev (sh3 L a b c) TM : ℕ) : ℤ) := by
  obtain ⟨⟨ha, hb, hc⟩, -⟩ := okS_iff h
  rw [msgP3, map_tev, Nat.cast_mul]
  refine Eq.trans ?_ (exv_dig (sh3 L a b c) 64 D TM).symm
  congr 1
  funext i
  rw [sh3, tri_map (xv 3), tri_map (kr 3 L g3), kr_xv L g3 (p3_lt ha hb), kr_xv L g3 (p3_lt ha hc), kr_xv L g3 (p3_lt hb hc), tri_map (fun k => (2 : ℤ) ^ k)]; rfl
theorem Bd.msgP3 {TM : Ht} (D a b c : ℕ) : Bd (msgP3 TM D a b c) (dgr TM) (lvs TM * 2 ^ 63) := Bd.tev (fun _ => Bd.xv _) (dig_abs 64 D) TM
theorem addM_eq {L : ℕ} (TM : Ht) (D : ℕ) {a b c : ℕ} (h : okS a b c = true) (Z : ℤ) (f : ℤ → Bool) :
    addM (sh3 L a b c) TM D Z f = f (Z + um * kr 3 L g3 (msgP3 TM D a b c)) := by
  rw [kr_msgP3 TM D h]; simp only [addM, frc_eq, frcZ_eq]; rfl

/-! ### The three lists of a triple -/
section
variable (G : List ℕ) (Qs : List (List QD)) (Rt : List RD) (M : Ht) (t : TD)
/-- label over the vertex `i` of the triple -/
def lab (x : It) (i : ℕ) : ℕ := pl (List.getD G x.g 0) (v3 t i)
def qS : List It → P3
  | [] => 0
  | x :: l => msgP3 M ((getQ Qs x.k).M (x.k % 4)) x.a x.b x.c + qS l
def rS (T : ℕ → P3) : List It → P3
  | [] => 0
  | x :: l => rtE (getR Rt (lab G t x x.a)) (lab G t x x.b) (lab G t x x.c) (xv 3 (p3 x.a x.b)) (xv 3 (p3 x.a x.c)) (T (p3 x.a x.b)) (T (p3 x.a x.c)) (T (p3 x.b x.c)) + rS T l
def nS : List (ℕ × It) → P3
  | [] => 0
  | x :: l => msgP3 M x.1 x.2.a x.2.b x.2.c - msgP3 M x.1 0 1 2 + nS l
/-- meaning of the index tests -/
def qC (x : It) : Prop := okS x.a x.b x.c = true ∧ x.g < G.length ∧ lab G t x x.a = v4 (getQ Qs x.k) (qf (x.k % 4) 0) ∧ lab G t x x.b = v4 (getQ Qs x.k) (qf (x.k % 4) 1)
  ∧ lab G t x x.c = v4 (getQ Qs x.k) (qf (x.k % 4) 2)
def rC (x : It) : Prop := okS x.a x.b x.c = true ∧ x.g < G.length ∧ x.k = 21 * (21 * lab G t x x.a + lab G t x x.b) + lab G t x x.c
def nC (x : It) : Prop := okS x.a x.b x.c = true ∧ x.g < G.length ∧ lab G t x x.a = t.v0 ∧ lab G t x x.b = t.v1 ∧ lab G t x x.c = t.v2
variable {G Qs Rt M t}

theorem qIt_sound {L : ℕ} {f : ℤ → Bool} : ∀ {l : List It} {Z : ℤ}, qIt L G Qs M t f l Z = true →
    ∃ Z', f Z' = true ∧ Z' = Z + um * kr 3 L g3 (qS Qs M l) ∧ ∀ x ∈ l, qC G Qs t x
  | [], Z, h => ⟨Z, h, by simp [qS], by simp⟩
  | x :: l, Z, h => by
    have h' : frcQ (getQ Qs x.k) (fun q => (okS x.a x.b x.c && Nat.blt x.g G.length && (Nat.beq (lab G t x x.a) (v4 q (qf (x.k % 4) 0))
      && (Nat.beq (lab G t x x.b) (v4 q (qf (x.k % 4) 1)) && Nat.beq (lab G t x x.c) (v4 q (qf (x.k % 4) 2)))))
      && addM (sh3 L x.a x.b x.c) M (q.M (x.k % 4)) Z (qIt L G Qs M t f l)) = true := h
    rw [frcQ_eq] at h'
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, h6⟩ := h'
    rw [addM_eq M _ h1] at h6
    obtain ⟨Z', a, b, c⟩ := qIt_sound h6
    refine ⟨Z', a, by rw [b, qS, map_add]; ring, ?_⟩
    rintro y (_ | ⟨_, hy⟩)
    · exact ⟨h1, h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
    · exact c y hy

theorem rIt_sound {L : ℕ} (hR : ∀ r, rdOk (getR Rt r) = true) {T : ℕ → P3} {T' : ℕ → ℤ} (hT : ∀ e < 3, T' e = kr 3 L g3 (T e)) {f : ℤ → Bool} :
    ∀ {l : List It} {Z : ℤ}, rIt L G Rt t T' f l Z = true → ∃ Z', f Z' = true ∧ Z' = Z + kr 3 L g3 (rS G Rt t T l) ∧ ∀ x ∈ l, rC G t x
  | [], Z, h => ⟨Z, h, by simp [rS], by simp⟩
  | x :: l, Z, h => by
    have h' : (okS x.a x.b x.c && Nat.blt x.g G.length && Nat.beq x.k (21 * (21 * lab G t x x.a + lab G t x x.b) + lab G t x x.c)
      && frcR (getR Rt (lab G t x x.a)) fun R => rootK R (lab G t x x.b) (lab G t x x.c) (L * g3 (p3 x.a x.b)) (L * g3 (p3 x.a x.c)) (T' (p3 x.a x.b)) (T' (p3 x.a x.c)) (T' (p3 x.b x.c)) Z
        (rIt L G Rt t T' f l)) = true := h
    rw [frcR_eq] at h'
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h6⟩ := h'
    obtain ⟨⟨ha, hb, hc⟩, -⟩ := okS_iff h1
    rw [rootK_eq (hR _)] at h6
    obtain ⟨Z', a, b, c⟩ := rIt_sound hR hT h6
    refine ⟨Z', a, ?_, ?_⟩
    · rw [b, rS, map_add, map_rtE, kr_xv L g3 (p3_lt ha hb), kr_xv L g3 (p3_lt ha hc), hT _ (p3_lt ha hb), hT _ (p3_lt ha hc), hT _ (p3_lt hb hc)]; ring
    · rintro y (_ | ⟨_, hy⟩)
      · exact ⟨h1, h2, Nat.eq_of_beq_eq_true h3⟩
      · exact c y hy

theorem nIt_sound {L : ℕ} {f : ℤ → Bool} : ∀ {l : List (ℕ × It)} {Z : ℤ}, nIt L G M t f l Z = true →
    ∃ Z', f Z' = true ∧ Z' = Z + um * kr 3 L g3 (nS M l) ∧ ∀ x ∈ l, nC G t x.2
  | [], Z, h => ⟨Z, h, by simp [nS], by simp⟩
  | x :: l, Z, h => by
    have h' : (okS x.2.a x.2.b x.2.c && Nat.blt x.2.g G.length && (Nat.beq (lab G t x.2 x.2.a) t.v0 && (Nat.beq (lab G t x.2 x.2.b) t.v1 && Nat.beq (lab G t x.2 x.2.c) t.v2))
      && addM (sh3 L x.2.a x.2.b x.2.c) M x.1 Z fun Z1 => addM (sh3 L 0 1 2) M x.1 (Int.neg Z1) fun Z2 => frcZ (Int.neg Z2) (nIt L G M t f l)) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, h6⟩ := h'
    rw [addM_eq M _ h1, addM_eq M _ (rfl : okS 0 1 2 = true), frcZ_eq] at h6
    obtain ⟨Z', a, b, c⟩ := nIt_sound h6
    refine ⟨Z', a, ?_, ?_⟩
    · rw [b, nS, map_add, map_sub]
      change -(-(Z + um * _) + um * _) + um * _ = _
      ring
    · rintro y (_ | ⟨_, hy⟩)
      · exact ⟨h1, h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
      · exact c y hy

theorem Bd.qS (h : dgr M ≤ 6) : ∀ l : List It, Bd (qS Qs M l) 6 (l.length * (lvs M * 2 ^ 63))
  | [] => Bd.zero (by positivity)
  | x :: l => (((Bd.msgP3 (TM := M) _ x.a x.b x.c).mono h le_rfl).add (Bd.qS h l)).mono le_rfl (le_of_eq (by simp only [List.length_cons]; push_cast; ring))
theorem Bd.nS (h : dgr M ≤ 6) : ∀ l : List (ℕ × It), Bd (nS M l) 6 (l.length * (2 * (lvs M * 2 ^ 63)))
  | [] => Bd.zero (by positivity)
  | x :: l => ((((Bd.msgP3 (TM := M) _ x.2.a x.2.b x.2.c).mono h le_rfl).sub ((Bd.msgP3 (TM := M) _ 0 1 2).mono h le_rfl)).add (Bd.nS h l)).mono le_rfl
      (le_of_eq (by simp only [List.length_cons]; push_cast; ring))
theorem rbd_nonneg : 0 ≤ rbd := by rw [rbd]; positivity
theorem Bd.rS (hR : ∀ r, rdOk (getR Rt r) = true) {T : ℕ → P3} (hT : ∀ e < 3, Bd (T e) 1 2000000) : ∀ {l : List It}, (∀ x ∈ l, rC G t x) → Bd (rS G Rt t T l) 6 (l.length * rbd)
  | [], _ => Bd.zero (by simp)
  | x :: l, h => by
    obtain ⟨⟨ha, hb, hc⟩, -⟩ := okS_iff (h x (List.mem_cons_self ..)).1
    refine ((Bd.rtE (hR _) _ _ _ _ (hT _ (p3_lt ha hb)) (hT _ (p3_lt ha hc)) (hT _ (p3_lt hb hc))).add (Bd.rS hR hT fun y hy => h y (List.mem_cons_of_mem _ hy))).mono le_rfl (le_of_eq ?_)
    simp only [List.length_cons]; push_cast; ring
end

/-! ### Tables and weights -/
def ws3 (tb : Tc) (T : ℕ → P3) : List (List Ht × P3) :=
  [(tb.T3, 64000000000000000000000000000000000000), (tb.T2, 64000000000000000000000000000000000000 * (1 - xv 3 0 * xv 3 0)), (tb.T2, 64000000000000000000000000000000000000 * (1 - xv 3 1 * xv 3 1)),
    (tb.T2, 64000000000000000000000000000000000000 * (1 - xv 3 2 * xv 3 2)), (tb.T1, 8000000000000000000 * d3 (T 0) (T 1) (T 2))]
def bd3 (tb : Tc) : ℕ := 64000000000000000000000000000000000000 * lv2 tb.T3 + 3 * (128000000000000000000000000000000000000 * lv2 tb.T2) + 384000000000000000000000000000000000000 * lv2 tb.T1
/-- **Test of the tables** (done once) -/
def tcOk (L : ℕ) (tb : Tc) : Bool :=
  tabOk 3 L g3 tb.T3 && tabOk 3 L g3 tb.T2 && tabOk 3 L g3 tb.T1 && (tb.T3.all fun t => Nat.ble (dgr t) 3) && (tb.T2.all fun t => Nat.ble (dgr t) 2) &&
  (tb.T1.all fun t => Nat.ble (dgr t) 1) && Nat.ble (dgr tb.M) 6 && Nat.ble (dgr tb.U) 6 && Nat.blt 0 L &&
  Nat.blt (4194304000000000000000000000000000000000000 * (lvs tb.U * 2 ^ 63) + 1024 * (4194304000000000000000000000000000000000000 * (lvs tb.M * 2 ^ 63))
    + 1024 * (1073152 * 64000000000000000000000000000000000000 * 2 ^ 86) + 1024 * (4194304000000000000000000000000000000000000 * (2 * (lvs tb.M * 2 ^ 63))) + bd3 tb * 2 ^ 76) (2 ^ (L - 1))

theorem Bd.box3 (i : ℕ) : Bd (64000000000000000000000000000000000000 * (1 - Quad.xv 3 i * Quad.xv 3 i) : P3) 2 128000000000000000000000000000000000000 := by
  have e : (64000000000000000000000000000000000000 * (1 - Quad.xv 3 i * Quad.xv 3 i) : P3) = ((64000000000000000000000000000000000000 : ℤ) : P3) * (((1 : ℤ) : P3) - Quad.xv 3 i * Quad.xv 3 i) := by simp
  rw [e]
  exact ((Bd.int _).mul (((Bd.int 1).mono (Nat.zero_le 2) le_rfl).sub ((Bd.xv i).mul (Bd.xv i)))).mono (by norm_num) (by norm_num)

/-- local variable and `2 10^6` times the product of two vertices of the triple -/
def xt (Bx : List (ℕ × ℕ)) (Y : Config) (t : TD) (a b : ℕ) : ℝ := xn Bx Y (v3 t a) (v3 t b)
def wt3 (Y : Config) (t : TD) (a b : ℕ) : ℝ := 2000000 * tn Y (v3 t a) (v3 t b)
theorem tn_comm (Y : Config) (i j : ℕ) : tn Y i j = tn Y j i := real_inner_comm _ _

theorem trip_sound {L : ℕ} {Bx : List (ℕ × ℕ)} (hB : boxOk Bx = true) {tb : Tc} (ht : tcOk L tb = true) (hi : Inj 3 g3 6 169) {G : List ℕ} {Qs : List (List QD)} {Rt : List RD}
    (hR : ∀ r, rdOk (getR Rt r) = true) {t : TD}
    (h : tripK L Bx G Qs Rt tb (top L 169) (tb.T3.map one) (tb.T2.map one) (tb.T1.map one) t = true) :
    (t.v0 < t.v1 ∧ t.v1 < t.v2 ∧ t.v2 < 21) ∧ (∀ x ∈ t.Q, qC G Qs t x) ∧ (∀ x ∈ t.R, rC G t x) ∧ (∀ x ∈ t.N, nC G t x.2) ∧ ∀ {Y : Config}, (bx Bx).Mem Y →
      um * (t.Q.map fun x => mval tb.M ((getQ Qs x.k).M (x.k % 4)) (xt Bx Y t x.a x.b) (xt Bx Y t x.a x.c) (xt Bx Y t x.b x.c)).sum
      + (t.R.map fun x => rtE (getR Rt (lab G t x x.a)) (lab G t x x.b) (lab G t x x.c) (xt Bx Y t x.a x.b) (xt Bx Y t x.a x.c) (wt3 Y t x.a x.b) (wt3 Y t x.a x.c) (wt3 Y t x.b x.c)).sum
      + um * (t.N.map fun x => mval tb.M x.1 (xt Bx Y t x.2.a x.2.b) (xt Bx Y t x.2.a x.2.c) (xt Bx Y t x.2.b x.2.c) - mval tb.M x.1 (xt Bx Y t 0 1) (xt Bx Y t 0 2) (xt Bx Y t 1 2)).sum
      ≤ t.e + um * mval tb.U t.u (xt Bx Y t 0 1) (xt Bx Y t 0 2) (xt Bx Y t 1 2) := by
  simp only [tcOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t3, t2⟩, t1⟩, G3⟩, G2⟩, G1⟩, gM⟩, gU⟩, hL⟩, hbd⟩ := ht
  simp only [tripK, frcZ_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, det3Z_eq] at h
  obtain ⟨⟨⟨v01, v12, v2⟩, hbl, lQ, lR, lN⟩, h⟩ := h
  let p : ℕ → ℕ × ℕ := fun e => [Bx.getD (pno t.v0 t.v1) (0, 0), Bx.getD (pno t.v0 t.v2) (0, 0), Bx.getD (pno t.v1 t.v2) (0, 0)].getD e (0, 0)
  have hp : ∀ e < 3, (p e).1 < (p e).2 ∧ (p e).2 ≤ 2000000 := by
    intro e he
    interval_cases e
    · exact win_ok hB v01 (by omega)
    · exact win_ok hB (v01.trans v12) v2
    · exact win_ok hB v12 v2
  let T : ℕ → P3 := fun e => tP 3 (p e) e
  let T' : ℕ → ℤ := tri (tZ (p 0) (L * 1)) (tZ (p 1) (L * 22)) (tZ (p 2) (L * 28))
  have kT : ∀ e < 3, T' e = kr 3 L g3 (T e) := by
    intro e he
    rw [kr_tP (hp e he).1 he]
    interval_cases e <;> rfl
  rw [addM_eq tb.U _ (rfl : okS 0 1 2 = true)] at h
  obtain ⟨Z1, h1, e1, c1⟩ := qIt_sound h
  obtain ⟨Z2, h2, e2, c2⟩ := rIt_sound (T := T) (T' := T') hR kT h1
  obtain ⟨Z3, h3, e3, c3⟩ := nIt_sound h2
  have bxk : ∀ e < 3, kr 3 L g3 (64000000000000000000000000000000000000 * (1 - xv 3 e * xv 3 e)) = Int.mul 64000000000000000000000000000000000000 (Int.sub 1 (Int.ofNat (Nat.pow 2 (Nat.mul 2 (Nat.mul L (g3 e)))))) := by
    intro e he
    simp only [map_mul, map_sub, map_one, kr_xv L g3 he, map_ofNat]
    change _ = 64000000000000000000000000000000000000 * (1 - ((2 ^ (2 * (L * g3 e)) : ℕ) : ℤ))
    push_cast; ring
  have h' : blks (fun Z => absK L (top L 169) Z t.e) t.B ((ws3 tb T).map fun w => ⟨w.1, w.1.map one, kr 3 L g3 w.2⟩) Z3 = true := by
    rw [ws3]
    simp only [List.map_cons, List.map_nil, bxk 0 (by norm_num), bxk 1 (by norm_num), bxk 2 (by norm_num), map_mul, map_d3, ← kT _ (by norm_num : 0 < 3), ← kT _ (by norm_num : 1 < 3),
      ← kT _ (by norm_num : 2 < 3), map_ofNat]
    exact h3
  obtain ⟨Z4, h4, e4⟩ := blks_sound (by
    intro w hw
    simp only [ws3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption) h'
  refine ⟨⟨v01, v12, v2⟩, c1, c2, c3, fun {Y} hY => ?_⟩
  let P : P3 := -((um : P3) * msgP3 tb.U t.u 0 1 2) + (um : P3) * qS Qs tb.M t.Q + rS G Rt t T t.R + (um : P3) * nS tb.M t.N + blkP 3 t.B (ws3 tb T)
  have kP : kr 3 L g3 P = Z4 := by
    rw [e4, e3, e2, e1]; simp only [P, map_add, map_neg, map_mul, kr_int]
    change _ = -(0 + um * _) + _ + _ + _ + _
    rw [zero_add]
  have um0 : (0 : ℤ) ≤ um := by rw [um]; norm_num
  have hbP : Bd P 6 ((4194304000000000000000000000000000000000000 * (lvs tb.U * 2 ^ 63) + 1024 * (4194304000000000000000000000000000000000000 * (lvs tb.M * 2 ^ 63))
    + 1024 * (1073152 * 64000000000000000000000000000000000000 * 2 ^ 86) + 1024 * (4194304000000000000000000000000000000000000 * (2 * (lvs tb.M * 2 ^ 63))) + bd3 tb * 2 ^ 76 : ℕ)) := by
    have b0 : Bd (-((um : P3) * msgP3 tb.U t.u 0 1 2)) 6 (um * (lvs tb.U * 2 ^ 63)) := (((Bd.int um).mul (Bd.msgP3 (TM := tb.U) t.u 0 1 2)).mono (by omega) (by rw [abs_of_nonneg um0])).neg
    have lQ' : (t.Q.length : ℤ) ≤ 1024 := by exact_mod_cast lQ
    have lR' : (t.R.length : ℤ) ≤ 1024 := by exact_mod_cast lR
    have lN' : (t.N.length : ℤ) ≤ 1024 := by exact_mod_cast lN
    have b1 : Bd ((um : P3) * qS Qs tb.M t.Q) 6 (1024 * (um * (lvs tb.M * 2 ^ 63))) := ((Bd.int um).mul (Bd.qS gM t.Q)).mono (by omega) (by
      rw [abs_of_nonneg um0, mul_left_comm]; exact mul_le_mul_of_nonneg_right lQ' (by positivity))
    have b2 : Bd (rS G Rt t T t.R) 6 (1024 * rbd) := (Bd.rS hR (fun e he => Bd.tP (hp e he) e) c2).mono le_rfl (mul_le_mul_of_nonneg_right lR' rbd_nonneg)
    have b3 : Bd ((um : P3) * nS tb.M t.N) 6 (1024 * (um * (2 * (lvs tb.M * 2 ^ 63)))) := ((Bd.int um).mul (Bd.nS gM t.N)).mono (by omega) (by
      rw [abs_of_nonneg um0, mul_left_comm]; exact mul_le_mul_of_nonneg_right lN' (by positivity))
    have b4 : Bd (blkP 3 t.B (ws3 tb T)) 6 (bd3 tb * 2 ^ 76 : ℕ) := by
      have b := Bd.blkP (n := 3) (d := 6) (ws := ws3 tb T) (ks := [64000000000000000000000000000000000000 * lv2 tb.T3, 128000000000000000000000000000000000000 * lv2 tb.T2,
        128000000000000000000000000000000000000 * lv2 tb.T2, 128000000000000000000000000000000000000 * lv2 tb.T2, 384000000000000000000000000000000000000 * lv2 tb.T1]) hbl (by
          have c0 : Bd (64000000000000000000000000000000000000 : P3) 0 (64000000000000000000000000000000000000 : ℕ) := by
            have := Bd.int (n := 3) 64000000000000000000000000000000000000; simpa using this
          have cb : ∀ i, ∃ d1 d2 c : ℕ, 2 * d1 + d2 ≤ 6 ∧ (tb.T2.all fun t => Nat.ble (dgr t) d1) = true ∧ Bd (64000000000000000000000000000000000000 * (1 - xv 3 i * xv 3 i) : P3) d2 (c : ℤ)
              ∧ c * lv2 tb.T2 = 128000000000000000000000000000000000000 * lv2 tb.T2 := fun i => ⟨2, 2, 128000000000000000000000000000000000000, by norm_num, G2, Bd.box3 i, rfl⟩
          have cd : Bd (8000000000000000000 * d3 (T 0) (T 1) (T 2)) 3 (384000000000000000000000000000000000000 : ℕ) := by
            have := (Bd.int (n := 3) 8000000000000000000).mul (Bd.d3 (Bd.tP (hp 0 (by norm_num)) 0) (Bd.tP (hp 1 (by norm_num)) 1) (Bd.tP (hp 2 (by norm_num)) 2))
            have := this.mono (d' := 3) (b := (384000000000000000000000000000000000000 : ℕ)) (by norm_num) (by norm_num)
            simpa using this
          exact .cons ⟨3, 0, 64000000000000000000000000000000000000, by norm_num, G3, c0, rfl⟩ (.cons (cb 0) (.cons (cb 1) (.cons (cb 2)
            (.cons ⟨1, 3, 384000000000000000000000000000000000000, by norm_num, G1, cd, rfl⟩ .nil)))))
      refine b.mono le_rfl (le_of_eq ?_)
      simp only [List.sum_cons, List.sum_nil, bd3]; push_cast; ring
    refine ((((b0.add b1).add b2).add b3).add b4).mono le_rfl (le_of_eq ?_)
    rw [um, rbd]; push_cast; ring
  -- the real point
  let x : ℕ → ℝ := fun e => [xn Bx Y t.v0 t.v1, xn Bx Y t.v0 t.v2, xn Bx Y t.v1 t.v2].getD e 0
  have hx : ∀ i, |x i| ≤ 1 := by
    intro i
    rcases Nat.lt_or_ge i 3 with hi | hi
    · interval_cases i
      · exact xn_abs hB hY (by omega) (by omega) v01.ne
      · exact xn_abs hB hY (by omega) (by omega) (v01.trans v12).ne
      · exact xn_abs hB hY (by omega) (by omega) v12.ne
    · simp only [x]; rw [List.getD_eq_default _ _ (by simpa using hi)]; simp
  have rt : ∀ e < 3, rv x (T e) = 2000000 * [tn Y t.v0 t.v1, tn Y t.v0 t.v2, tn Y t.v1 t.v2].getD e 0 := by
    intro e he
    rw [rv_tP he]
    interval_cases e
    · exact (xn_spec hB hY v01 (by omega)).2
    · exact (xn_spec hB hY (v01.trans v12) v2).2
    · exact (xn_spec hB hY v12 v2).2
  have xp : ∀ {a b : ℕ}, a < 3 → b < 3 → a ≠ b → x (p3 a b) = xt Bx Y t a b := by
    intro a b ha hb hab
    interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | rfl | exact xn_comm _ _ _ _
  have wp : ∀ {a b : ℕ}, a < 3 → b < 3 → a ≠ b → rv x (T (p3 a b)) = wt3 Y t a b := by
    intro a b ha hb hab
    rw [rt _ (p3_lt ha hb), wt3]
    congr 1
    interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | rfl | exact tn_comm _ _ _
  have rB : 0 ≤ rv x (blkP 3 t.B (ws3 tb T)) := by
    refine blkP_nonneg fun w hw => ?_
    have bb : ∀ e < 3, 0 ≤ rv x (64000000000000000000000000000000000000 * (1 - xv 3 e * xv 3 e) : P3) := by
      intro e he
      simp only [map_mul, map_sub, map_one, rv_xv he, map_ofNat]
      have := abs_le.1 (hx e); nlinarith
    simp only [ws3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · simp [map_ofNat]
    · exact bb 0 (by norm_num)
    · exact bb 1 (by norm_num)
    · exact bb 2 (by norm_num)
    · simp only [map_mul, map_d3, rt _ (by norm_num : 0 < 3), rt _ (by norm_num : 1 < 3), rt _ (by norm_num : 2 < 3), map_ofNat]
      exact mul_nonneg (by norm_num) (d3_nonneg (hY.1 _) (hY.1 _) (hY.1 _))
  have rm : ∀ (M : Ht) (D : ℕ) {a b c : ℕ}, okS a b c = true → rv x (msgP3 M D a b c) = mval M D (xt Bx Y t a b) (xt Bx Y t a c) (xt Bx Y t b c) := by
    intro M D a b c h
    obtain ⟨⟨a1, a2, a3⟩, n1, n2, n3⟩ := okS_iff h
    rw [msgP3, map_tev, mval]
    congr 1
    funext i
    rw [tri_map (xv 3), tri_map (rv x), rv_xv (p3_lt a1 a2), rv_xv (p3_lt a1 a3), rv_xv (p3_lt a2 a3), xp a1 a2 n1, xp a1 a3 n2, xp a2 a3 n3]
  have rQ : ∀ l : List It, (∀ y ∈ l, qC G Qs t y) → rv x (qS Qs tb.M l) = (l.map fun x => mval tb.M ((getQ Qs x.k).M (x.k % 4)) (xt Bx Y t x.a x.b) (xt Bx Y t x.a x.c) (xt Bx Y t x.b x.c)).sum := by
    intro l hl
    induction l with
    | nil => simp [qS]
    | cons y l ih => rw [qS, map_add, ih fun z hz => hl z (List.mem_cons_of_mem _ hz), List.map_cons, List.sum_cons, rm _ _ (hl y (List.mem_cons_self ..)).1]
  have rN : ∀ l : List (ℕ × It), (∀ y ∈ l, nC G t y.2) → rv x (nS tb.M l) = (l.map fun x => mval tb.M x.1 (xt Bx Y t x.2.a x.2.b) (xt Bx Y t x.2.a x.2.c) (xt Bx Y t x.2.b x.2.c)
      - mval tb.M x.1 (xt Bx Y t 0 1) (xt Bx Y t 0 2) (xt Bx Y t 1 2)).sum := by
    intro l hl
    induction l with
    | nil => simp [nS]
    | cons y l ih =>
      rw [nS, map_add, map_sub, ih fun z hz => hl z (List.mem_cons_of_mem _ hz), List.map_cons, List.sum_cons, rm _ _ (hl y (List.mem_cons_self ..)).1, rm _ _ (rfl : okS 0 1 2 = true)]
  have rR : ∀ l : List It, (∀ y ∈ l, rC G t y) → rv x (rS G Rt t T l) = (l.map fun x => rtE (getR Rt (lab G t x x.a)) (lab G t x x.b) (lab G t x x.c) (xt Bx Y t x.a x.b) (xt Bx Y t x.a x.c)
      (wt3 Y t x.a x.b) (wt3 Y t x.a x.c) (wt3 Y t x.b x.c)).sum := by
    intro l hl
    induction l with
    | nil => simp [rS]
    | cons y l ih =>
      obtain ⟨⟨a1, a2, a3⟩, n1, n2, n3⟩ := okS_iff (hl y (List.mem_cons_self ..)).1
      rw [rS, map_add, ih fun z hz => hl z (List.mem_cons_of_mem _ hz), List.map_cons, List.sum_cons, map_rtE, rv_xv (p3_lt a1 a2), rv_xv (p3_lt a1 a3), xp a1 a2 n1, xp a1 a3 n2, wp a1 a2 n1,
        wp a1 a3 n2, wp a2 a3 n3]
  have k := (abs_le.1 (key hL hi hbP (by exact_mod_cast hbd) kP h4 hx)).2
  rw [← rQ _ c1, ← rR _ c2, ← rN _ c3, ← rm _ _ (rfl : okS 0 1 2 = true)]
  have e : rv x P = -(um * rv x (msgP3 tb.U t.u 0 1 2)) + um * rv x (qS Qs tb.M t.Q) + rv x (rS G Rt t T t.R) + um * rv x (nS tb.M t.N) + rv x (blkP 3 t.B (ws3 tb T)) := by
    simp only [P, map_add, map_neg, map_mul, rv_int]
  rw [e] at k
  linarith
end T21.Quad
#print axioms T21.Quad.trip_sound
