import T21.QuadGeo
import T21.QuadBlk

/-! # The test of a quadruple is sound -/
noncomputable section
namespace T21.Quad
open Finset K MvPolynomial
open scoped RealInnerProductSpace

section
variable {n : ℕ}
/-- `2 10^6 t` of a window as polynomial in the local variable `i` -/
def tP (n : ℕ) (p : ℕ × ℕ) (i : ℕ) : MvPolynomial (Fin n) ℤ := ((p.1 + p.2 - 2000000 : ℤ) : MvPolynomial (Fin n) ℤ) + ((p.2 - p.1 : ℤ) : MvPolynomial (Fin n) ℤ) * xv n i
theorem kr_int (L : ℕ) (g : ℕ → ℕ) (c : ℤ) : kr n L g (c : MvPolynomial (Fin n) ℤ) = c := by simp
theorem rv_int (x : ℕ → ℝ) (c : ℤ) : rv x (c : MvPolynomial (Fin n) ℤ) = c := by simp
theorem kr_tP {L : ℕ} {g : ℕ → ℕ} {p : ℕ × ℕ} (hp : p.1 < p.2) {i : ℕ} (hi : i < n) : kr n L g (tP n p i) = tZ p (L * g i) := by
  rw [tP, map_add, map_mul, kr_int, kr_int, kr_xv L g hi]
  change _ = ((p.1 + p.2 + (p.2 - p.1) <<< (L * g i) : ℕ) : ℤ) - 2000000
  rw [Nat.shiftLeft_eq]; push_cast [Nat.cast_sub hp.le]; ring
theorem rv_tP {x : ℕ → ℝ} {p : ℕ × ℕ} {i : ℕ} (hi : i < n) : rv x (tP n p i) = (p.1 + p.2 - 2000000 : ℝ) + (p.2 - p.1) * x i := by
  rw [tP, map_add, map_mul, rv_int, rv_int, rv_xv hi]; push_cast; ring
theorem Bd.tP {p : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 ≤ 2000000) (i : ℕ) : Bd (tP n p i) 1 2000000 := by
  have h1 := (Bd.int (n := n) (p.1 + p.2 - 2000000)).mono (Nat.zero_le 1) le_rfl
  have h2 := (Bd.int (n := n) (p.2 - p.1)).mul (Bd.xv i)
  refine (h1.add (h2.mono (d' := 1) (by omega) le_rfl)).mono le_rfl ?_
  rcases abs_cases ((p.1 : ℤ) + p.2 - 2000000) with h | h <;> rcases abs_cases ((p.2 : ℤ) - p.1) with h' | h' <;> omega
theorem Bd.d3 {u v w : MvPolynomial (Fin n) ℤ} (hu : Bd u 1 2000000) (hv : Bd v 1 2000000) (hw : Bd w 1 2000000) :
    Bd (d3 u v w) 3 48000000000000000000 := by
  have e : T21.Quad.d3 u v w = ((8000000000000000000 : ℤ) : MvPolynomial (Fin n) ℤ) + ((2 : ℤ) : MvPolynomial (Fin n) ℤ) * (u * v * w)
      - ((2000000 : ℤ) : MvPolynomial (Fin n) ℤ) * (u * u + v * v + w * w) := by simp [T21.Quad.d3]
  rw [e]
  exact (((Bd.int _).mono (Nat.zero_le 3) le_rfl).add (((Bd.int _).mul ((hu.mul hv).mul hw)).mono (d' := 3) (by norm_num) le_rfl)).sub
    (((Bd.int _).mul (((hu.mul hu).add (hv.mul hv)).add (hw.mul hw))).mono (d' := 3) (by norm_num) le_rfl) |>.mono le_rfl (by norm_num)
theorem Bd.d4 {a b c d e f : MvPolynomial (Fin n) ℤ} (ha : Bd a 1 2000000) (hb : Bd b 1 2000000) (hc : Bd c 1 2000000) (hd : Bd d 1 2000000)
    (he : Bd e 1 2000000) (hf : Bd f 1 2000000) : Bd (d4 a b c d e f) 4 384000000000000000000000000 := by
  have e : T21.Quad.d4 a b c d e f = ((16000000000000000000000000 : ℤ) : MvPolynomial (Fin n) ℤ)
      - ((4000000000000 : ℤ) : MvPolynomial (Fin n) ℤ) * (a * a + b * b + c * c + d * d + e * e + f * f)
      + ((4000000 : ℤ) : MvPolynomial (Fin n) ℤ) * (a * b * d + a * c * e + b * c * f + d * e * f)
      + ((a * f) * (a * f) + (b * e) * (b * e) + (c * d) * (c * d) - ((2 : ℤ) : MvPolynomial (Fin n) ℤ) * ((a * f) * (c * d) + (a * f) * (b * e) + (b * e) * (c * d))) := by
    simp [T21.Quad.d4]
  rw [e]
  have af := ha.mul hf; have be := hb.mul he; have cd := hc.mul hd
  refine ((((Bd.int _).mono (Nat.zero_le 4) le_rfl).sub (((Bd.int _).mul (((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add (hd.mul hd)).add (he.mul he) |>.add (hf.mul hf))).mono (d' := 4) (by norm_num) le_rfl)).add
    (((Bd.int _).mul ((((ha.mul hb).mul hd).add ((ha.mul hc).mul he)).add ((hb.mul hc).mul hf) |>.add ((hd.mul he).mul hf))).mono (d' := 4) (by norm_num) le_rfl)).add
    ((((af.mul af).add (be.mul be)).add (cd.mul cd)).sub (((Bd.int _).mul (((af.mul cd).add (af.mul be)).add (be.mul cd))).mono (d' := 4) (by norm_num) le_rfl)) |>.mono le_rfl (by norm_num)
end

theorem tri_map {α β : Type} (φ : α → β) (a b c : α) (i : ℕ) : φ (tri a b c i) = tri (φ a) (φ b) (φ c) i := by
  rcases i with _ | _ | i <;> rfl

/-- value of a message of a quadruple, in units of the last digit -/
def mval (TM : Ht) (D : ℕ) (x y z : ℝ) : ℝ := tev (tri x y z) (dig 64 D) TM

abbrev P6 := MvPolynomial (Fin 6) ℤ
def msgP (TM : Ht) (D a b c : ℕ) : P6 := tev (fun i => xv 6 (tri (p4 a b) (p4 a c) (p4 b c) i)) (dig 64 D) TM
def msgS (TM : Ht) : List (ℕ × ℕ × ℕ × ℕ) → P6
  | [] => 0
  | x :: l => msgP TM x.1 x.2.1 x.2.2.1 x.2.2.2 + msgS TM l

theorem p4_lt {a b : ℕ} (ha : a < 4) (hb : b < 4) : p4 a b < 6 := by
  have : ∀ a < 4, ∀ b < 4, p4 a b < 6 := by decide
  exact this a ha b hb
theorem ok3_iff {a b c : ℕ} (h : ok3 a b c = true) : (a < 4 ∧ b < 4 ∧ c < 4) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [ok3, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  exact ⟨h.1, Nat.ne_of_beq_eq_false h.2.1, Nat.ne_of_beq_eq_false h.2.2.1, Nat.ne_of_beq_eq_false h.2.2.2⟩
theorem kr_msgP {L : ℕ} (TM : Ht) (D : ℕ) {a b c : ℕ} (h : ok3 a b c = true) : kr 6 L g6 (msgP TM D a b c)
    = (exv (tri (Nat.mul L (g6 (p4 a b))) (Nat.mul L (g6 (p4 a c))) (Nat.mul L (g6 (p4 b c)))) 64 18446744073709551615 D TM : ℤ)
      - ((9223372036854775808 * onev (tri (Nat.mul L (g6 (p4 a b))) (Nat.mul L (g6 (p4 a c))) (Nat.mul L (g6 (p4 b c)))) TM : ℕ) : ℤ) := by
  obtain ⟨⟨ha, hb, hc⟩, -⟩ := ok3_iff h
  rw [msgP, map_tev, Nat.cast_mul]
  have := exv_dig (tri (Nat.mul L (g6 (p4 a b))) (Nat.mul L (g6 (p4 a c))) (Nat.mul L (g6 (p4 b c)))) 64 D TM
  refine Eq.trans ?_ this.symm
  congr 1
  funext i
  rw [tri_map (xv 6), tri_map (kr 6 L g6), kr_xv L g6 (p4_lt ha hb), kr_xv L g6 (p4_lt ha hc), kr_xv L g6 (p4_lt hb hc), tri_map (fun k => (2 : ℤ) ^ k)]; rfl
theorem Bd.msgP {TM : Ht} (D a b c : ℕ) : Bd (msgP TM D a b c) (dgr TM) (lvs TM * 2 ^ 63) := Bd.tev (fun _ => Bd.xv _) (dig_abs 64 D) TM
theorem Bd.msgS {TM : Ht} : ∀ l : List (ℕ × ℕ × ℕ × ℕ), Bd (msgS TM l) (dgr TM) (l.length * (lvs TM * 2 ^ 63))
  | [] => Bd.zero (by positivity)
  | x :: l => ((Bd.msgP (TM := TM) x.1 x.2.1 x.2.2.1 x.2.2.2).add (Bd.msgS l)).mono le_rfl (le_of_eq (by simp only [List.length_cons]; push_cast; ring))

theorem msgs_sound {L r : ℕ} {TM : Ht} {f : ℤ → Bool} : ∀ {l : List (ℕ × ℕ × ℕ × ℕ)} {Z : ℤ}, msgs L r TM f l Z = true →
    ∃ Z', f Z' = true ∧ Z' = Z - 8000000000000000000 * 2 ^ r * kr 6 L g6 (msgS TM l) ∧ ∀ x ∈ l, ok3 x.2.1 x.2.2.1 x.2.2.2 = true
  | [], Z, h => ⟨Z, h, by simp [msgS], by simp⟩
  | x :: l, Z, h => by
    have h' : (ok3 x.2.1 x.2.2.1 x.2.2.2 && msgs L r TM f l (Z + ((8000000000000000000 * 2 ^ r : ℕ) : ℤ) * (((9223372036854775808
          * onev (tri (Nat.mul L (g6 (p4 x.2.1 x.2.2.1))) (Nat.mul L (g6 (p4 x.2.1 x.2.2.2))) (Nat.mul L (g6 (p4 x.2.2.1 x.2.2.2)))) TM : ℕ) : ℤ)
          - (exv (tri (Nat.mul L (g6 (p4 x.2.1 x.2.2.1))) (Nat.mul L (g6 (p4 x.2.1 x.2.2.2))) (Nat.mul L (g6 (p4 x.2.2.1 x.2.2.2)))) 64 18446744073709551615 x.1 TM : ℕ)))) = true := by
      have h1 := h
      simp only [msgs, frc_eq, frcZ_eq] at h1 ⊢
      exact h1
    simp only [Bool.and_eq_true] at h'
    obtain ⟨h1, h5⟩ := h'
    obtain ⟨Z', a, b, c⟩ := msgs_sound h5
    refine ⟨Z', a, ?_, ?_⟩
    · rw [b, msgS, map_add, kr_msgP TM _ h1]; push_cast; ring
    · rintro y (_ | ⟨_, hy⟩)
      · exact h1
      · exact c y hy

/-! ### The tables and the weights -/
/-- polynomials of the weights of the eleven blocks -/
def wsP (tb : Tb) (t : ℕ → P6) : List (List Ht × P6) :=
  [(tb.T3, 8000000000000000000), (tb.T2, 8000000000000000000 * (1 - xv 6 0 * xv 6 0)), (tb.T2, 8000000000000000000 * (1 - xv 6 1 * xv 6 1)),
    (tb.T2, 8000000000000000000 * (1 - xv 6 2 * xv 6 2)), (tb.T2, 8000000000000000000 * (1 - xv 6 3 * xv 6 3)), (tb.T2, 8000000000000000000 * (1 - xv 6 4 * xv 6 4)),
    (tb.T2, 8000000000000000000 * (1 - xv 6 5 * xv 6 5)), (tb.T1, d3 (t 0) (t 1) (t 3)), (tb.T1, d3 (t 0) (t 2) (t 4)), (tb.T1, d3 (t 1) (t 2) (t 5)), (tb.T1, d3 (t 3) (t 4) (t 5))]
/-- norm of the weights, summed with the sizes of the trees -/
def bdW (tb : Tb) : ℕ := 8000000000000000000 * lv2 tb.T3 + 6 * (16000000000000000000 * lv2 tb.T2) + 4 * (48000000000000000000 * lv2 tb.T1)
/-- **Test of the tables** (done once) -/
def tbOk (L r : ℕ) (tb : Tb) (TM : Ht) : Bool :=
  tabOk 6 L g6 tb.T3 && tabOk 6 L g6 tb.T2 && tabOk 6 L g6 tb.T1 && tabOk 6 L g6 [tb.q] && (tb.T3.all fun t => Nat.ble (dgr t) 3) && (tb.T2.all fun t => Nat.ble (dgr t) 2) &&
  (tb.T1.all fun t => Nat.ble (dgr t) 1) && Nat.ble (dgr tb.q) 2 && Nat.ble (dgr TM) 6 && Nat.blt 0 L &&
  Nat.blt (lvs tb.q * 2 ^ 61 * 384000000000000000000000000 + bdW tb * 2 ^ 76 + 8000000000000000000 * 2 ^ r * (4 * (lvs TM * 2 ^ 63))) (2 ^ (L - 1))

theorem Bd.box (i : ℕ) : Bd (8000000000000000000 * (1 - Quad.xv 6 i * Quad.xv 6 i) : P6) 2 16000000000000000000 := by
  have e : (8000000000000000000 * (1 - Quad.xv 6 i * Quad.xv 6 i) : P6) = ((8000000000000000000 : ℤ) : P6) * (((1 : ℤ) : P6) - Quad.xv 6 i * Quad.xv 6 i) := by simp
  rw [e]
  exact ((Bd.int _).mul (((Bd.int 1).mono (Nat.zero_le 2) le_rfl).sub ((Bd.xv i).mul (Bd.xv i)))).mono (by norm_num) (by norm_num)

/-- local variables of a quadruple -/
def xq (Bx : List (ℕ × ℕ)) (Y : Config) (q : QD) (e : ℕ) : ℝ :=
  [xn Bx Y q.v0 q.v1, xn Bx Y q.v0 q.v2, xn Bx Y q.v0 q.v3, xn Bx Y q.v1 q.v2, xn Bx Y q.v1 q.v3, xn Bx Y q.v2 q.v3].getD e 0
theorem xq_p4 (Bx : List (ℕ × ℕ)) (Y : Config) (q : QD) {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : a ≠ b) : xq Bx Y q (p4 a b) = xn Bx Y (v4 q a) (v4 q b) := by
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl h | rfl | exact xn_comm _ _ _ _

theorem quad_sound {L r : ℕ} {Bx : List (ℕ × ℕ)} (hB : boxOk Bx = true) {tb : Tb} {TM : Ht} (ht : tbOk L r tb TM = true) (hi : Inj 6 g6 6 8407) {q : QD}
    (h : quadK L r Bx tb TM (top L 8407) (tb.T3.map one) (tb.T2.map one) (tb.T1.map one) q = true) {Y : Config} (hY : (bx Bx).Mem Y) :
    -(q.e : ℝ) ≤ 8000000000000000000 * 2 ^ r * (q.m.map fun x =>
      mval TM x.1 (xn Bx Y (v4 q x.2.1) (v4 q x.2.2.1)) (xn Bx Y (v4 q x.2.1) (v4 q x.2.2.2)) (xn Bx Y (v4 q x.2.2.1) (v4 q x.2.2.2))).sum := by
  simp only [tbOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t3, t2⟩, t1⟩, tq⟩, g3⟩, g2⟩, g1⟩, gq⟩, gM⟩, hL⟩, hbd⟩ := ht
  simp only [quadK, frc_eq, frcZ_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, det3Z_eq, det4Z_eq] at h
  obtain ⟨⟨⟨v01, v12, v23, v3⟩, hbl, hqw, hqs⟩, h⟩ := h
  let p : ℕ → ℕ × ℕ := fun e => [Bx.getD (pno q.v0 q.v1) (0, 0), Bx.getD (pno q.v0 q.v2) (0, 0), Bx.getD (pno q.v0 q.v3) (0, 0), Bx.getD (pno q.v1 q.v2) (0, 0),
    Bx.getD (pno q.v1 q.v3) (0, 0), Bx.getD (pno q.v2 q.v3) (0, 0)].getD e (0, 0)
  have hp : ∀ e < 6, (p e).1 < (p e).2 ∧ (p e).2 ≤ 2000000 := by
    intro e he
    interval_cases e
    · exact win_ok hB v01 (by omega)
    · exact win_ok hB (v01.trans v12) (by omega)
    · exact win_ok hB (v01.trans (v12.trans v23)) v3
    · exact win_ok hB v12 (by omega)
    · exact win_ok hB (v12.trans v23) v3
    · exact win_ok hB v23 v3
  let t : ℕ → P6 := fun e => tP 6 (p e) e
  have kt : ∀ e < 6, kr 6 L g6 (t e) = tZ (p e) (L * g6 e) := fun e he => kr_tP (hp e he).1 he
  let Q : P6 := tev (xv 6) (dig q.qw q.qD) tb.q * ((2 ^ q.qs : ℤ) : P6) * d4 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  simp only [tabOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at tq
  have kQ : kr 6 L g6 Q = ((ex q.qw (Nat.pred (Nat.pow 2 q.qw)) q.qD tb.q : ℤ) - ((Nat.mul (Nat.pow 2 (Nat.pred q.qw)) (one tb.q) : ℕ) : ℤ)) * ((Nat.pow 2 q.qs : ℕ) : ℤ)
      * d4 (tZ (p 0) (L * g6 0)) (tZ (p 1) (L * g6 1)) (tZ (p 2) (L * g6 2)) (tZ (p 3) (L * g6 3)) (tZ (p 4) (L * g6 4)) (tZ (p 5) (L * g6 5)) := by
    have := kr_rowP (L := L) (g := g6) q.qw q.qD tq.1 tq.2
    rw [rowP] at this
    simp only [Q, map_mul, this, map_d4, kr_int, kt _ (by norm_num : 0 < 6), kt _ (by norm_num : 1 < 6), kt _ (by norm_num : 2 < 6), kt _ (by norm_num : 3 < 6),
      kt _ (by norm_num : 4 < 6), kt _ (by norm_num : 5 < 6)]
    congr 2
  have bxk : ∀ e < 6, kr 6 L g6 (8000000000000000000 * (1 - xv 6 e * xv 6 e)) = Int.mul 8000000000000000000 (Int.sub 1 (Int.ofNat (Nat.pow 2 (Nat.mul 2 (Nat.mul L (g6 e)))))) := by
    intro e he
    simp only [map_mul, map_sub, map_one, kr_xv L g6 he, map_ofNat]
    change _ = 8000000000000000000 * (1 - ((2 ^ (2 * (L * g6 e)) : ℕ) : ℤ))
    push_cast; ring
  have h' : blks (fun Z => msgs L r TM (fun Z => absK L (top L 8407) Z q.e) q.m Z) q.B ((wsP tb t).map fun w => ⟨w.1, w.1.map one, kr 6 L g6 w.2⟩) (kr 6 L g6 Q) = true := by
    rw [kQ, wsP]
    simp only [List.map_cons, List.map_nil, bxk 0 (by norm_num), bxk 1 (by norm_num), bxk 2 (by norm_num), bxk 3 (by norm_num), bxk 4 (by norm_num), bxk 5 (by norm_num), map_d3,
      kt _ (by norm_num : 0 < 6), kt _ (by norm_num : 1 < 6), kt _ (by norm_num : 2 < 6), kt _ (by norm_num : 3 < 6), kt _ (by norm_num : 4 < 6), kt _ (by norm_num : 5 < 6), map_ofNat]
    exact h
  obtain ⟨Z1, h1, e1⟩ := blks_sound (by
    intro w hw
    simp only [wsP, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h'
  obtain ⟨Z2, h2, e2, h3⟩ := msgs_sound h1
  -- the polynomial of the rest
  let P : P6 := Q + blkP 6 q.B (wsP tb t) - ((8000000000000000000 * 2 ^ r : ℤ) : P6) * msgS TM q.m
  have kP : kr 6 L g6 P = Z2 := by rw [e2, e1]; simp only [P, map_sub, map_add, map_mul, kr_int]
  have hbP : Bd P 6 (lvs tb.q * 2 ^ 61 * 384000000000000000000000000 + bdW tb * 2 ^ 76 + 8000000000000000000 * 2 ^ r * (4 * (lvs TM * 2 ^ 63)) : ℕ) := by
    have b1 : Bd Q 6 (lvs tb.q * 2 ^ 61 * 384000000000000000000000000) := by
      have a1 := (Bd.tev (n := 6) Bd.xv (dig_abs q.qw q.qD) tb.q).mul (Bd.int (2 ^ q.qs))
      have a2 := a1.mul (Bd.d4 (Bd.tP (hp 0 (by norm_num)) 0) (Bd.tP (hp 1 (by norm_num)) 1) (Bd.tP (hp 2 (by norm_num)) 2) (Bd.tP (hp 3 (by norm_num)) 3) (Bd.tP (hp 4 (by norm_num)) 4)
        (Bd.tP (hp 5 (by norm_num)) 5))
      refine a2.mono (by omega) ?_
      have : (2 : ℤ) ^ (q.qw - 1) * |2 ^ q.qs| ≤ 2 ^ 61 := by
        rw [abs_of_pos (by positivity), ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by have : q.qw + q.qs ≤ 62 := hqs; omega)
      have h0 : (0 : ℤ) ≤ lvs tb.q := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    have b2 : Bd (blkP 6 q.B (wsP tb t)) 6 (bdW tb * 2 ^ 76 : ℕ) := by
      have b := Bd.blkP (n := 6) (d := 6) (ws := wsP tb t) (ks := [8000000000000000000 * lv2 tb.T3, 16000000000000000000 * lv2 tb.T2, 16000000000000000000 * lv2 tb.T2,
        16000000000000000000 * lv2 tb.T2, 16000000000000000000 * lv2 tb.T2, 16000000000000000000 * lv2 tb.T2, 16000000000000000000 * lv2 tb.T2, 48000000000000000000 * lv2 tb.T1,
        48000000000000000000 * lv2 tb.T1, 48000000000000000000 * lv2 tb.T1, 48000000000000000000 * lv2 tb.T1]) hbl (by
          have c0 : Bd (8000000000000000000 : P6) 0 (8000000000000000000 : ℕ) := by
            have := Bd.int (n := 6) 8000000000000000000; simpa using this
          have cb : ∀ i, ∃ d1 d2 c : ℕ, 2 * d1 + d2 ≤ 6 ∧ (tb.T2.all fun t => Nat.ble (dgr t) d1) = true ∧ Bd (8000000000000000000 * (1 - xv 6 i * xv 6 i) : P6) d2 (c : ℤ)
              ∧ c * lv2 tb.T2 = 16000000000000000000 * lv2 tb.T2 := fun i => ⟨2, 2, 16000000000000000000, by norm_num, g2, Bd.box i, rfl⟩
          have cd : ∀ i j k, i < 6 → j < 6 → k < 6 → ∃ d1 d2 c : ℕ, 2 * d1 + d2 ≤ 6 ∧ (tb.T1.all fun t => Nat.ble (dgr t) d1) = true ∧ Bd (d3 (t i) (t j) (t k)) d2 (c : ℤ)
              ∧ c * lv2 tb.T1 = 48000000000000000000 * lv2 tb.T1 := fun i j k h1 h2 h3 =>
            ⟨1, 3, 48000000000000000000, by norm_num, g1, Bd.d3 (Bd.tP (hp i h1) i) (Bd.tP (hp j h2) j) (Bd.tP (hp k h3) k), rfl⟩
          refine .cons ⟨3, 0, 8000000000000000000, by norm_num, g3, c0, rfl⟩ (.cons (cb 0) (.cons (cb 1) (.cons (cb 2) (.cons (cb 3) (.cons (cb 4) (.cons (cb 5)
            (.cons (cd 0 1 3 ?_ ?_ ?_) (.cons (cd 0 2 4 ?_ ?_ ?_) (.cons (cd 1 2 5 ?_ ?_ ?_) (.cons (cd 3 4 5 ?_ ?_ ?_) .nil)))))))))) <;> norm_num)
      refine b.mono le_rfl (le_of_eq ?_)
      simp only [List.sum_cons, List.sum_nil, bdW]; push_cast; ring
    have b3 := (Bd.int (n := 6) (8000000000000000000 * 2 ^ r)).mul (Bd.msgS (TM := TM) q.m)
    refine ((b1.add b2).sub (b3.mono (d' := 6) (b := 8000000000000000000 * 2 ^ r * (4 * (lvs TM * 2 ^ 63))) (by omega) ?_)).mono le_rfl (le_of_eq (by push_cast; ring))
    rw [abs_of_pos (by positivity)]
    exact le_rfl
  -- the real point
  let x : ℕ → ℝ := xq Bx Y q
  have hx : ∀ i, |x i| ≤ 1 := by
    intro i
    rcases Nat.lt_or_ge i 6 with hi | hi
    · interval_cases i
      · exact xn_abs hB hY (by omega) (by omega) v01.ne
      · exact xn_abs hB hY (by omega) (by omega) (v01.trans v12).ne
      · exact xn_abs hB hY (by omega) (by omega) (v01.trans (v12.trans v23)).ne
      · exact xn_abs hB hY (by omega) (by omega) v12.ne
      · exact xn_abs hB hY (by omega) (by omega) (v12.trans v23).ne
      · exact xn_abs hB hY (by omega) (by omega) v23.ne
    · simp only [x, xq]; rw [List.getD_eq_default _ _ (by simpa using hi)]; simp
  have rt : ∀ e < 6, rv x (t e) = 2000000 * [tn Y q.v0 q.v1, tn Y q.v0 q.v2, tn Y q.v0 q.v3, tn Y q.v1 q.v2, tn Y q.v1 q.v3, tn Y q.v2 q.v3].getD e 0 := by
    intro e he
    rw [rv_tP he]
    interval_cases e
    · exact (xn_spec hB hY v01 (by omega)).2
    · exact (xn_spec hB hY (v01.trans v12) (by omega)).2
    · exact (xn_spec hB hY (v01.trans (v12.trans v23)) v3).2
    · exact (xn_spec hB hY v12 (by omega)).2
    · exact (xn_spec hB hY (v12.trans v23) v3).2
    · exact (xn_spec hB hY v23 v3).2
  have rQ : rv x Q = 0 := by
    have := d4_zero (x := fun i : Fin 4 => Y (lb (v4 q i))) (fun i => hY.1 _)
    simp only [Q, map_mul, map_d4, rt _ (by norm_num : 0 < 6), rt _ (by norm_num : 1 < 6), rt _ (by norm_num : 2 < 6), rt _ (by norm_num : 3 < 6), rt _ (by norm_num : 4 < 6),
      rt _ (by norm_num : 5 < 6)]
    exact mul_eq_zero_of_right _ this
  have rB : 0 ≤ rv x (blkP 6 q.B (wsP tb t)) := by
    refine blkP_nonneg fun w hw => ?_
    have bb : ∀ e < 6, 0 ≤ rv x (8000000000000000000 * (1 - xv 6 e * xv 6 e) : P6) := by
      intro e he
      simp only [map_mul, map_sub, map_one, rv_xv he, map_ofNat]
      have := abs_le.1 (hx e); nlinarith
    simp only [wsP, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [map_ofNat]
    · exact bb 0 (by norm_num)
    · exact bb 1 (by norm_num)
    · exact bb 2 (by norm_num)
    · exact bb 3 (by norm_num)
    · exact bb 4 (by norm_num)
    · exact bb 5 (by norm_num)
    · simp only [map_d3, rt _ (by norm_num : 0 < 6), rt _ (by norm_num : 1 < 6), rt _ (by norm_num : 3 < 6)]; exact d3_nonneg (hY.1 _) (hY.1 _) (hY.1 _)
    · simp only [map_d3, rt _ (by norm_num : 0 < 6), rt _ (by norm_num : 2 < 6), rt _ (by norm_num : 4 < 6)]; exact d3_nonneg (hY.1 _) (hY.1 _) (hY.1 _)
    · simp only [map_d3, rt _ (by norm_num : 1 < 6), rt _ (by norm_num : 2 < 6), rt _ (by norm_num : 5 < 6)]; exact d3_nonneg (hY.1 _) (hY.1 _) (hY.1 _)
    · simp only [map_d3, rt _ (by norm_num : 3 < 6), rt _ (by norm_num : 4 < 6), rt _ (by norm_num : 5 < 6)]; exact d3_nonneg (hY.1 _) (hY.1 _) (hY.1 _)
  have k := (abs_le.1 (key hL hi hbP (by exact_mod_cast hbd) kP h2 hx)).2
  have rm : ∀ l : List (ℕ × ℕ × ℕ × ℕ), (∀ y ∈ l, y ∈ q.m) → rv x (msgS TM l) = (l.map fun y =>
        mval TM y.1 (xn Bx Y (v4 q y.2.1) (v4 q y.2.2.1)) (xn Bx Y (v4 q y.2.1) (v4 q y.2.2.2)) (xn Bx Y (v4 q y.2.2.1) (v4 q y.2.2.2))).sum := by
      intro l hl
      induction l with
      | nil => simp [msgS]
      | cons y l ih =>
        rw [msgS, map_add, ih fun z hz => hl z (List.mem_cons_of_mem _ hz), List.map_cons, List.sum_cons]
        congr 1
        have a := h3 y (hl y (List.mem_cons_self ..))
        obtain ⟨⟨a1, a2, a3⟩, n1, n2, n3⟩ := ok3_iff a
        rw [msgP, map_tev, mval]
        congr 1
        funext i
        rw [tri_map (xv 6), tri_map (rv x), rv_xv (p4_lt a1 a2), rv_xv (p4_lt a1 a3), rv_xv (p4_lt a2 a3), show x (p4 y.2.1 y.2.2.1) = _ from xq_p4 Bx Y q a1 a2 n1,
          show x (p4 y.2.1 y.2.2.2) = _ from xq_p4 Bx Y q a1 a3 n2, show x (p4 y.2.2.1 y.2.2.2) = _ from xq_p4 Bx Y q a2 a3 n3]
  rw [← rm q.m fun _ h => h]
  have e : rv x P = rv x Q + rv x (blkP 6 q.B (wsP tb t)) - 8000000000000000000 * 2 ^ r * rv x (msgS TM q.m) := by
    simp only [P, map_sub, map_add, map_mul, rv_int]; push_cast; ring
  rw [e, rQ] at k
  linarith
end T21.Quad
#print axioms T21.Quad.quad_sound
