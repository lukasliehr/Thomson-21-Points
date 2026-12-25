import T21.QuadFacts

/-! # All messages of a certificate: sums on the source side and on the target side -/
namespace T21.Quad
namespace K
/-- the numbers of all messages of the quadruples -/
def keysQ (Qs : List (List QD)) : List Nat := (List.range (List.length Qs)).flatMap fun i =>
  (List.range (List.length (List.getD Qs i []))).flatMap fun j => (List.range 4).map fun f => 256 * i + 4 * j + f
/-- the numbers of all messages of the roots -/
def keysR (Rt : List RD) : List Nat := (List.range 21).flatMap fun r => cond (Nat.beq (getR Rt r).m 0) []
  ((List.range 21).flatMap fun l => (List.range l).flatMap fun j => cond (or (Nat.beq j r) (Nat.beq l r)) [] [21 * (21 * r + j) + l])
def itQ (Ts : List TD) : List Nat := Ts.flatMap fun t => t.Q.map It.k
def itR (Ts : List TD) : List Nat := Ts.flatMap fun t => t.R.map It.k
end K
noncomputable section
open Finset K
open scoped RealInnerProductSpace

theorem sum_flatMap' {α β : Type*} (g : α → List β) (F : β → ℝ) : ∀ l : List α, ((l.flatMap g).map F).sum = (l.map fun a => ((g a).map F).sum).sum
  | [] => by simp
  | a :: l => by simp [sum_flatMap' g F l]

theorem neg_sum_le {α : Type*} {c : ℝ} {e : α → ℕ} {f : α → ℝ} : ∀ {l : List α}, (∀ i ∈ l, -(c * (e i : ℝ)) ≤ f i) → -(c * ((l.map e).sum : ℕ)) ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (List.mem_cons_self ..); have h2 := neg_sum_le fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.sum_cons]; push_cast at h2 ⊢; linarith

/-- unit of the triple test in energy -/
def ρ : ℝ := 1 / (2 ^ 72 * 64000000000000000000000000000000000000)
theorem ρ_um : ρ * (um : ℝ) = 1 / 2 ^ 56 := by rw [ρ, um]; norm_num
theorem ρ_pos : 0 < ρ := by rw [ρ]; positivity
/-- `2 10^6 t` as a function of the local variable -/
def tw (p : ℕ × ℕ) (x : ℝ) : ℝ := (p.1 + p.2 - 2000000 : ℝ) + (p.2 - p.1) * x
theorem tw_xn {Bx : List (ℕ × ℕ)} (hB : boxOk Bx = true) {Y : Config} (hY : (bx Bx).Mem Y) {i j : ℕ} (hi : i < 21) (hj : j < 21) (h : i ≠ j) :
    tw (win Bx i j) (xn Bx Y i j) = 2000000 * tn Y i j := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [win_lt _ h']; exact (xn_spec hB hY h' hj).2
  · rw [win_comm _ h, win_lt _ h', xn_comm, tn_comm]; exact (xn_spec hB hY h' hi).2

/-- A message with its source and its target. -/
structure LM where
  f : ℝ → ℝ → ℝ → ℝ
  s : Fin 3 → Label
  g : Fin 3 → Label
def vl (B : Box) (Y : Config) (f : ℝ → ℝ → ℝ → ℝ) (p : Fin 3 → Label) : ℝ := f (B.x Y (p 0) (p 1)) (B.x Y (p 0) (p 2)) (B.x Y (p 1) (p 2))
def lb3 (a b c : ℕ) : Fin 3 → Label := ![lb a, lb b, lb c]
theorem vl_lb3 (Bx : List (ℕ × ℕ)) (Y : Config) (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℕ) : vl (bx Bx) Y f (lb3 a b c) = f (xn Bx Y a b) (xn Bx Y a c) (xn Bx Y b c) := rfl
theorem lb3_inj {a b c : ℕ} (ha : a < 21) (hb : b < 21) (hc : c < 21) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Function.Injective (lb3 a b c) := by
  have := lb_ne ha hb h1; have := lb_ne ha hc h2; have := lb_ne hb hc h3
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [lb3]

section
variable (Bx : List (ℕ × ℕ)) (G : List ℕ) (Qs : List (List QD)) (Rt : List RD) (t : TD)
def fD (D : ℕ) (x y z : ℝ) : ℝ := 1 / 2 ^ 56 * mval tb3.M D x y z
def fR (r j l : ℕ) (x y z : ℝ) : ℝ := ρ * rtE (getR Rt r) j l x y (tw (win Bx r j) x) (tw (win Bx r l) y) (tw (win Bx j l) z)
def lmQ (x : It) : LM := ⟨fD ((getQ Qs x.k).M (x.k % 4)), lb3 (lab G t x x.a) (lab G t x x.b) (lab G t x x.c), lb3 (v3 t x.a) (v3 t x.b) (v3 t x.c)⟩
def lmR (x : It) : LM := ⟨fR Bx Rt (lab G t x x.a) (lab G t x x.b) (lab G t x x.c), lb3 (lab G t x x.a) (lab G t x x.b) (lab G t x x.c), lb3 (v3 t x.a) (v3 t x.b) (v3 t x.c)⟩
def lmN (x : ℕ × It) : List LM := [⟨fD x.1, lb3 t.v0 t.v1 t.v2, lb3 (v3 t x.2.a) (v3 t x.2.b) (v3 t x.2.c)⟩, ⟨fun a b c => -fD x.1 a b c, lb3 t.v0 t.v1 t.v2, lb3 t.v0 t.v1 t.v2⟩]
/-- all messages of a triple -/
def trL : List LM := t.Q.map (lmQ G Qs t) ++ t.R.map (lmR Bx G Rt t) ++ t.N.flatMap (lmN t)
/-- what the test of a triple says -/
structure TOk : Prop where
  v : t.v0 < t.v1 ∧ t.v1 < t.v2 ∧ t.v2 < 21
  q : ∀ x ∈ t.Q, qC G Qs t x
  r : ∀ x ∈ t.R, rC G t x
  n : ∀ x ∈ t.N, nC G t x.2
  h : ∀ {Y : Config}, (bx Bx).Mem Y →
      um * (t.Q.map fun x => mval tb3.M ((getQ Qs x.k).M (x.k % 4)) (xt Bx Y t x.a x.b) (xt Bx Y t x.a x.c) (xt Bx Y t x.b x.c)).sum
      + (t.R.map fun x => rtE (getR Rt (lab G t x x.a)) (lab G t x x.b) (lab G t x x.c) (xt Bx Y t x.a x.b) (xt Bx Y t x.a x.c) (wt3 Y t x.a x.b) (wt3 Y t x.a x.c) (wt3 Y t x.b x.c)).sum
      + um * (t.N.map fun x => mval tb3.M x.1 (xt Bx Y t x.2.a x.2.b) (xt Bx Y t x.2.a x.2.c) (xt Bx Y t x.2.b x.2.c) - mval tb3.M x.1 (xt Bx Y t 0 1) (xt Bx Y t 0 2) (xt Bx Y t 1 2)).sum
      ≤ t.e + um * mval tb3.U t.u (xt Bx Y t 0 1) (xt Bx Y t 0 2) (xt Bx Y t 1 2)
end

theorem tok_of {Bx : List (ℕ × ℕ)} (hB : boxOk Bx = true) {G : List ℕ} {Qs : List (List QD)} {Rt : List RD} (hR : ∀ r, rdOk (getR Rt r) = true) {l : List TD}
    (h : tripsK 256 Bx G Qs Rt tb3 l = true) : ∀ t ∈ l, TOk Bx G Qs Rt t := fun t ht => by
  obtain ⟨a, b, c, d, e⟩ := trip_sound hB tb3_ok inj3 hR (tripsK_mem h t ht); exact ⟨a, b, c, d, e⟩

section
variable {Bx : List (ℕ × ℕ)} {G : List ℕ} {Qs : List (List QD)} {Rt : List RD} {t : TD}
theorem TOk.vlt (h : TOk Bx G Qs Rt t) {i : ℕ} (hi : i < 3) : v3 t i < 21 := by
  obtain ⟨a, b, c⟩ := h.v
  interval_cases i
  · change t.v0 < 21; omega
  · change t.v1 < 21; omega
  · change t.v2 < 21; omega
theorem TOk.vne (h : TOk Bx G Qs Rt t) {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) : v3 t i ≠ v3 t j := by
  obtain ⟨a, b, c⟩ := h.v
  interval_cases i <;> interval_cases j
  · exact absurd rfl hij
  · change t.v0 ≠ t.v1; omega
  · change t.v0 ≠ t.v2; omega
  · change t.v1 ≠ t.v0; omega
  · exact absurd rfl hij
  · change t.v1 ≠ t.v2; omega
  · change t.v2 ≠ t.v0; omega
  · change t.v2 ≠ t.v1; omega
  · exact absurd rfl hij
theorem getD_mem {G : List ℕ} {i : ℕ} (h : i < G.length) : G.getD i 0 ∈ G := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem lab3 (hG : GrpOk Bx G) (h : TOk Bx G Qs Rt t) {x : It} (hx : okS x.a x.b x.c = true) (hg : x.g < G.length) :
    Function.Injective (lb3 (v3 t x.a) (v3 t x.b) (v3 t x.c)) ∧ ∃ p ∈ Gs G, ∀ a, lb3 (lab G t x x.a) (lab G t x x.b) (lab G t x x.c) a = p (lb3 (v3 t x.a) (v3 t x.b) (v3 t x.c) a) := by
  obtain ⟨⟨ha, hb, hc⟩, n1, n2, n3⟩ := okS_iff hx
  have o := hG.ok _ (getD_mem hg)
  refine ⟨lb3_inj (h.vlt ha) (h.vlt hb) (h.vlt hc) (h.vne ha hb n1) (h.vne ha hc n2) (h.vne hb hc n3), _, mem_Gs (getD_mem hg), fun i => ?_⟩
  fin_cases i
  · exact (o.app _ (h.vlt ha)).symm
  · exact (o.app _ (h.vlt hb)).symm
  · exact (o.app _ (h.vlt hc)).symm

theorem trL_ok (hG : GrpOk Bx G) (h : TOk Bx G Qs Rt t) : ∀ m ∈ trL Bx G Qs Rt t, Function.Injective m.g ∧ ∃ p ∈ Gs G, ∀ a, m.s a = p (m.g a) := by
  intro m hm
  rw [trL, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm; exact lab3 hG h (h.q x hx).1 (h.q x hx).2.1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm; exact lab3 hG h (h.r x hx).1 (h.r x hx).2.1
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.n x hx
    simp only [lmN, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have := lab3 hG h h1 h2; rw [h3, h4, h5] at this; exact this
    · exact ⟨lb3_inj (h.vlt (by norm_num : 0 < 3)) (h.vlt (by norm_num : 1 < 3)) (h.vlt (by norm_num : 2 < 3)) (h.vne (by norm_num) (by norm_num) (by norm_num : (0 : ℕ) ≠ 1))
        (h.vne (by norm_num) (by norm_num) (by norm_num : (0 : ℕ) ≠ 2)) (h.vne (by norm_num) (by norm_num) (by norm_num : (1 : ℕ) ≠ 2)), 1, hG.one, fun _ => rfl⟩

/-- the messages at their targets -/
theorem tgt_le (hB : boxOk Bx = true) (hG : GrpOk Bx G) (h : TOk Bx G Qs Rt t) {Y : Config} (hY : (bx Bx).Mem Y) :
    ((trL Bx G Qs Rt t).map fun m => vl (bx Bx) Y m.f m.g).sum ≤ ρ * t.e + 1 / 2 ^ 56 * mval tb3.U t.u (xn Bx Y t.v0 t.v1) (xn Bx Y t.v0 t.v2) (xn Bx Y t.v1 t.v2) := by
  have k := mul_le_mul_of_nonneg_left (h.h hY) ρ_pos.le
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ρ_um] at k
  refine le_trans (le_of_eq ?_) k
  rw [trL, List.map_append, List.map_append, List.sum_append, List.sum_append]
  congr 1
  · congr 1
    · rw [List.map_map, ← List.sum_map_mul_left]; rfl
    · rw [List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      obtain ⟨h1, h2, -⟩ := h.r x hx
      obtain ⟨⟨ha, hb, hc⟩, n1, n2, n3⟩ := okS_iff h1
      have o := hG.ok _ (getD_mem h2)
      change fR Bx Rt _ _ _ (xn Bx Y (v3 t x.a) (v3 t x.b)) (xn Bx Y (v3 t x.a) (v3 t x.c)) (xn Bx Y (v3 t x.b) (v3 t x.c)) = _
      rw [fR, lab, lab, lab, o.win _ (h.vlt ha) _ (h.vlt hb) (h.vne ha hb n1), o.win _ (h.vlt ha) _ (h.vlt hc) (h.vne ha hc n2), o.win _ (h.vlt hb) _ (h.vlt hc) (h.vne hb hc n3),
        tw_xn hB hY (h.vlt ha) (h.vlt hb) (h.vne ha hb n1), tw_xn hB hY (h.vlt ha) (h.vlt hc) (h.vne ha hc n2), tw_xn hB hY (h.vlt hb) (h.vlt hc) (h.vne hb hc n3)]
      rfl
  · rw [sum_flatMap', ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [lmN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vl_lb3, fD]
    simp only [xt, show v3 t 0 = t.v0 from rfl, show v3 t 1 = t.v1 from rfl, show v3 t 2 = t.v2 from rfl]
    ring

variable (Bx Qs) in
/-- value of the message `k` of a quadruple at its source -/
def vQ (Y : Config) (k : ℕ) : ℝ := (fun q => fD (q.M (k % 4)) (xn Bx Y (v4 q (qf (k % 4) 0)) (v4 q (qf (k % 4) 1))) (xn Bx Y (v4 q (qf (k % 4) 0)) (v4 q (qf (k % 4) 2)))
  (xn Bx Y (v4 q (qf (k % 4) 1)) (v4 q (qf (k % 4) 2)))) (getQ Qs k)
variable (Bx Rt) in
/-- message of the root `r` at the labels `j, l` of `Y` -/
def vR (Y : Config) (r j l : ℕ) : ℝ := ρ * rtE (getR Rt r) j l (xn Bx Y r j) (xn Bx Y r l) (2000000 * tn Y r j) (2000000 * tn Y r l) (2000000 * tn Y j l)

/-- the messages at their sources -/
theorem src_eq (hB : boxOk Bx = true) (hG : GrpOk Bx G) (h : TOk Bx G Qs Rt t) {Y : Config} (hY : (bx Bx).Mem Y) :
    ((trL Bx G Qs Rt t).map fun m => vl (bx Bx) Y m.f m.s).sum = ((t.Q.map It.k).map (vQ Bx Qs Y)).sum + ((t.R.map It.k).map fun k => vR Bx Rt Y (k / 441) (k / 21 % 21) (k % 21)).sum := by
  rw [trL, List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_map, List.map_map, List.map_map, List.map_map]
  have e3 : ((t.N.flatMap (lmN t)).map fun m => vl (bx Bx) Y m.f m.s).sum = 0 := by
    rw [sum_flatMap']
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
    simp only [lmN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vl_lb3]; ring
  rw [e3, add_zero]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    obtain ⟨-, -, h3, h4, h5⟩ := h.q x hx
    change fD _ (xn Bx Y (lab G t x x.a) (lab G t x x.b)) (xn Bx Y (lab G t x x.a) (lab G t x x.c)) (xn Bx Y (lab G t x x.b) (lab G t x x.c)) = _
    rw [h3, h4, h5]; rfl
  · refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    obtain ⟨h1, h2, h3⟩ := h.r x hx
    obtain ⟨⟨ha, hb, hc⟩, n1, n2, n3⟩ := okS_iff h1
    have o := hG.ok _ (getD_mem h2)
    have la : lab G t x x.a < 21 := o.lt _ (h.vlt ha)
    have lb' : lab G t x x.b < 21 := o.lt _ (h.vlt hb)
    have lc : lab G t x x.c < 21 := o.lt _ (h.vlt hc)
    have m1 : lab G t x x.a ≠ lab G t x x.b := o.inj _ (h.vlt ha) _ (h.vlt hb) (h.vne ha hb n1)
    have m2 : lab G t x x.a ≠ lab G t x x.c := o.inj _ (h.vlt ha) _ (h.vlt hc) (h.vne ha hc n2)
    have m3 : lab G t x x.b ≠ lab G t x x.c := o.inj _ (h.vlt hb) _ (h.vlt hc) (h.vne hb hc n3)
    change fR Bx Rt _ _ _ (xn Bx Y (lab G t x x.a) (lab G t x x.b)) (xn Bx Y (lab G t x x.a) (lab G t x x.c)) (xn Bx Y (lab G t x x.b) (lab G t x x.c)) = vR Bx Rt Y (x.k / 441) (x.k / 21 % 21) (x.k % 21)
    rw [show x.k / 441 = lab G t x x.a by rw [h3]; omega, show x.k / 21 % 21 = lab G t x x.b by rw [h3]; omega, show x.k % 21 = lab G t x x.c by rw [h3]; omega, vR, fR, tw_xn hB hY la lb' m1, tw_xn hB hY la lc m2,
      tw_xn hB hY lb' lc m3]
end

/-! ### The quadruples -/
/-- sum of the bounds of the quadruples -/
def K.eQ (Qs : List (List QD)) : ℕ := ((List.range (List.length Qs)).map fun i => ((List.range (List.length (List.getD Qs i []))).map fun j => (getQ Qs (256 * i + 4 * j)).e).sum).sum
theorem quads_ge {Bx : List (ℕ × ℕ)} (hB : boxOk Bx = true) {Qs : List (List QD)} (hl : (Qs.all fun l => Nat.ble l.length 64) = true)
    (hQ : ∀ l ∈ Qs, quadsK 160 16 Bx tb6 tM l = true) {Y : Config} (hY : (bx Bx).Mem Y) :
    -(1 / (8000000000000000000 * 2 ^ 72) * (eQ Qs : ℝ)) ≤ ((keysQ Qs).map (vQ Bx Qs Y)).sum := by
  rw [keysQ, sum_flatMap', eQ]
  refine neg_sum_le fun i hi => ?_
  have hi := List.mem_range.1 hi
  have mi : Qs.getD i [] ∈ Qs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have li : (Qs.getD i []).length ≤ 64 := by have := List.all_eq_true.1 hl _ mi; simpa using this
  rw [sum_flatMap']
  refine neg_sum_le fun j hj => ?_
  have hj := List.mem_range.1 hj
  have g : ∀ f < 4, getQ Qs (256 * i + 4 * j + f) = (Qs.getD i []).getD j ⟨0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0⟩ := fun f hf => by
    change List.getD (List.getD Qs ((256 * i + 4 * j + f) / 256) []) ((256 * i + 4 * j + f) / 4 % 64) _ = _
    rw [show (256 * i + 4 * j + f) / 256 = i by omega, show (256 * i + 4 * j + f) / 4 % 64 = j by omega]
  have mj : (Qs.getD i []).getD j ⟨0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0⟩ ∈ Qs.getD i [] := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have q := quad_sound hB tb6_ok inj6 (quadsK_mem (hQ _ mi) _ mj) hY
  have g0 := g 0 (by norm_num); rw [add_zero] at g0
  simp only [Function.comp_apply, List.map_map, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vQ, g 0 (by norm_num), g 1 (by norm_num),
    g 2 (by norm_num), g 3 (by norm_num), g0, show (256 * i + 4 * j + 0) % 4 = 0 by omega, show (256 * i + 4 * j + 1) % 4 = 1 by omega, show (256 * i + 4 * j + 2) % 4 = 2 by omega,
    show (256 * i + 4 * j + 3) % 4 = 3 by omega]
  generalize (Qs.getD i []).getD j ⟨0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0⟩ = q0 at q ⊢
  simp only [QD.m, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at q
  change -(1 / (8000000000000000000 * 2 ^ 72) * (q0.e : ℝ)) ≤ fD q0.M0 (xn Bx Y (v4 q0 0) (v4 q0 1)) (xn Bx Y (v4 q0 0) (v4 q0 2)) (xn Bx Y (v4 q0 1) (v4 q0 2))
    + (fD q0.M1 (xn Bx Y (v4 q0 0) (v4 q0 1)) (xn Bx Y (v4 q0 0) (v4 q0 3)) (xn Bx Y (v4 q0 1) (v4 q0 3))
    + (fD q0.M2 (xn Bx Y (v4 q0 0) (v4 q0 2)) (xn Bx Y (v4 q0 0) (v4 q0 3)) (xn Bx Y (v4 q0 2) (v4 q0 3))
    + (fD q0.M3 (xn Bx Y (v4 q0 1) (v4 q0 2)) (xn Bx Y (v4 q0 1) (v4 q0 3)) (xn Bx Y (v4 q0 2) (v4 q0 3)) + 0)))
  simp only [fD, tb3_M]
  have := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ 1 / (8000000000000000000 * 2 ^ 72))
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
  ring
end
end T21.Quad
#print axioms T21.Quad.quads_ge
#print axioms T21.Quad.src_eq
#print axioms T21.Quad.tgt_le
