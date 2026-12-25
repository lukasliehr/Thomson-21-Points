import T21.QuadWire
import T21.QuadM2
import T21.QuadRootU
import T21.QuadClsK
import T21.BallTab
import T21.RefDuel
import T21.RefPairs

/-! # Four-point certificates: classes of pairs, balls, final inequality, main theorem -/
namespace T21.Quad
namespace K
/-- a ball: number of the table, the order of the points is a permutation -/
noncomputable def bdOk (D : BD) : Bool :=
  and (Nat.blt D.t 10) (and (allN 21 fun i => Nat.blt (pl D.s i) 21) (allN 21 fun j => allN j fun i => not (Nat.beq (pl D.s i) (pl D.s j))))
end K
noncomputable section
open Finset K
open scoped RealInnerProductSpace

/-! ### Sums -/
theorem sumL_sound {α : Type} {f : α → (List ℤ → Bool) → Bool} {F : α → ℝ → ℝ} : ∀ {l : List α}, (∀ a ∈ l, ∀ k, f a k = true → ∃ m, k m = true ∧ ∀ x, evR m x = F a x) →
    ∀ {k : List ℤ → Bool} {acc : List ℤ}, sumL f l k acc = true → ∃ m, k m = true ∧ ∀ x, evR m x = evR acc x + (l.map fun a => F a x).sum
  | [], _, k, acc, h => ⟨acc, h, fun x => by simp⟩
  | a :: l, H, k, acc, h => by
    have h' : f a (fun m => frcL (adL m acc) (sumL f l k)) = true := h
    obtain ⟨m, h1, e1⟩ := H a (List.mem_cons_self ..) _ h'
    simp only [frcL_eq] at h1
    obtain ⟨m', h2, e2⟩ := sumL_sound (fun b hb => H b (List.mem_cons_of_mem _ hb)) h1
    exact ⟨m', h2, fun x => by rw [e2, ev_adL, e1, List.map_cons, List.sum_cons]; ring⟩
theorem sumI_eq {α : Type} (f : α → ℤ) (k : ℤ → Bool) : ∀ (l : List α) (z : ℤ), sumI f l k z = k (z + (l.map f).sum)
  | [], z => by change k z = _; simp
  | a :: l, z => by change frcZ (z + f a) (sumI f l k) = _; rw [frcZ_eq, sumI_eq f k l, List.map_cons, List.sum_cons, add_assoc]
theorem castsum {α : Type} (f : α → ℤ) : ∀ l : List α, (((l.map f).sum : ℤ) : ℝ) = (l.map fun a => (f a : ℝ)).sum
  | [] => by simp
  | a :: l => by rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, castsum f l]
theorem sum_swap {α β : Type} (f : α → β → ℝ) (m : List β) : ∀ l : List α, (l.map fun a => (m.map fun b => f a b).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, List.sum_map_add, sum_swap f m l]
theorem sum_lin {α : Type} (k r : ℝ) (A B C D : α → ℝ) : ∀ l : List α, (l.map fun e => k - A e - r * (B e + C e + D e)).sum
    = l.length * k - (l.map A).sum - r * ((l.map B).sum + (l.map C).sum + (l.map D).sum)
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_lin k r A B C D l, List.length_cons]; push_cast; ring
theorem range_sum (f : ℕ → ℝ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, range_sum f n, sum_range_succ]; simp
theorem range_getD {α : Type} (F : α → ℝ) (d : α) (l : List α) : ((List.range l.length).map fun j => F (l.getD j d)).sum = (l.map F).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
theorem sum_E (F : ℕ → ℕ → ℝ) : ((List.range 21).map fun l => ((List.range l).map fun j => F j l).sum).sum = ∑ e ∈ E, F e.1.val e.2.val := by
  simp only [range_sum]
  rw [E, sum_filter, ← univ_product_univ, sum_product_right, sum_range]
  refine sum_congr rfl fun l _ => ?_
  have h := Fin.sum_univ_eq_sum_range (fun i => if i < l.val then F i l.val else 0) 21
  rw [← sum_filter (s := range 21), show (range 21).filter (· < l.val) = range l.val by ext i; simp only [mem_filter, mem_range]; have := l.2; omega] at h
  exact h.symm
theorem keysE_sum (φ : ℕ → ℝ) : (keysE.map φ).sum = ∑ e ∈ E, φ (21 * e.1.val + e.2.val) := by
  rw [keysE, sum_flatMap', ← sum_E fun j l => φ (21 * j + l)]
  simp only [List.map_map]; rfl

/-! ### The parts of a class -/
/-- unary part of a triple at the edge `f` -/
def uP (u f : ℕ) (x : ℝ) : ℝ := udg u (6 * f) * x + udg u (6 * f + 1) * x ^ 2 + udg u (6 * f + 2) * x ^ 3 + udg u (6 * f + 3) * x ^ 4 + udg u (6 * f + 4) * x ^ 5 + udg u (6 * f + 5) * x ^ 6
theorem uL_sound {u f : ℕ} {k : List ℤ → Bool} (h : uL u f k = true) : ∃ m, k m = true ∧ ∀ x, evR m x = uP u f x := by
  rw [uL, frcL_eq] at h
  refine ⟨_, h, fun x => ?_⟩
  simp only [evR, uP, show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl]
  push_cast; ring
theorem udg_eq (u n : ℕ) : dig 64 u n = udg u n := by
  rw [dig, ← Nat.shiftRight_eq_div_pow, ← Nat.and_two_pow_sub_one_eq_mod]; rfl
theorem mval_U (u : ℕ) (x y z : ℝ) : mval tb3.U u x y z = udg u 18 + (uP u 0 x + uP u 1 y + uP u 2 z) := by
  simp only [mval, tb3, tU, tev, show tri x y z 0 = x from rfl, show tri x y z 1 = y from rfl, show tri x y z 2 = z from rfl, udg_eq, uP]
  ring
/-- the ball at a pair -/
def cB (D : BD) (a b : ℕ) : ℝ := (Glue.tcZ D.t (pl D.s a) (pl D.s b) : ℝ) / 2 ^ 40
theorem baK_sound {D : BD} {p q : ℤ} {a b : ℕ} {k : List ℤ → Bool} (h : baK D p q a b k = true) :
    ∃ m, k m = true ∧ ∀ x : ℝ, evR m x = 2 ^ 120 * 64000000000000000000000000000000000000 * ((D.L : ℝ) / 2 ^ 40 * ((p + q * x) / 2000000 - cB D a b) ^ 2) := by
  simp only [baK, frcZ_eq, frcL_eq] at h
  refine ⟨_, h, fun x => ?_⟩
  simp only [evR, cB, show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, show ∀ a b : ℤ, Int.sub a b = a - b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, Int.ofNat_eq_natCast]
  push_cast; ring
theorem dvL_sound {x : ℝ} (hx : |x| ≤ 1) : ∀ l : List ℤ, |evR l x / 73786976294838206464000000000000000000000000000000000000 - evR (dvL l) x| ≤ l.length
  | [] => by simp [evR, dvL]
  | a :: l => by
    have ih := dvL_sound hx l
    have e : evR (dvL (a :: l)) x = ((a / 73786976294838206464000000000000000000000000000000000000 : ℤ) : ℝ) + x * evR (dvL l) x := rfl
    rw [e, evR, List.length_cons]
    have h1 := Int.ediv_mul_le a (show (73786976294838206464000000000000000000000000000000000000 : ℤ) ≠ 0 by norm_num)
    have h2 := Int.lt_ediv_add_one_mul_self a (show (0 : ℤ) < 73786976294838206464000000000000000000000000000000000000 by norm_num)
    generalize a / 73786976294838206464000000000000000000000000000000000000 = b at *
    have h1' := (Int.cast_le (R := ℝ)).2 h1; have h2' := (Int.cast_lt (R := ℝ)).2 h2
    push_cast at h1' h2' ⊢
    have m : |x * (evR l x / 73786976294838206464000000000000000000000000000000000000 - evR (dvL l) x)| ≤ l.length := by
      rw [abs_mul]; exact (mul_le_mul hx ih (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have m := abs_le.1 m
    have r1 : (b : ℝ) ≤ a / 73786976294838206464000000000000000000000000000000000000 := by rw [le_div_iff₀ (by norm_num)]; exact h1'
    have r2 : (a : ℝ) / 73786976294838206464000000000000000000000000000000000000 ≤ b + 1 := by rw [div_le_iff₀ (by norm_num)]; exact h2'.le
    have s : (a + x * evR l x) / 73786976294838206464000000000000000000000000000000000000 - (b + x * evR (dvL l) x)
        = (a / 73786976294838206464000000000000000000000000000000000000 - b) + x * (evR l x / 73786976294838206464000000000000000000000000000000000000 - evR (dvL l) x) := by ring
    rw [s, abs_le]
    constructor <;> linarith [m.1, m.2]

section
variable (Bx : List (ℕ × ℕ)) (G : List ℕ) (Rt : List RD) (Zs : List ZD) (Bs : List BD) (Ts : List (List TD))
/-- the terms of a pair `a < b`: `t` is the product, `x` the variable of the window -/
def tmE (a b : ℕ) (t x : ℝ) : ℝ := en t - (Bs.map fun D => (D.L : ℝ) / 2 ^ 40 * (t - cB D a b) ^ 2).sum
  - ρ * (rtU (getR Rt a) b x (2000000 * t) + rtU (getR Rt b) a x (2000000 * t) + (Zs.map fun Z => znU Z a b (2000000 * t)).sum)
end

theorem clsK_sound {Bx : List (ℕ × ℕ)} {G : List ℕ} {Rt : List RD} {Zs : List ZD} {Bs : List BD} {Ts : List (List TD)} {c : Cls} (hR : ∀ r, rdOk (getR Rt r) = true ∧ rgO (getR Rt r) = true)
    (hZ : ∀ Z ∈ Zs, znO Z = true) (h : clsK Bx G Rt Zs Bs Ts c = true) : (c.i < c.j ∧ c.j < 21) ∧ (∀ e ∈ c.E, eOk G c e = true) ∧ (∀ k ∈ c.K, kOk Ts c k = true) ∧
      ((Bx.getD (K.pno c.i c.j) (0, 0)).1 ≤ (Bx.getD (K.pno c.i c.j) (0, 0)).2 → ∀ x : ℝ, |x| ≤ 1 →
        ((c.low : ℝ) - 7) / 2 ^ 60 ≤ (c.E.map fun e => tmE Rt Zs Bs e.1 e.2.1 (tw (Bx.getD (K.pno c.i c.j) (0, 0)) x / 2000000) x).sum + (c.K.map fun k => -(1 / 2 ^ 56) * uP (getT Ts k).u (k % 3) x).sum) := by
  rw [clsK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩ := h
  refine ⟨⟨by simpa using h1, by simpa using h2⟩, List.all_eq_true.1 h3, List.all_eq_true.1 h4, fun hw x hx => ?_⟩
  generalize Bx.getD (K.pno c.i c.j) (0, 0) = w at *
  rw [frc_eq, frc_eq, frcZ_eq, frcZ_eq] at h
  have hp : ((Int.sub (Int.ofNat (Nat.add w.1 w.2)) 2000000 : ℤ) : ℝ) = w.1 + w.2 - 2000000 := by
    rw [show Int.sub (Int.ofNat (Nat.add w.1 w.2)) 2000000 = ((w.1 + w.2 : ℕ) : ℤ) - 2000000 from rfl]; push_cast; ring
  have hq : ((Int.ofNat (Nat.sub w.2 w.1) : ℤ) : ℝ) = w.2 - w.1 := by
    rw [show Int.ofNat (Nat.sub w.2 w.1) = ((w.2 - w.1 : ℕ) : ℤ) from rfl]; push_cast [Nat.cast_sub hw]; ring
  generalize Int.sub (Int.ofNat (Nat.add w.1 w.2)) 2000000 = p at *
  generalize Int.ofNat (Nat.sub w.2 w.1) = q at *
  obtain ⟨A, h, eA⟩ := sumL_sound (F := fun k x => uP (getT Ts k).u (k % 3) x) (fun k _ _ h => uL_sound h) h
  obtain ⟨D1, h, e1⟩ := sumL_sound (F := fun (e : ℕ × ℕ × ℕ) x => rtU (getR Rt e.1) e.2.1 x (p + q * x)) (fun e _ _ h => rtUK_sound (hR _).1 (hR _).2 h) h
  obtain ⟨D2, h, e2⟩ := sumL_sound (F := fun (e : ℕ × ℕ × ℕ) x => rtU (getR Rt e.2.1) e.1 x (p + q * x)) (fun e _ _ h => rtUK_sound (hR _).1 (hR _).2 h) h
  obtain ⟨D3, h, e3⟩ := sumL_sound (F := fun Z x => (c.E.map fun e => znU Z e.1 e.2.1 (p + q * x)).sum) (fun Z hz _ h => by
    obtain ⟨m, h, e⟩ := sumL_sound (F := fun (e : ℕ × ℕ × ℕ) x => znU Z e.1 e.2.1 (p + q * x)) (fun e _ _ h => znUK_sound (hZ Z hz) h) h
    exact ⟨m, h, fun x => by rw [e, evR, zero_add]⟩) h
  rw [frcL_eq] at h
  obtain ⟨A2, h, e4⟩ := sumL_sound (F := fun D x => (c.E.map fun e => 2 ^ 120 * 64000000000000000000000000000000000000 * ((D.L : ℝ) / 2 ^ 40 * ((p + q * x) / 2000000 - cB D e.1 e.2.1) ^ 2)).sum) (fun D _ _ h => by
    obtain ⟨m, h, e⟩ := sumL_sound (F := fun (e : ℕ × ℕ × ℕ) x => 2 ^ 120 * 64000000000000000000000000000000000000 * ((D.L : ℝ) / 2 ^ 40 * ((p + q * x) / 2000000 - cB D e.1 e.2.1) ^ 2)) (fun e _ _ h => baK_sound h) h
    exact ⟨m, h, fun x => by rw [e, evR, zero_add]⟩) h
  rw [Bool.and_eq_true, frcL_eq] at h
  have len : (A2.length : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_ble_eq_true h.1
  have s := scal_sound h.2 hx
  have d := (abs_le.1 ((dvL_sound hx A2).trans len)).2
  have tt : (w.1 + w.2 - 2000000 + (w.2 - w.1) * x : ℝ) = p + q * x := by rw [hp, hq]
  have t2 : tw w x = p + q * x := by rw [← tt, tw]
  rw [tt] at s
  rw [e4, ev_adL, ev_smL, ev_smL, e3, e2, e1, eA] at d
  simp only [evR, zero_add] at d
  rw [t2]
  simp only [tmE, show 2000000 * ((p + q * x) / 2000000) = (p + q * x : ℝ) by ring]
  rw [sum_lin, sum_swap (fun (e : ℕ × ℕ × ℕ) D => (D.L : ℝ) / 2 ^ 40 * ((p + q * x) / 2000000 - cB D e.1 e.2.1) ^ 2), sum_swap (fun (e : ℕ × ℕ × ℕ) Z => znU Z e.1 e.2.1 (p + q * x))]
  simp only [List.sum_map_mul_left] at d ⊢
  generalize (Bs.map fun D => (D.L : ℝ) / 2 ^ 40 * (c.E.map fun e => ((p + q * x) / 2000000 - cB D e.1 e.2.1) ^ 2).sum).sum = b at *
  generalize (Zs.map fun Z => (c.E.map fun e => znU Z e.1 e.2.1 (p + q * x)).sum).sum = z at *
  generalize (c.E.map fun e => rtU (getR Rt e.1) e.2.1 x (p + q * x)).sum = r1 at *
  generalize (c.E.map fun e => rtU (getR Rt e.2.1) e.1 x (p + q * x)).sum = r2 at *
  generalize (c.K.map fun k => uP (getT Ts k).u (k % 3) x).sum = u at *
  generalize en ((p + q * x) / 2000000) = E0 at *
  rw [div_le_iff₀ (by positivity), ρ]
  push_cast at d
  have e : (281474976710656 * (r1 + r2 + z) + 1180591620717411303424000000000000000000000000000000000000 * u + 2 ^ 120 * 64000000000000000000000000000000000000 * b) / 73786976294838206464000000000000000000000000000000000000
      = 2 ^ 60 * b + 2 ^ 60 * (1 / (2 ^ 72 * 64000000000000000000000000000000000000)) * (r1 + r2 + z) + 2 ^ 60 * (1 / 2 ^ 56) * u := by ring
  rw [e] at d
  linarith

/-! ### Members of a class -/
theorem lv (i : Label) : lb i.val = i := Fin.ext (lb_val i.2)
theorem tn_val (Y : Config) (i j : Label) : tn Y i.val j.val = ⟪Y i, Y j⟫ := by rw [tn, lv, lv]
theorem eOk_sound {Bx : List (ℕ × ℕ)} {G : List ℕ} (hG : GrpOk Bx G) {c : Cls} (h1 : c.i < c.j) (h2 : c.j < 21) {e : ℕ × ℕ × ℕ} (h : eOk G c e = true) :
    (e.1 < e.2.1 ∧ e.2.1 < 21) ∧ win Bx e.1 e.2.1 = win Bx c.i c.j ∧ Img (Gs G) (lb c.i, lb c.j) (lb e.1, lb e.2.1) := by
  simp only [eOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨a, b, g⟩, h⟩ := h
  have o := hG.ok _ (getD_mem g)
  have w := o.win _ (h1.trans h2) _ h2 h1.ne
  have a1 := o.app _ (h1.trans h2)
  have a2 := o.app _ h2
  refine ⟨⟨a, b⟩, ?_⟩
  rcases h with ⟨x, y⟩ | ⟨x, y⟩
  · rw [Nat.eq_of_beq_eq_true x] at w a1; rw [Nat.eq_of_beq_eq_true y] at w a2
    exact ⟨w, _, mem_Gs (getD_mem g), Or.inl ⟨a1, a2⟩⟩
  · rw [Nat.eq_of_beq_eq_true x] at w a1; rw [Nat.eq_of_beq_eq_true y] at w a2
    exact ⟨(win_comm _ a.ne).trans w, _, mem_Gs (getD_mem g), Or.inr ⟨a1, a2⟩⟩
theorem kOk_sound {Ts : List (List TD)} {c : Cls} {k : ℕ} (h : kOk Ts c k = true) : ∃ e ∈ c.E, e.1 = ed1 (getT Ts k) (k % 3) ∧ e.2.1 = ed2 (getT Ts k) (k % 3) := by
  simp only [kOk, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨e, he, a, b⟩ := h
  exact ⟨e, he, Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b⟩
/-- the variable of a window as a function of the product -/
def lx (w : ℕ × ℕ) (t : ℝ) : ℝ := (2000000 * t - (w.1 + w.2 - 2000000)) / (w.2 - w.1)
theorem tw_lx {w : ℕ × ℕ} (h : w.1 < w.2) (t : ℝ) : tw w (lx w t) = 2000000 * t := by
  have : (0 : ℝ) < w.2 - w.1 := by have : (w.1 : ℝ) < w.2 := by exact_mod_cast h
                                   linarith
  rw [tw, lx]; field_simp; ring
theorem lx_tw {w : ℕ × ℕ} (h : w.1 < w.2) {t x : ℝ} (e : tw w x = 2000000 * t) : lx w t = x := by
  have : (0 : ℝ) < w.2 - w.1 := by have : (w.1 : ℝ) < w.2 := by exact_mod_cast h
                                   linarith
  rw [lx, ← e, tw]; field_simp; ring

/-! ### Triples: the sum of the unary parts over the edges -/
theorem keysT_sum {Ts : List (List TD)} (hl : (Ts.all fun l => Nat.ble l.length 64) = true) (φ : TD → ℕ → ℝ) :
    ((keysT Ts).map fun k => φ (getT Ts k) (k % 3)).sum = (Ts.flatten.map fun t => φ t 0 + φ t 1 + φ t 2).sum := by
  have e : ∀ l : List (List TD), (l.flatten.map fun t => φ t 0 + φ t 1 + φ t 2).sum = (l.map fun m => (m.map fun t => φ t 0 + φ t 1 + φ t 2).sum).sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
  rw [e, keysT, sum_flatMap', ← range_getD (fun m : List TD => (m.map fun t => φ t 0 + φ t 1 + φ t 2).sum) []]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi
  have mi : Ts.getD i [] ∈ Ts := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have li : (Ts.getD i []).length ≤ 64 := by have := List.all_eq_true.1 hl _ mi; simpa using this
  rw [sum_flatMap', ← range_getD (fun t : TD => φ t 0 + φ t 1 + φ t 2) ⟨0, 0, 0, [], [], [], [], 0, 0⟩]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.1 hj
  have g : ∀ f < 3, getT Ts (192 * i + 3 * j + f) = (Ts.getD i []).getD j ⟨0, 0, 0, [], [], [], [], 0, 0⟩ ∧ (192 * i + 3 * j + f) % 3 = f := fun f hf => by
    refine ⟨?_, by omega⟩
    change List.getD (List.getD Ts ((192 * i + 3 * j + f) / 192) []) ((192 * i + 3 * j + f) / 3 % 64) _ = _
    rw [show (192 * i + 3 * j + f) / 192 = i by omega, show (192 * i + 3 * j + f) / 3 % 64 = j by omega]
  have g0 := g 0 (by norm_num); rw [add_zero] at g0
  simp only [List.map_map, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply, add_zero,
    (g 1 (by norm_num)).1, (g 1 (by norm_num)).2, (g 2 (by norm_num)).1, (g 2 (by norm_num)).2, g0.1, g0.2]
  ring

/-! ### Roots: columns of the label of the root are empty -/
theorem cl_em {K : RB} {r : ℕ} (h : List.isEmpty (List.getD K.C r []) = true) (d : ℕ) : cl K r d = ⟨0, 0⟩ := by rw [cl, List.isEmpty_iff.1 h]; rfl
theorem dotZ_em (w : ℕ) (C : Col) : dotZ w ⟨0, 0⟩ C = 0 := by simp [dotZ]
theorem aE_em {K : RB} {r : ℕ} (h : List.isEmpty (List.getD K.C r []) = true) (nd a l : ℕ) (x y : ℝ) : aE K nd a r l x y = 0 :=
  sum_eq_zero fun d _ => sum_eq_zero fun e _ => by rw [cl_em h, dotZ_em]; simp
theorem aE_em' {K : RB} {r : ℕ} (h : List.isEmpty (List.getD K.C r []) = true) (nd a l : ℕ) (x y : ℝ) : aE K nd a l r x y = 0 := by rw [aE_comm, aE_em h]
theorem emK_spec {R : RD} {r : ℕ} (h : emK R r = true) : List.isEmpty (List.getD R.K0.C r []) = true ∧ List.isEmpty (List.getD R.K1.C r []) = true ∧
    List.isEmpty (List.getD R.K2.C r []) = true ∧ List.isEmpty (List.getD R.K3.C r []) = true := by simpa only [emK, Bool.and_eq_true] using h
theorem rtE_em {R : RD} {r : ℕ} (h : emK R r = true) (l : ℕ) (x y u v w : ℝ) : rtE R r l x y u v w = 0 ∧ rtE R l r x y u v w = 0 := by
  obtain ⟨a, b, c, d⟩ := emK_spec h
  constructor <;> simp only [rtE, aE_em a, aE_em b, aE_em c, aE_em d, aE_em' a, aE_em' b, aE_em' c, aE_em' d, zero_mul, mul_zero, add_zero]
theorem rtU_em {R : RD} {r : ℕ} (h : emK R r = true) (x u : ℝ) : rtU R r x u = 0 := by
  obtain ⟨a, b, c, d⟩ := emK_spec h
  have g : gE R.K0 R.g 3 1 r x = 0 := by rw [gE]; exact sum_eq_zero fun d _ => by rw [cl_em a, dotZ_comm, dotZ_em]; simp
  simp only [rtU, aE_em a, aE_em b, aE_em c, aE_em d, g, zero_mul, mul_zero, add_zero]
theorem rtE_m {R : RD} (h : R.m = 0) (j l : ℕ) (x y u v w : ℝ) : rtE R j l x y u v w = 0 := by simp [rtE, cf, h]

theorem keysR_sum {Bx : List (ℕ × ℕ)} {Rt : List RD} (hE : ∀ r < 21, emK (getR Rt r) r = true) (Y : Config) :
    ((keysR Rt).map fun k => vR Bx Rt Y (k / 441) (k / 21 % 21) (k % 21)).sum = ∑ r : Label, ∑ e ∈ E, vR Bx Rt Y r.val e.1.val e.2.val := by
  rw [keysR, sum_flatMap', range_sum, sum_range]
  refine sum_congr rfl fun r _ => ?_
  by_cases hm : (getR Rt r.val).m = 0
  · rw [show Nat.beq (getR Rt r.val).m 0 = true by rw [hm]; rfl]
    refine (Eq.symm (sum_eq_zero fun e _ => ?_) : (0 : ℝ) = _)
    rw [vR, rtE_m hm, mul_zero]
  · rw [show Nat.beq (getR Rt r.val).m 0 = false from Bool.eq_false_iff.2 fun e => hm (Nat.eq_of_beq_eq_true e), cond_false, sum_flatMap', ← sum_E fun j l => vR Bx Rt Y r.val j l]
    refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
    have hl := List.mem_range.1 hl
    rw [sum_flatMap']
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.1 hj
    by_cases h1 : j = r.val
    · rw [show (Nat.beq j r.val).or (Nat.beq l r.val) = true from Bool.or_eq_true_iff.2 (Or.inl (by rw [h1]; exact Nat.beq_refl _)), vR, h1, (rtE_em (hE _ r.2) l _ _ _ _ _).1]; simp
    · by_cases h2 : l = r.val
      · rw [show (Nat.beq j r.val).or (Nat.beq l r.val) = true from Bool.or_eq_true_iff.2 (Or.inr (by rw [h2]; exact Nat.beq_refl _)), vR, h2, (rtE_em (hE _ r.2) j _ _ _ _ _).2]; simp
      · rw [show (Nat.beq j r.val).or (Nat.beq l r.val) = false from Bool.or_eq_false_iff.2 ⟨Bool.eq_false_iff.2 fun e => h1 (Nat.eq_of_beq_eq_true e), Bool.eq_false_iff.2 fun e => h2 (Nat.eq_of_beq_eq_true e)⟩, cond_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show (21 * (21 * r.val + j) + l) / 441 = r.val by omega, show (21 * (21 * r.val + j) + l) / 21 % 21 = j by omega, show (21 * (21 * r.val + j) + l) % 21 = l by omega]
theorem diag_sum (f : Label → Label → ℝ) (h : ∀ i, f i i = 0) : ∑ i, ∑ j, f i j = ∑ e ∈ E, (f e.1 e.2 + f e.2 e.1) := by
  have a := sum_eq_diag_pairs (fun i j => f i j + f j i) fun i j => add_comm _ _
  rw [pairs_eq] at a
  simp only [h, sum_add_distrib, add_zero, sum_const_zero, zero_add] at a
  rw [sum_comm (f := fun i j => f j i)] at a
  rw [sum_add_distrib]; linarith
end
end T21.Quad
#print axioms T21.Quad.clsK_sound
#print axioms T21.Quad.keysR_sum
