import T21.QuadCls

/-! # Four-point certificates: the main theorem of the checker -/
namespace T21.Quad
noncomputable section
open Finset K
open scoped RealInnerProductSpace

/-! ### Balls -/
theorem bdOk_sound {D : BD} (h : bdOk D = true) : D.t < 10 ∧ ∀ i : Label, (sym D.s i).val = pl D.s i.val := by
  simp only [bdOk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, a, b⟩ := h
  have h1 : ∀ i < 21, pl D.s i < 21 := fun i hi => by simpa using allN_iff a i hi
  have h2 : ∀ j < 21, ∀ i < j, pl D.s i ≠ pl D.s j := fun j hj i hi => by
    have := allN_iff (allN_iff b j hj) i hi
    rw [Bool.not_eq_true'] at this; exact Nat.ne_of_beq_eq_false this
  have hb : Function.Bijective (fun i : Label => lb (pl D.s i.val)) := Finite.injective_iff_bijective.1 fun i j e => by
    by_contra hij
    have e' : pl D.s i = pl D.s j := by rw [← lb_val (h1 i i.2), ← lb_val (h1 j j.2)]; exact congrArg Fin.val e
    rcases lt_or_gt_of_ne (fun e' => hij (Fin.ext e') : i.val ≠ j.val) with c | c
    · exact h2 j j.2 i c e'
    · exact h2 i i.2 j c e'.symm
  refine ⟨h0, fun i => ?_⟩
  rw [sym, dif_pos hb]; exact lb_val (h1 i i.2)
/-- from the products of a ball to the table -/
theorem ball_has {D : BD} (h : bdOk D = true) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (p : Sym) (hd : dev (fun i j => cB D i.val j.val) (fun i => Y (p i)) < (Glue.tr D.t : ℝ) ^ 2 / 10 ^ 8) :
    ∃ t, (Glue.T t).Has Y := by
  obtain ⟨h0, h1⟩ := bdOk_sound h
  refine ⟨⟨D.t, h0⟩, (sym D.s).symm.trans p, ?_⟩
  have g := Glue.gram_lt_of_dev (c := fun i j => cB D i.val j.val) (X := (Glue.T ⟨D.t, h0⟩).X ∘ sym D.s) (Y := fun i => Y (p i)) (ε := 1 / 2 ^ 31) (G := (Glue.T ⟨D.t, h0⟩).G) (by norm_num)
    (fun i => Glue.T_norm _ _) (fun i => hY _) (fun i j _ => by
      have := Glue.T_prod ⟨D.t, h0⟩ (sym D.s i) (sym D.s j)
      rw [Glue.cT, h1, h1] at this
      exact this) hd (by
      change (Glue.tr D.t : ℝ) ^ 2 / 10 ^ 8 + _ ≤ (Glue.tr D.t : ℝ) ^ 2 / 10 ^ 8 + 1 / 10 ^ 6
      norm_num)
  rw [← Ref.gram_perm _ _ (sym D.s)]
  convert g using 2
  funext i
  simp

/-! ### The final inequality -/
theorem finK_sound {Qs : List (List QD)} {Rt : List RD} {Zs : List ZD} {Bs : List BD} {Ts : List (List TD)} {Cs : List Cls} (hR : ∀ r, rdOk (getR Rt r) = true ∧ rgO (getR Rt r) = true)
    (hZ : ∀ Z ∈ Zs, znO Z = true) (h : finK Qs Rt Zs Bs Ts Cs = true) :
    U < (Cs.map fun c => ((c.low : ℝ) - 7) / 2 ^ 60).sum + (Bs.map fun D => (D.L : ℝ) / 2 ^ 40 * ((Glue.tr D.t : ℝ) ^ 2 / 10 ^ 8)).sum
      - ((1 / (8000000000000000000 * 2 ^ 72) * (eQ Qs : ℝ) + ρ * (∑ r : Label, (rtC (getR Rt r.val) : ℝ) + (Zs.map fun Z => (znC Z : ℝ)).sum))
        + (ρ * (Ts.flatten.map fun t => (t.e : ℝ)).sum + 1 / 2 ^ 56 * (Ts.flatten.map fun t => (udg t.u 18 : ℝ)).sum)) := by
  simp only [finK, sumI_eq, frc_eq, zero_add] at h
  have h := nng_iff h
  have e1 : ((Cs.map fun c => Int.sub c.low 7).sum : ℝ) = (Cs.map fun c => ((c.low : ℝ) - 7)).sum := by
    rw [castsum]; exact congrArg List.sum (List.map_congr_left fun c _ => by rw [show Int.sub c.low 7 = c.low - 7 from rfl]; push_cast; ring)
  have e2 : ((Bs.map fun b => Int.ofNat (Nat.mul b.L (Nat.mul (Glue.tr b.t) (Glue.tr b.t)))).sum : ℝ) = (Bs.map fun D => (D.L : ℝ) * (Glue.tr D.t : ℝ) ^ 2).sum := by
    rw [castsum]; exact congrArg List.sum (List.map_congr_left fun b _ => by
      rw [show Int.ofNat (Nat.mul b.L (Nat.mul (Glue.tr b.t) (Glue.tr b.t))) = ((b.L * (Glue.tr b.t * Glue.tr b.t) : ℕ) : ℤ) from rfl]; push_cast; ring)
  have e3 : ((Ts.flatten.map fun t => Int.ofNat t.e).sum : ℝ) = (Ts.flatten.map fun t => (t.e : ℝ)).sum := by
    rw [castsum]; exact congrArg List.sum (List.map_congr_left fun b _ => by rw [show Int.ofNat b.e = (b.e : ℤ) from rfl]; push_cast; ring)
  have e4 : (((List.range 21).map fun r => rtCK (getR Rt r)).sum : ℝ) = ∑ r : Label, (rtC (getR Rt r.val) : ℝ) := by
    rw [castsum, range_sum (fun r => ((rtCK (getR Rt r) : ℤ) : ℝ)), sum_range]; exact sum_congr rfl fun r _ => by rw [rtCK_eq (hR _).1 (hR _).2]
  have e5 : ((Zs.map fun Z => Int.mul (cfK Z.m Z.s 1024000000000000000000000000000000000000) (List.sum ((List.range 21).map fun i => dotI Z.w (zcl Z i) (zcl Z i)))).sum : ℝ) = (Zs.map fun Z => (znC Z : ℝ)).sum := by
    rw [castsum]; refine congrArg List.sum (List.map_congr_left fun Z hz => ?_)
    obtain ⟨-, ⟨w1, w2⟩, hn⟩ := znO_spec (hZ Z hz)
    rw [znC, cfK_eq]; congr 2
    have : ∀ (f : ℕ → ℤ) n, ((List.range n).map f).sum = ∑ i ∈ range n, f i := fun f n => by
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
    rw [this]; exact sum_congr rfl fun i _ => dotI_eq w1 w2 (hn i)
  have e6 := castsum (fun t : TD => udg t.u 18) Ts.flatten
  have e7 : eQK Qs = eQ Qs := rfl
  rw [e7] at h
  simp only [show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, show ∀ a b : ℤ, Int.add a b = a + b from fun _ _ => rfl, show ∀ a b : ℤ, Int.sub a b = a - b from fun _ _ => rfl] at h e1 e5
  have h := (Int.cast_le (R := ℝ)).2 h
  simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, e3, e4, e5, e6, show Int.ofNat (eQ Qs) = ((eQ Qs : ℕ) : ℤ) from rfl, Int.cast_natCast] at h
  rw [e1, e2] at h
  rw [show (Cs.map fun c => ((c.low : ℝ) - 7) / 2 ^ 60).sum = 1 / 2 ^ 60 * (Cs.map fun c => ((c.low : ℝ) - 7)).sum by rw [← List.sum_map_mul_left]; exact congrArg List.sum (List.map_congr_left fun c _ => by ring),
    show (Bs.map fun D => (D.L : ℝ) / 2 ^ 40 * ((Glue.tr D.t : ℝ) ^ 2 / 10 ^ 8)).sum = 1 / (2 ^ 40 * 10 ^ 8) * (Bs.map fun D => (D.L : ℝ) * (Glue.tr D.t : ℝ) ^ 2).sum by
      rw [← List.sum_map_mul_left]; exact congrArg List.sum (List.map_congr_left fun c _ => by ring), U, ρ]
  generalize (Cs.map fun c => ((c.low : ℝ) - 7)).sum = a1 at *
  generalize (Bs.map fun D => (D.L : ℝ) * (Glue.tr D.t : ℝ) ^ 2).sum = a2 at *
  generalize (Ts.flatten.map fun t => (t.e : ℝ)).sum = a3 at *
  generalize ∑ r : Label, (rtC (getR Rt r.val) : ℝ) = a4 at *
  generalize (Zs.map fun Z => (znC Z : ℝ)).sum = a5 at *
  generalize (Ts.flatten.map fun t => (udg t.u 18 : ℝ)).sum = a6 at *
  linarith

/-! ### The main theorem -/
/-- tests of the roots -/
def K.rtsK (Rt : List RD) : Bool := and (List.all Rt fun R => and (rdOk R) (rgO R)) (allN 21 fun r => emK (getR Rt r) r)
theorem rtsK_sound {Rt : List RD} (h : rtsK Rt = true) : (∀ r, rdOk (getR Rt r) = true ∧ rgO (getR Rt r) = true) ∧ ∀ r < 21, emK (getR Rt r) r = true := by
  rw [rtsK, Bool.and_eq_true] at h
  refine ⟨fun r => ?_, allN_iff h.2⟩
  have := getD_ok (p := fun R => and (rdOk R) (rgO R)) (d := ⟨0, ⟨0, 0⟩, ⟨1, 0, []⟩, ⟨1, 0, []⟩, ⟨1, 0, []⟩, ⟨1, 0, []⟩⟩) h.1 (by decide +kernel) r
  rwa [Bool.and_eq_true] at this
theorem fsum_list {ι β : Type} (s : Finset ι) (f : ι → β → ℝ) : ∀ l : List β, ∑ e ∈ s, (l.map fun b => f e b).sum = (l.map fun b => ∑ e ∈ s, f e b).sum
  | [] => by simp
  | b :: l => by simp only [List.map_cons, List.sum_cons, sum_add_distrib, fsum_list s f l]
theorem perm_sum {l l' : List ℕ} (h : permK l l' = true) (f : ℕ → ℝ) : (l.map f).sum = (l'.map f).sum := ((perm_sound h).map f).sum_eq

section
variable (Bx : List (ℕ × ℕ)) (Rt : List RD) (Zs : List ZD) (Bs : List BD) (Ts : List (List TD))
/-- the terms of a class -/
def Wc (c : Cls) : List ((Label × Label) × (ℝ → ℝ)) :=
  (c.E.map fun e => ((lb e.1, lb e.2.1), fun t => tmE Rt Zs Bs e.1 e.2.1 t (lx (win Bx c.i c.j) t)))
    ++ c.K.map fun k => ((lb (ed1 (getT Ts k) (k % 3)), lb (ed2 (getT Ts k) (k % 3))), fun t => -(1 / 2 ^ 56) * uP (getT Ts k).u (k % 3) (lx (win Bx c.i c.j) t))
def A1 (Z : Config) : ℝ := ρ * (∑ r : Label, ∑ j : Label, rtU (getR Rt r.val) j.val (xn Bx Z r.val j.val) (2000000 * tn Z r.val j.val)
  + (Zs.map fun Q => ∑ e ∈ E, znU Q e.1.val e.2.val (2000000 * tn Z e.1.val e.2.val)).sum)
def uX (Z : Config) (t : TD) (f : ℕ) : ℝ := -(1 / 2 ^ 56) * uP t.u f (xn Bx Z (ed1 t f) (ed2 t f))
def A2 (Z : Config) : ℝ := -(Ts.flatten.map fun t => uX Bx Z t 0 + uX Bx Z t 1 + uX Bx Z t 2).sum
end

section
variable {Bx : List (ℕ × ℕ)} {G : List ℕ} {Qs : List (List QD)} {Rt : List RD} {Zs : List ZD} {Bs : List BD} {Ts : List (List TD)} {Cs : List Cls}
theorem H1' (hB : boxOk Bx = true) (hG : GrpOk Bx G) (hlQ : (Qs.all fun l => Nat.ble l.length 64) = true) (hQ : ∀ l ∈ Qs, quadsK 160 16 Bx tb6 tM l = true)
    (tok : ∀ t ∈ Ts.flatten, TOk Bx G Qs Rt t) (hR : ∀ r, rdOk (getR Rt r) = true ∧ rgO (getR Rt r) = true) (hE : ∀ r < 21, emK (getR Rt r) r = true) (hZ : ∀ Z ∈ Zs, znO Z = true)
    (pQ : permK (itQ Ts.flatten) (keysQ Qs) = true) (pR : permK (itR Ts.flatten) (keysR Rt) = true) {Y : Config} (hY : (bx Bx).Mem Y) :
    0 ≤ (1 / (8000000000000000000 * 2 ^ 72) * (eQ Qs : ℝ) + ρ * (∑ r : Label, (rtC (getR Rt r.val) : ℝ) + (Zs.map fun Z => (znC Z : ℝ)).sum))
      + ((Ts.flatten.flatMap (trL Bx G Qs Rt)).map fun m => vl (bx Bx) Y m.f m.s).sum + A1 Bx Rt Zs Y := by
  have s : ((Ts.flatten.flatMap (trL Bx G Qs Rt)).map fun m => vl (bx Bx) Y m.f m.s).sum = ((keysQ Qs).map (vQ Bx Qs Y)).sum + ∑ r : Label, ∑ e ∈ E, vR Bx Rt Y r.val e.1.val e.2.val := by
    rw [sum_flatMap', List.map_congr_left fun t ht => src_eq hB hG (tok t ht) hY, List.sum_map_add, ← sum_flatMap' (fun t : TD => t.Q.map It.k) (vQ Bx Qs Y),
      ← sum_flatMap' (fun t : TD => t.R.map It.k) (fun k => vR Bx Rt Y (k / 441) (k / 21 % 21) (k % 21)), ← keysR_sum hE Y]
    exact congrArg₂ (· + ·) (perm_sum pQ _) (perm_sum pR _)
  have q := quads_ge hB hlQ hQ hY
  have r : ∀ r : Label, 0 ≤ ∑ e ∈ E, vR Bx Rt Y r.val e.1.val e.2.val + ρ * (∑ j : Label, rtU (getR Rt r.val) j.val (xn Bx Y r.val j.val) (2000000 * tn Y r.val j.val) + rtC (getR Rt r.val)) := fun r => by
    have h := mul_nonneg ρ_pos.le (root_sound (hR r.val).1 hY.1 r fun j => xn Bx Y r.val j.val)
    refine h.trans (le_of_eq ?_)
    simp only [vR, tn_val, ← mul_sum]; ring
  have r' := sum_nonneg fun i (_ : i ∈ (univ : Finset Label)) => r i
  have z : 0 ≤ (Zs.map fun Q => ∑ e ∈ E, znU Q e.1.val e.2.val (2000000 * tn Y e.1.val e.2.val)).sum + (Zs.map fun Z => (znC Z : ℝ)).sum := by
    rw [← List.sum_map_add]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨Q, hq, rfl⟩ := List.mem_map.1 hx
    have := zon_sound (hZ Q hq) hY.1
    simp only [tn_val]; exact this
  have z := mul_nonneg ρ_pos.le z
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at r'
  rw [s, A1]
  linarith

theorem H2' (hB : boxOk Bx = true) (hG : GrpOk Bx G) (tok : ∀ t ∈ Ts.flatten, TOk Bx G Qs Rt t) {Y : Config} (hY : (bx Bx).Mem Y) :
    ((Ts.flatten.flatMap (trL Bx G Qs Rt)).map fun m => vl (bx Bx) Y m.f m.g).sum
      ≤ (ρ * (Ts.flatten.map fun t => (t.e : ℝ)).sum + 1 / 2 ^ 56 * (Ts.flatten.map fun t => (udg t.u 18 : ℝ)).sum) + A2 Bx Ts Y := by
  rw [sum_flatMap']
  refine (List.sum_le_sum fun t ht => tgt_le hB hG (tok t ht) hY).trans (le_of_eq ?_)
  simp only [mval_U, A2]
  generalize Ts.flatten = l
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, ih, uX]
    rw [show ed1 t 0 = t.v0 from rfl, show ed2 t 0 = t.v1 from rfl, show ed1 t 1 = t.v0 from rfl, show ed2 t 1 = t.v2 from rfl, show ed1 t 2 = t.v1 from rfl, show ed2 t 2 = t.v2 from rfl]
    ring

theorem tmE_sum (Z : Config) (hZ : ∀ i, ‖Z i‖ = 1) (hE : ∀ r < 21, emK (getR Rt r) r = true) :
    ∑ e ∈ E, tmE Rt Zs Bs e.1.val e.2.val (tn Z e.1.val e.2.val) (xn Bx Z e.1.val e.2.val)
      = energy Z - (Bs.map fun D => (D.L : ℝ) / 2 ^ 40 * dev (fun i j => cB D i.val j.val) Z).sum - A1 Bx Rt Zs Z := by
  have d := diag_sum (fun i j => rtU (getR Rt i.val) j.val (xn Bx Z i.val j.val) (2000000 * tn Z i.val j.val)) fun i => rtU_em (hE _ i.2) _ _
  have e : energy Z = ∑ e ∈ E, en (tn Z e.1.val e.2.val) := by
    rw [energy_eq_pairs, pairs_eq]; exact sum_congr rfl fun e _ => by rw [tn_val, en_inner hZ]
  have b : (Bs.map fun D => (D.L : ℝ) / 2 ^ 40 * dev (fun i j => cB D i.val j.val) Z).sum = ∑ e ∈ E, (Bs.map fun D => (D.L : ℝ) / 2 ^ 40 * (tn Z e.1.val e.2.val - cB D e.1.val e.2.val) ^ 2).sum := by
    rw [fsum_list]; exact congrArg List.sum (List.map_congr_left fun D _ => by rw [dev, mul_sum]; exact sum_congr rfl fun e _ => by rw [tn_val])
  rw [A1, d, e, b, ← fsum_list, ← sum_add_distrib, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by rw [tmE, xn_comm Bx Z e.2.val, tn_comm Z e.2.val]

/-- **Main theorem of the four-point checker.** -/
theorem cert_sound (hB : boxOk Bx = true) (hGK : grpK Bx G = true) (hlQ : (Qs.all fun l => Nat.ble l.length 64) = true) (hQ : ∀ l ∈ Qs, quadsK 160 16 Bx tb6 tM l = true)
    (hlT : (Ts.all fun l => Nat.ble l.length 64) = true) (hT : ∀ l ∈ Ts, tripsK 256 Bx G Qs Rt tb3 l = true) (hRt : rtsK Rt = true) (hZs : List.all Zs znO = true) (hBs : List.all Bs bdOk = true)
    (pQ : permK (itQ Ts.flatten) (keysQ Qs) = true) (pR : permK (itR Ts.flatten) (keysR Rt) = true) (pE : permK (Cs.flatMap fun c => c.E.map fun e => 21 * e.1 + e.2.1) keysE = true)
    (pT : permK (Cs.flatMap Cls.K) (keysT Ts) = true) (hC : ∀ c ∈ Cs, clsK Bx G Rt Zs Bs Ts c = true) (hF : finK Qs Rt Zs Bs Ts Cs = true)
    {Y : Config} (hY : (bx Bx).Mem Y) (hU : energy Y ≤ U) : ∃ t, (Glue.T t).Has Y := by
  have hG := grpK_sound hGK
  obtain ⟨hR, hE⟩ := rtsK_sound hRt
  have hZ := List.all_eq_true.1 hZs
  have tok : ∀ t ∈ Ts.flatten, TOk Bx G Qs Rt t := fun t ht => by
    obtain ⟨l, hl, ht⟩ := List.mem_flatten.1 ht; exact tok_of hB (fun r => (hR r).1) (hT l hl) t ht
  have hC := fun c hc => clsK_sound hR hZ (hC c hc)
  have wok : ∀ c ∈ Cs, win Bx c.i c.j = Bx.getD (K.pno c.i c.j) (0, 0) ∧ (win Bx c.i c.j).1 < (win Bx c.i c.j).2 := fun c hc => by
    obtain ⟨⟨a, b⟩, -⟩ := hC c hc
    rw [win_lt _ a]; exact ⟨rfl, (win_ok hB a b).1⟩
  have mE : ∀ c ∈ Cs, ∀ e ∈ c.E, (e.1 < e.2.1 ∧ e.2.1 < 21) ∧ win Bx e.1 e.2.1 = win Bx c.i c.j ∧ Img (Gs G) (lb c.i, lb c.j) (lb e.1, lb e.2.1) := fun c hc e he => by
    obtain ⟨⟨a, b⟩, h, -⟩ := hC c hc; exact eOk_sound hG a b (h e he)
  have mK : ∀ c ∈ Cs, ∀ k ∈ c.K, (ed1 (getT Ts k) (k % 3) < ed2 (getT Ts k) (k % 3) ∧ ed2 (getT Ts k) (k % 3) < 21) ∧ win Bx (ed1 (getT Ts k) (k % 3)) (ed2 (getT Ts k) (k % 3)) = win Bx c.i c.j
      ∧ Img (Gs G) (lb c.i, lb c.j) (lb (ed1 (getT Ts k) (k % 3)), lb (ed2 (getT Ts k) (k % 3))) := fun c hc k hk => by
    obtain ⟨-, -, h, -⟩ := hC c hc
    obtain ⟨e, he, a, b⟩ := kOk_sound (h k hk)
    rw [← a, ← b]; exact mE c hc e he
  have hL : ∀ m ∈ Ts.flatten.flatMap (trL Bx G Qs Rt), Function.Injective m.g ∧ ∃ p ∈ Gs G, ∀ a, m.s a = p (m.g a) := fun m hm => by
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm; exact trL_ok hG (tok t ht) m hm
  have hx : ∀ (Z : Config), (bx Bx).Mem Z → ∀ c ∈ Cs, ∀ a b : ℕ, a < b → b < 21 → win Bx a b = win Bx c.i c.j → lx (win Bx c.i c.j) (tn Z a b) = xn Bx Z a b := fun Z hZ c hc a b h1 h2 e =>
    lx_tw (wok c hc).2 (by rw [← e]; exact tw_xn hB hZ (h1.trans h2) h2 h1.ne)
  obtain ⟨b, p, hp, h⟩ := master2 (B := bx Bx) (G := Gs G) ⟨_, hG.one⟩ hG.mul hG.inv (κ := Fin (Ts.flatten.flatMap (trL Bx G Qs Rt)).length)
    (fun m => ((Ts.flatten.flatMap (trL Bx G Qs Rt))[m.1]).f) (fun m => ((Ts.flatten.flatMap (trL Bx G Qs Rt))[m.1]).s) (fun m => ((Ts.flatten.flatMap (trL Bx G Qs Rt))[m.1]).g)
    (fun m => (hL _ (List.getElem_mem _)).1) (fun m => (hL _ (List.getElem_mem _)).2) (A1 Bx Rt Zs) (A2 Bx Ts)
    (1 / (8000000000000000000 * 2 ^ 72) * (eQ Qs : ℝ) + ρ * (∑ r : Label, (rtC (getR Rt r.val) : ℝ) + (Zs.map fun Z => (znC Z : ℝ)).sum))
    (ρ * (Ts.flatten.map fun t => (t.e : ℝ)).sum + 1 / 2 ^ 56 * (Ts.flatten.map fun t => (udg t.u 18 : ℝ)).sum)
    (fun Z hz => (H1' hB hG hlQ hQ tok hR hE hZ pQ pR hz).trans_eq (by
      rw [← Fin.sum_univ_fun_getElem (Ts.flatten.flatMap (trL Bx G Qs Rt)) fun m => vl (bx Bx) Z m.f m.s]; rfl))
    (fun Z hz => (le_of_eq (by
      rw [← Fin.sum_univ_fun_getElem (Ts.flatten.flatMap (trL Bx G Qs Rt)) fun m => vl (bx Bx) Z m.f m.g]; rfl)).trans (H2' hB hG tok hz))
    Cs (fun c => (lb c.i, lb c.j)) (Wc Bx Rt Zs Bs Ts) (fun c hc => lb_ne ((hC c hc).1.1.trans (hC c hc).1.2) (hC c hc).1.2 (hC c hc).1.1.ne)
    (fun c hc w hw => by
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw; exact (mE c hc e he).2.2
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw; exact (mK c hc k hk).2.2)
    (fun c => ((c.low : ℝ) - 7) / 2 ^ 60)
    (fun c hc t h1 h2 => by
      obtain ⟨⟨a, b⟩, -, -, h⟩ := hC c hc
      have w := (wok c hc).2
      have l := lohi_win Bx (a.trans b) b a.ne
      rw [l.1] at h1; rw [l.2] at h2
      have w' : ((win Bx c.i c.j).1 : ℝ) < (win Bx c.i c.j).2 := by exact_mod_cast w
      push_cast at h1 h2
      have h := h ((wok c hc).1 ▸ w.le) (lx (win Bx c.i c.j) t) (by
        rw [lx, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (win Bx c.i c.j).2 - (win Bx c.i c.j).1), div_le_one (by linarith), abs_le]
        constructor <;> linarith)
      rw [← (wok c hc).1, tw_lx w, mul_div_cancel_left₀ _ (by norm_num : (2000000 : ℝ) ≠ 0)] at h
      rw [Wc, List.map_append, List.sum_append, List.map_map, List.map_map]; exact h)
    (β := Fin Bs.length) (fun b => (Bs[b.1].L : ℝ) / 2 ^ 40) (fun b => (Glue.tr Bs[b.1].t : ℝ) ^ 2 / 10 ^ 8) (fun b => by positivity) (fun b i j => cB Bs[b.1] i.val j.val)
    (fun Z hz => le_of_eq (by
      rw [Fin.sum_univ_fun_getElem Bs fun D => (D.L : ℝ) / 2 ^ 40 * dev (fun i j => cB D i.val j.val) Z, ← tmE_sum Z hz.1 hE, A2, sub_neg_eq_add]
      rw [List.map_congr_left (g := fun c => (c.E.map fun e => (fun n => tmE Rt Zs Bs (n / 21) (n % 21) (tn Z (n / 21) (n % 21)) (xn Bx Z (n / 21) (n % 21))) (21 * e.1 + e.2.1)).sum
        + (c.K.map fun k => uX Bx Z (getT Ts k) (k % 3)).sum) fun c hc => by
          rw [Wc, List.map_append, List.sum_append, List.map_map, List.map_map]
          congr 1
          · refine congrArg List.sum (List.map_congr_left fun e he => ?_)
            obtain ⟨⟨a, b⟩, w, -⟩ := mE c hc e he
            change tmE Rt Zs Bs e.1 e.2.1 (tn Z e.1 e.2.1) (lx _ (tn Z e.1 e.2.1)) = _
            rw [hx Z hz c hc _ _ a b w]
            simp only [show (21 * e.1 + e.2.1) / 21 = e.1 by omega, show (21 * e.1 + e.2.1) % 21 = e.2.1 by omega]
          · refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
            obtain ⟨⟨a, b⟩, w, -⟩ := mK c hc k hk
            change -(1 / 2 ^ 56) * uP (getT Ts k).u (k % 3) (lx _ (tn Z (ed1 (getT Ts k) (k % 3)) (ed2 (getT Ts k) (k % 3)))) = _
            rw [hx Z hz c hc _ _ a b w]; rfl]
      rw [List.sum_map_add, ← sum_flatMap' Cls.K (fun k => uX Bx Z (getT Ts k) (k % 3)), perm_sum pT, keysT_sum hlT (uX Bx Z)]
      congr 1
      have e := sum_flatMap' (fun c : Cls => c.E.map fun e => 21 * e.1 + e.2.1) (fun n => tmE Rt Zs Bs (n / 21) (n % 21) (tn Z (n / 21) (n % 21)) (xn Bx Z (n / 21) (n % 21))) Cs
      simp only [List.map_map] at e
      refine Eq.trans e.symm ?_
      rw [perm_sum pE, keysE_sum]
      refine sum_congr rfl fun e he => ?_
      have := e.2.2
      simp only [show (21 * e.1.val + e.2.val) / 21 = e.1.val by omega, show (21 * e.1.val + e.2.val) % 21 = e.2.val by omega]))
    (by
      rw [Fin.sum_univ_fun_getElem Bs fun D => (D.L : ℝ) / 2 ^ 40 * ((Glue.tr D.t : ℝ) ^ 2 / 10 ^ 8)]
      exact finK_sound hR hZ hF) hY hU
  exact ball_has (List.all_eq_true.1 hBs _ (List.getElem_mem _)) hY.1 p h

/-- **The certificate of a box in the form of the cover.** -/
theorem cert_box (hB : boxOk Bx = true) (hGK : grpK Bx G = true) (hlQ : (Qs.all fun l => Nat.ble l.length 64) = true) (hQ : ∀ l ∈ Qs, quadsK 160 16 Bx tb6 tM l = true)
    (hlT : (Ts.all fun l => Nat.ble l.length 64) = true) (hT : ∀ l ∈ Ts, tripsK 256 Bx G Qs Rt tb3 l = true) (hRt : rtsK Rt = true) (hZs : List.all Zs znO = true) (hBs : List.all Bs bdOk = true)
    (pQ : permK (itQ Ts.flatten) (keysQ Qs) = true) (pR : permK (itR Ts.flatten) (keysR Rt) = true) (pE : permK (Cs.flatMap fun c => c.E.map fun e => 21 * e.1 + e.2.1) keysE = true)
    (pT : permK (Cs.flatMap Cls.K) (keysT Ts) = true) (hC : ∀ c ∈ Cs, clsK Bx G Rt Zs Bs Ts c = true) (hF : finK Qs Rt Zs Bs Ts Cs = true) :
    ∀ Y, minimizes Y → InBox Bx Y → ∃ t, (Glue.T t).Has Y := fun Y hY hb => by
  have g : ∀ i j : Label, i < j → ((bx Bx).lo i j : ℝ) ≤ 1000000 * ⟪Y i, Y j⟫ ∧ 1000000 * ⟪Y i, Y j⟫ ≤ ((bx Bx).hi i j : ℝ) := fun i j h => by
    have l := lohi (L := Bx) (i := i.val) (j := j.val) h j.2
    rw [lv, lv] at l
    have b : ((Bx.getD (T21.pno i.val j.val) (0, 0)).1 : ℝ) ≤ 1000000 * (1 + ⟪Y i, Y j⟫) ∧ 1000000 * (1 + ⟪Y i, Y j⟫) ≤ (Bx.getD (T21.pno i.val j.val) (0, 0)).2 := hb i j h
    rw [l.1, l.2, show K.pno i.val j.val = T21.pno i.val j.val from rfl]
    push_cast
    constructor <;> linarith [b.1, b.2]
  refine cert_sound hB hGK hlQ hQ hlT hT hRt hZs hBs pQ pR pE pT hC hF ⟨hY.1.2, fun i j hij => ?_⟩ hY.energy_lt_U.le
  rcases lt_or_gt_of_ne hij with h | h
  · exact g i j h
  · rw [Box.lo_comm, Box.hi_comm, real_inner_comm]; exact g j i h
end

/-! ### Form for the generated files -/
/-- `p` for all elements of a list -/
inductive AllP {α : Type} (p : α → Prop) : List α → Prop
  | nil : AllP p []
  | cons {a : α} {l : List α} : p a → AllP p l → AllP p (a :: l)
theorem AllP.out {α : Type} {p : α → Prop} : ∀ {l : List α}, AllP p l → ∀ a ∈ l, p a
  | _, .nil, _, h => absurd h List.not_mem_nil
  | _, .cons h t, a, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h
    · exact t.out a m
theorem allC_mem {g : Cls → Bool} : ∀ {l : List Cls}, allC g l = true → ∀ q ∈ l, g q = true
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: l, h, q, hq => by
    have h' : (g x && allC g l) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h'.1
    · exact allC_mem h'.2 q hq
/-- all tests that need no large numbers -/
def K.globK (Bx : List (ℕ × ℕ)) (G : List ℕ) (Qs : List (List QD)) (Rt : List RD) (Zs : List ZD) (Bs : List BD) (Ts : List (List TD)) (Cs : List Cls) : Bool :=
  and (and (and (boxOk Bx) (grpK Bx G)) (and (Qs.all fun l => Nat.ble l.length 64) (Ts.all fun l => Nat.ble l.length 64)))
    (and (and (rtsK Rt) (and (List.all Zs znO) (List.all Bs bdOk))) (and (and (permK (itQ Ts.flatten) (keysQ Qs)) (permK (itR Ts.flatten) (keysR Rt)))
      (and (permK (Cs.flatMap fun c => c.E.map fun e => 21 * e.1 + e.2.1) keysE) (permK (Cs.flatMap Cls.K) (keysT Ts)))))
/-- **The theorem for the generated files.** -/
theorem cert_fin {Bx : List (ℕ × ℕ)} {G : List ℕ} {Qs : List (List QD)} {Rt : List RD} {Zs : List ZD} {Bs : List BD} {Ts : List (List TD)} {Cs : List (List Cls)}
    (h : globK Bx G Qs Rt Zs Bs Ts Cs.flatten = true) (hQ : AllP (fun l => quadsK 160 16 Bx tb6 tM l = true) Qs) (hT : AllP (fun l => tripsK 256 Bx G Qs Rt tb3 l = true) Ts)
    (hC : AllP (fun l => allC (clsK Bx G Rt Zs Bs Ts) l = true) Cs) (hF : finK Qs Rt Zs Bs Ts Cs.flatten = true) : ∀ Y, minimizes Y → InBox Bx Y → ∃ t, (Glue.T t).Has Y := by
  simp only [globK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, h11⟩ := h
  exact cert_box h1 h2 h3 hQ.out h4 hT.out h5 h6 h7 h8 h9 h10 h11 (fun c hc => by
    obtain ⟨l, hl, hc⟩ := List.mem_flatten.1 hc; exact allC_mem (hC.out l hl) c hc) hF
end
end T21.Quad
#print axioms T21.Quad.cert_sound
#print axioms T21.Quad.cert_box
#print axioms T21.Quad.cert_fin
