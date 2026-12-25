import T21.QuadRoot

/-! # Four-point certificates: meaning of the kernel functions for the unary parts of roots and zonal sums -/
noncomputable section
namespace T21.Quad
open Finset K
open scoped RealInnerProductSpace

theorem frcL_eq : ∀ (l : List ℤ) (k : List ℤ → Bool), frcL l k = k l
  | [], _ => rfl
  | a :: l, k => by
    change frcZ a (fun a => frcL l fun l => k (a :: l)) = _
    rw [frcZ_eq, frcL_eq l]
theorem ev_adL (x : ℝ) : ∀ l m : List ℤ, evR (adL l m) x = evR l x + evR m x
  | [], m => by change evR m x = 0 + evR m x; rw [zero_add]
  | a :: l, [] => by change evR (a :: l) x = evR (a :: l) x + 0; rw [add_zero]
  | a :: l, b :: m => by
    change ((a + b : ℤ) : ℝ) + x * evR (adL l m) x = (a + x * evR l x) + (b + x * evR m x)
    rw [ev_adL x l m]; push_cast; ring
theorem ev_smL (c : ℤ) (x : ℝ) : ∀ l : List ℤ, evR (smL c l) x = c * evR l x
  | [] => by change (0 : ℝ) = c * 0; rw [mul_zero]
  | a :: l => by
    change ((c * a : ℤ) : ℝ) + x * evR (smL c l) x = c * (a + x * evR l x)
    rw [ev_smL c x l]; push_cast; ring
theorem m3L_sound {a b c : ℤ} {l : List ℤ} {k : List ℤ → Bool} (h : m3L a b c l k = true) : ∃ m, k m = true ∧ ∀ x, evR m x = (a + b * x + c * x ^ 2) * evR l x := by
  rw [m3L, frcL_eq] at h
  refine ⟨_, h, fun x => ?_⟩
  rw [ev_adL, evR, ev_adL, evR, ev_smL, ev_smL, ev_smL]; push_cast; ring

theorem dotI_eq {w : ℕ} (hw : 1 ≤ w) (hw' : w ≤ 40) {C C' : Col} (hC : C.n ≤ 64) : dotI w C C' = dotZ w C C' := by
  have := dotQ_eq hw hw' (C := C) (C' := C') hC
  rw [dotI]
  change ((dotQ w _ _ _ _ C C' : ℕ) : ℤ) - 1237940039285380274899124224 = _
  rw [this]; norm_num
theorem dotI_cl {K : RB} (hK : rbOk K = true) (j d i e : ℕ) : dotI K.w (T21.Quad.K.clK K j d) (T21.Quad.K.clK K i e) = dotZ K.w (cl K j d) (cl K i e) := by
  obtain ⟨⟨w1, w2, -⟩, hn⟩ := rbOk_spec hK
  exact dotI_eq w1 w2 (hn j d)
theorem dg3_sound {K : RB} (hK : rbOk K = true) {j : ℕ} {c : ℤ} {k : List ℤ → Bool} (h : dg3 K j c k = true) : ∃ m, k m = true ∧ ∀ x : ℝ, evR m x = c * aE K 3 0 j j x x := by
  simp only [dg3, frcZ_eq, frcL_eq, dotI_cl hK] at h
  refine ⟨_, h, fun x => ?_⟩
  simp only [aE, sum_range_succ, sum_range_zero, evR]
  rw [dotZ_comm K.w (cl K j 1) (cl K j 0), dotZ_comm K.w (cl K j 2) (cl K j 0), dotZ_comm K.w (cl K j 2) (cl K j 1)]
  simp only [show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, show ∀ a b : ℤ, Int.add a b = a + b from fun _ _ => rfl]
  push_cast; ring
theorem dg2_sound {K : RB} (hK : rbOk K = true) {j : ℕ} {c : ℤ} {k : List ℤ → Bool} (h : dg2 K j c k = true) : ∃ m, k m = true ∧ ∀ x : ℝ, evR m x = c * aE K 2 0 j j x x := by
  simp only [dg2, frcL_eq, dotI_cl hK] at h
  refine ⟨_, h, fun x => ?_⟩
  simp only [aE, sum_range_succ, sum_range_zero, evR]
  rw [dotZ_comm K.w (cl K j 1) (cl K j 0)]
  simp only [show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl]
  push_cast; ring
theorem cfK_eq (m s c : ℕ) : cfK m s c = cf1 m s c := by
  change ((m * (2 ^ (2 * s) * c) : ℕ) : ℤ) = _
  rw [cf1]; push_cast; ring

/-- **Unary part of a root: the kernel list.** -/
theorem rtUK_sound {R : RD} (h : rdOk R = true) (hg : rgO R = true) {j : ℕ} {p q : ℤ} {k : List ℤ → Bool} (H : rtUK R j p q k = true) :
    ∃ l, k l = true ∧ ∀ x : ℝ, evR l x = rtU R j x (p + q * x) := by
  simp only [rdOk, Bool.and_eq_true] at h
  have hg : R.g.n ≤ 64 := Nat.le_of_ble_eq_true hg
  obtain ⟨⟨v1, v2, -⟩, -⟩ := rbOk_spec h.1.1.1.2
  rw [rtUK, frcZ_eq, frcZ_eq, frcZ_eq, frcL_eq] at H
  obtain ⟨l3, H, e3⟩ := m3L_sound H
  obtain ⟨d2, H, f2⟩ := dg2_sound h.1.2 H
  rw [frcL_eq] at H
  obtain ⟨l2, H, e2⟩ := m3L_sound H
  obtain ⟨d1, H, f1⟩ := dg3_sound h.1.1.2 H
  rw [frcL_eq] at H
  obtain ⟨l1, H, e1⟩ := m3L_sound H
  obtain ⟨d0, H, f0⟩ := dg3_sound h.1.1.1.2 H
  rw [frcZ_eq, frcL_eq] at H
  refine ⟨_, H, fun x => ?_⟩
  have W : ((Int.sub 4000000000000 (Int.mul p p) : ℤ) : ℝ) + (Int.neg (Int.mul 2 (Int.mul p q)) : ℤ) * x + (Int.neg (Int.mul q q) : ℤ) * x ^ 2
      = 4000000000000 - (p + q * x) * (p + q * x) := by
    simp only [show ∀ a b : ℤ, Int.sub a b = a - b from fun _ _ => rfl, show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, show ∀ a : ℤ, Int.neg a = -a from fun _ => rfl]
    push_cast; ring
  have a1 : aE R.K0 3 1 j j x x = x ^ 2 * aE R.K0 3 0 j j x x := by
    rw [aE, aE, mul_sum]; refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  have g0 : gE R.K0 R.g 3 1 j x = dotZ R.K0.w R.g (cl R.K0 j 0) * x + dotZ R.K0.w R.g (cl R.K0 j 1) * x ^ 2 + dotZ R.K0.w R.g (cl R.K0 j 2) * x ^ 3 := by
    simp only [gE, sum_range_succ, sum_range_zero]; ring
  have k3 : aE R.K3 1 0 j j x x = dotZ R.K3.w (cl R.K3 j 0) (cl R.K3 j 0) := by simp [aE]
  rw [ev_adL, ev_adL, e1, ev_adL, f1, e2, ev_adL, f2, e3, W, rtU, a1, g0, k3]
  simp only [evR, f0, cfK_eq, dotI_cl h.2, show ∀ d, dotI R.K0.w R.g (T21.Quad.K.clK R.K0 j d) = dotZ R.K0.w R.g (cl R.K0 j d) from fun d => dotI_eq v1 v2 hg,
    show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl]
  push_cast; ring
theorem rtCK_eq {R : RD} (h : rdOk R = true) (hg : rgO R = true) : rtCK R = rtC R := by
  simp only [rdOk, Bool.and_eq_true] at h
  obtain ⟨⟨v1, v2, -⟩, -⟩ := rbOk_spec h.1.1.1.2
  rw [rtCK, rtC, cfK_eq, dotI_eq v1 v2 (Nat.le_of_ble_eq_true hg)]; rfl

/-! ### Zonal sums -/
theorem zP3 (x : ℝ) : Zonal.P 3 x = (5 * x ^ 3 - 3 * x) / 2 := by
  rw [Zonal.P, T21.Face.taylor_one (Nat.zero_le _)]
  simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
  ring
theorem zP4 (x : ℝ) : Zonal.P 4 x = (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8 := by
  rw [Zonal.P, T21.Face.taylor_one (Nat.zero_le _)]
  simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
  ring
theorem zP5 (x : ℝ) : Zonal.P 5 x = (63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8 := by
  rw [Zonal.P, T21.Face.taylor_one (Nat.zero_le _)]
  simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
  ring
theorem zP6 (x : ℝ) : Zonal.P 6 x = (231 * x ^ 6 - 315 * x ^ 4 + 105 * x ^ 2 - 5) / 16 := by
  rw [Zonal.P, T21.Face.taylor_one (Nat.zero_le _)]
  simp [sum_range_succ, Zonal.top, Zonal.μ, prod_range_succ, Nat.factorial]
  ring
theorem zpo_eq {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 6) (u : ℝ) : evR (zpo n) u = 1024000000000000000000000000000000000000 * Zonal.P n (u / 2000000) := by
  interval_cases n
  · rw [One.P1]; simp only [zpo, List.getD_cons_succ, List.getD_cons_zero, evR]; push_cast; ring
  · rw [One.P2]; simp only [zpo, List.getD_cons_succ, List.getD_cons_zero, evR]; push_cast; ring
  · rw [zP3]; simp only [zpo, List.getD_cons_succ, List.getD_cons_zero, evR]; push_cast; ring
  · rw [zP4]; simp only [zpo, List.getD_cons_succ, List.getD_cons_zero, evR]; push_cast; ring
  · rw [zP5]; simp only [zpo, List.getD_cons_succ, List.getD_cons_zero, evR]; push_cast; ring
  · rw [zP6]; simp only [zpo, List.getD_cons_succ, List.getD_cons_zero, evR]; push_cast; ring
theorem cmL_sound {A H : ℤ} : ∀ {p : List ℤ} {k : List ℤ → Bool}, cmL A H p k = true → ∃ l, k l = true ∧ ∀ v : ℝ, evR l v = evR p (A + H * v)
  | [], k, h => ⟨[], h, fun _ => rfl⟩
  | a :: p, k, h => by
    obtain ⟨l, h, e⟩ := cmL_sound (p := p) h
    obtain ⟨m, h, f⟩ := mA_sound h
    exact ⟨m, h, fun v => by rw [f, e, evR]⟩

theorem znO_spec {Z : ZD} (h : znO Z = true) : (1 ≤ Z.n ∧ Z.n ≤ 6) ∧ (1 ≤ Z.w ∧ Z.w ≤ 40) ∧ ∀ j, (zcl Z j).n ≤ 64 := by
  rw [znO, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2⟩, ⟨Nat.le_of_ble_eq_true h.2.1.1, Nat.le_of_ble_eq_true h.2.1.2⟩, fun j =>
    Nat.le_of_ble_eq_true (getD_ok (p := fun x : Col => Nat.ble x.n 64) h.2.2 rfl j)⟩
/-- unary part of a zonal sum for a pair; `u` is `2 10^6` times the product -/
def znU (Z : ZD) (i j : ℕ) (u : ℝ) : ℝ := 2 * (cf1 Z.m Z.s 1024000000000000000000000000000000000000 : ℝ) * (dotZ Z.w (zcl Z i) (zcl Z j) * Zonal.P Z.n (u / 2000000))
/-- constant of a zonal sum -/
def znC (Z : ZD) : ℤ := cf1 Z.m Z.s 1024000000000000000000000000000000000000 * ∑ i ∈ range 21, dotZ Z.w (zcl Z i) (zcl Z i)

/-- **Unary part of a zonal sum: the kernel list.** -/
theorem znUK_sound {Z : ZD} (h : znO Z = true) {i j : ℕ} {p q : ℤ} {k : List ℤ → Bool} (H : znUK Z i j p q k = true) :
    ∃ l, k l = true ∧ ∀ x : ℝ, evR l x = znU Z i j (p + q * x) := by
  obtain ⟨⟨n1, n2⟩, ⟨w1, w2⟩, hn⟩ := znO_spec h
  rw [znUK, frcZ_eq] at H
  obtain ⟨l, H, e⟩ := cmL_sound H
  rw [frcL_eq] at H
  refine ⟨_, H, fun x => ?_⟩
  rw [ev_smL, e, zpo_eq n1 n2, dotI_eq w1 w2 (hn i), cfK_eq, znU]
  simp only [show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, cf1]
  push_cast; ring
theorem sumZ_eq (f : ℕ → ℤ) (k : ℤ → Bool) (n : ℕ) : sumZ n f k = k (∑ i ∈ range n, f i) := by
  have g : ∀ (n : ℕ) (z : ℤ), (Nat.rec (motive := fun _ => ℤ → Bool) (fun z => k z) (fun i ih z => frcZ (Int.add z (f i)) ih) n z : Bool) = k (z + ∑ i ∈ range n, f i) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      change frcZ (Int.add z (f n)) (Nat.rec (motive := fun _ => ℤ → Bool) (fun z => k z) (fun i ih z => frcZ (Int.add z (f i)) ih) n) = _
      rw [frcZ_eq, ih, sum_range_succ, show Int.add z (f n) = z + f n from rfl]; congr 1; ring
  rw [sumZ, g, zero_add]
theorem znCK_eq {Z : ZD} (h : znO Z = true) (k : ℤ → Bool) : znCK Z k = k (znC Z) := by
  obtain ⟨-, ⟨w1, w2⟩, hn⟩ := znO_spec h
  rw [znCK, sumZ_eq, frcZ_eq, cfK_eq, sum_congr rfl fun i _ => dotI_eq w1 w2 (hn i) (C' := zcl Z i)]; rfl

/-- **A zonal sum.** -/
theorem zon_sound {Z : ZD} (h : znO Z = true) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) :
    0 ≤ ∑ e ∈ E, znU Z e.1.val e.2.val (2000000 * ⟪Y e.1, Y e.2⟫) + znC Z := by
  obtain ⟨-, -, hn⟩ := znO_spec h
  let f : Label → Label → ℝ := fun i j => (dotZ Z.w (zcl Z i.val) (zcl Z j.val) : ℝ) * Zonal.P Z.n ⟪Y i, Y j⟫
  have pos : 0 ≤ ∑ i, ∑ j, f i j := by
    have e : ∀ i j : Label, f i j = ∑ t ∈ range 64, (dz Z.w (zcl Z i.val) t : ℝ) * dz Z.w (zcl Z j.val) t * Zonal.P Z.n ⟪Y i, Y j⟫ := fun i j => by
      change ((dotZ Z.w (zcl Z i.val) (zcl Z j.val) : ℤ) : ℝ) * _ = _
      rw [dotZ_dz Z.w (hn i.val)]; push_cast; rw [sum_mul]
    rw [sum_congr rfl fun i _ => (sum_congr rfl fun j _ => e i j).trans sum_comm, sum_comm]
    exact sum_nonneg fun t _ => zonal_weights (fun i : Label => (dz Z.w (zcl Z i.val) t : ℝ)) hY Z.n
  rw [sum_eq_diag_pairs f fun i j => by change _ * _ = _ * _; rw [dotZ_comm, real_inner_comm], pairs_eq] at pos
  have d : ∑ i, f i i = ((∑ i ∈ range 21, dotZ Z.w (zcl Z i) (zcl Z i) : ℤ) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => dotZ Z.w (zcl Z i) (zcl Z i)) 21]; push_cast
    refine sum_congr rfl fun i _ => ?_
    change (dotZ Z.w (zcl Z i.val) (zcl Z i.val) : ℝ) * Zonal.P Z.n ⟪Y i, Y i⟫ = _
    rw [real_inner_self_eq_norm_sq, hY, one_pow, Zonal.P_one, mul_one]
  rw [d] at pos
  have c0 : (0 : ℝ) ≤ cf1 Z.m Z.s 1024000000000000000000000000000000000000 := by rw [cf1]; push_cast; positivity
  refine (mul_nonneg c0 pos).trans_eq ?_
  have e : ∀ e : Label × Label, znU Z e.1.val e.2.val (2000000 * ⟪Y e.1, Y e.2⟫) = cf1 Z.m Z.s 1024000000000000000000000000000000000000 * (2 * f e.1 e.2) := fun e => by
    rw [znU, mul_div_cancel_left₀ _ (by norm_num : (2000000 : ℝ) ≠ 0)]; ring
  rw [sum_congr rfl fun x _ => e x, ← mul_sum, ← mul_sum, znC, Int.cast_mul]
  ring
end T21.Quad
#print axioms T21.Quad.rtUK_sound
#print axioms T21.Quad.zon_sound
#print axioms T21.Quad.znUK_sound
