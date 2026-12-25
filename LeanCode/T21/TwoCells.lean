import T21.TwoBoxes

/-! The test of one interval in `x`, and the statement of `boxesOK`. -/
noncomputable section
namespace T21.Two
open Finset

theorem land_hor (w : ℕ) (l : List ℕ) (h : ∀ a ∈ l, a < 2 * 2^w)
    (e : Nat.land (horN (2 * 2^w) l) (horN (2 * 2^w) (l.map fun _ => 2^w)) = horN (2 * 2^w) (l.map fun _ => 2^w)) :
    ∀ a ∈ l, 2^w ≤ a := by
  have P : 0 < 2^w := by positivity
  induction l with
  | nil => simp
  | cons r t ih =>
    simp only [horN, List.map_cons] at e
    rw [land_step w _ _ _ _ (h r (by simp)) (by omega)] at e
    have c : Nat.land r (2^w) ≤ 2^w := Nat.and_le_right
    have e1 : Nat.land r (2^w) = 2^w := by
      have := congrArg (· % (2 * 2^w)) e
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have e2 : Nat.land (horN (2 * 2^w) t) (horN (2 * 2^w) (t.map fun _ => 2^w)) = horN (2 * 2^w) (t.map fun _ => 2^w) := by
      rw [e1] at e
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * 2^w) (Nat.add_left_cancel e)
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact e1.symm.le.trans Nat.and_le_left
    · exact ih (fun s hs => h s (by simp [hs])) e2 s hs

theorem lanesOK_sound {n T ρ w : ℕ} {t v : ℝ} {a : PK} (h : LR (2 * 2^w) n T ρ t a v) (t0 : 0 ≤ t) (hρ : ρ < T)
    (ok : lanesOK (2^w) (2^w * (((2 * 2^w) ^ (n * T) - 1) / (2 * 2^w - 1))) a = true) : 0 ≤ v := by
  obtain ⟨p, p1, p2, p3, rfl⟩ := h
  simp only [lanesOK, Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨o1, o2⟩ := ok
  have P : 0 < 2^w := by positivity
  have C : ∀ i, |p.getD i 0| < ((2^w : ℕ) : ℤ) := fun i =>
    (coef_le_nrm p i).trans_lt (by exact_mod_cast p2.trans_lt o1)
  have Z : 2^w * (((2 * 2^w) ^ (n * T) - 1) / (2 * 2^w - 1)) =
      horN (2 * 2^w) ((pad ((2^w : ℕ) : ℤ) (n * T) p).map fun _ => 2^w) := by
    rw [← Nat.geomSum_eq (by omega), pad, List.map_map, horN_range, mul_sum]; rfl
  have A : (a.v + Int.ofNat (2^w * (((2 * 2^w) ^ (n * T) - 1) / (2 * 2^w - 1)))).toNat =
      horN (2 * 2^w) (pad ((2^w : ℕ) : ℤ) (n * T) p) := by
    have k := horN_pad (X := 2 * 2^w) (H := ((2^w : ℕ) : ℤ)) p3 (fun i => by have := abs_lt.mp (C i); omega)
    rw [← Int.toNat_natCast (horN (2 * 2^w) (pad ((2^w : ℕ) : ℤ) (n * T) p)), k, Int.ofNat_eq_natCast,
      ← Nat.geomSum_eq (by omega), ← p1]
    push_cast
    rw [mul_sum]
  rw [A, Z] at o2
  have K := land_hor w _ (fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := abs_lt.mp (C i); omega) (Nat.eq_of_beq_eq_true o2)
  refine sum_nonneg fun j hj => mul_nonneg (pow_nonneg t0 j) ?_
  have i1 : n * ρ + j < n * T := by
    have := mem_range.mp hj
    calc n * ρ + j < n * ρ + n := by omega
      _ = n * (ρ + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hρ
  have := K _ (List.mem_map.mpr ⟨n * ρ + j, List.mem_range.mpr i1, rfl⟩)
  have := abs_lt.mp (C (n * ρ + j))
  have : 0 ≤ p.getD (n * ρ + j) 0 := by omega
  exact_mod_cast this

/-! ### Digits of the weights in `x` -/

def dv : ℕ → List ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | j + 1, w, τ => headL w + τ * dv j (tailL w) τ

theorem dv_map (n : ℕ) (f : ℕ → ℕ) (τ : ℝ) : dv n ((List.range n).map f) τ = ∑ i ∈ range n, τ ^ i * (f i : ℝ) := by
  induction n generalizing f with
  | zero => simp [dv]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, dv, headL, tailL, ih, sum_range_succ', mul_sum]
    simp only [Function.comp_apply, pow_zero, one_mul]
    rw [add_comm]
    exact congrArg (· + (f 0 : ℝ)) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

theorem dig1_eq (B n s : ℕ) : dig1 B n s = digs B 1 n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [dig1, digs, ih]

theorem dig1_ev {B n : ℕ} {p : Poly} (hp : Nn p) (hl : p.length ≤ n) (hb : nrm p < B) {s : ℕ}
    (hs : (s : ℤ) = horI B p) (τ : ℝ) : dv n (dig1 B n s) τ = ev p τ := by
  have c0 : ∀ i, 0 ≤ p.getD i 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge i p.length with h | h
    · rw [List.getElem?_eq_getElem h]; exact hp _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none h]; exact le_rfl
  have k := horN_pad (X := B) (H := 0) hl (fun i => by simpa using c0 i)
  simp only [zero_mul, sum_const_zero, add_zero] at k
  rw [← hs] at k
  rw [dig1_eq, ← Int.ofNat.inj k, digs_pad (fun i => by
    have := coef_le_nrm p i; have := le_abs_self (p.getD i 0); omega) (by omega), dv_map, ev_sum p n hl]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.div_one, add_zero]
  congr 1
  exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (c0 i))

def mixL (f : List ℕ → ℝ) : List (List ℕ) → List ℝ → ℝ
  | w :: ws, v :: vs => f w * v + mixL f ws vs
  | _, _ => 0

theorem mixL_map (f : List ℕ → ℝ) (g : List ℕ → List ℕ) (W : List (List ℕ)) (vs : List ℝ) :
    mixL f (W.map g) vs = mixL (fun w => f (g w)) W vs := by
  induction W generalizing vs with
  | nil => rfl
  | cons w W ih => cases vs with
    | nil => rfl
    | cons v vs => simp [mixL, ih]

theorem mixL_add (f g : List ℕ → ℝ) (c : ℝ) (W : List (List ℕ)) (vs : List ℝ) :
    mixL (fun w => f w + c * g w) W vs = mixL f W vs + c * mixL g W vs := by
  induction W generalizing vs with
  | nil => simp [mixL]
  | cons w W ih => cases vs with
    | nil => simp [mixL]
    | cons v vs => simp only [mixL, ih]; ring

theorem dotH_sound {X : ℤ} {n T ρ : ℕ} {t : ℝ} {U : List PK} {vs : List ℝ}
    (hU : List.Forall₂ (LR X n T ρ t) U vs) (W : List (List ℕ)) :
    LR X n T ρ t (dotH X W U) (mixL (fun w => headL w) W vs) := by
  induction hU generalizing W with
  | nil => cases W <;> exact LR.nil
  | @cons u v U vs h h' ih =>
    cases W with
    | nil => exact LR.nil
    | cons w W => exact ((h.smul _).add (ih W)).congr (by simp [mixL])

theorem cellTest_sound {n T ρ w : ℕ} {t τ : ℝ} (t0 : 0 ≤ t) (hρ : ρ < T) (τ0 : 0 ≤ τ) {U : List PK} {vs : List ℝ}
    (hU : List.Forall₂ (LR (2 * 2^w) n T ρ t) U vs) (J : ℕ) (W : List (List ℕ))
    (h : cellTest (2 * 2^w) (2^w) (2^w * (((2 * 2^w) ^ (n * T) - 1) / (2 * 2^w - 1))) U J W = true) :
    0 ≤ mixL (fun w => dv J w τ) W vs := by
  induction J generalizing W with
  | zero =>
    have : ∀ (W : List (List ℕ)) (vs : List ℝ), mixL (fun _ => 0) W vs = 0 := by
      intro W
      induction W with
      | nil => intro vs; rfl
      | cons w W ih => intro vs; cases vs <;> simp [mixL, ih]
    simp only [dv, this, le_refl]
  | succ J ih =>
    simp only [cellTest, Bool.and_eq_true] at h
    have a := lanesOK_sound (dotH_sound hU W) t0 hρ h.1
    have b := ih _ h.2
    rw [mixL_map] at b
    simp only [dv, mixL_add]
    positivity

theorem toN_dot {X : ℤ} {Z : ℕ} (U : List PK) {P : List (ℕ × ℕ)} (h : toN Z U = (P, true)) (W : List (List ℕ)) :
    (dotH X W U).b = dotB W P ∧ (dotH X W U).v + sumH W P * Z = dotN W P := by
  induction U generalizing P W with
  | nil => simp only [toN, Prod.mk.injEq] at h; rw [← h.1]; cases W <;> simp [dotH, dotB, sumH, dotN]
  | cons a U ih =>
    rw [toN] at h
    cases e : a.v + Int.ofNat Z with
    | negSucc n => rw [e] at h; simp at h
    | ofNat n =>
      rw [e] at h
      obtain ⟨t, ok, ht⟩ : ∃ t ok, toN Z U = (t, ok) := ⟨_, _, rfl⟩
      rw [ht] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases W with
      | nil => simp [dotH, dotB, sumH, dotN]
      | cons w W =>
        obtain ⟨i1, i2⟩ := ih ht W
        simp only [Int.ofNat_eq_natCast] at e
        constructor
        · simp only [dotH, dotB, pk, i1, Int.ofNat_eq_natCast, Int.natAbs_natCast]
        · simp only [dotH, sumH, dotN, pk, Int.ofNat_eq_natCast]
          push_cast
          rw [← i2, ← e]; ring

theorem cellT_test {X : ℤ} {H Z : ℕ} {U : List PK} {J : ℕ} {W : List (List ℕ)} (h : cellT H Z U J W = true) :
    cellTest X H Z U J W = true := by
  obtain ⟨P, ok, ht⟩ : ∃ t ok, toN Z U = (t, ok) := ⟨_, _, rfl⟩
  rw [cellT, ht] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨rfl, h⟩ := h
  induction J generalizing W with
  | zero => rfl
  | succ J ih =>
    simp only [cellN, Bool.and_eq_true] at h
    obtain ⟨d1, d2⟩ := toN_dot (X := X) U ht W
    have e : ((dotH X W U).v + Int.ofNat Z).toNat = dotN W P + Z - sumH W P * Z := by
      rw [Int.ofNat_eq_natCast]
      have : ((sumH W P * Z : ℕ) : ℤ) = sumH W P * Z := by push_cast; ring
      omega
    simp only [cellTest, lanesOK, Bool.and_eq_true]
    rw [d1, e]
    exact ⟨h.1, ih h.2⟩

theorem cellW_sound {B n a b e : ℕ} (τ : ℝ) {x : ℝ} (hx : (a : ℝ) + b * τ = (e + e * τ) * x) (m k : ℕ)
    (hn : k + m + 1 ≤ n) (hB : (a + b + 2 * e) ^ (k + m) < B) {vs : List ℝ} (hv : vs.length ≤ m + 1) :
    mixL (fun w => dv n w τ) (cellW B n (a + b * B) (e + e * B) m k) vs =
      ((a : ℝ) + b * τ) ^ k * (e + e * τ) ^ m * evR vs x := by
  have dig : ∀ m k, k + m + 1 ≤ n → (a + b + 2 * e) ^ (k + m) < B →
      dv n (dig1 B n ((a + b * B) ^ k * (e + e * B) ^ m)) τ = ((a : ℝ) + b * τ) ^ k * (e + e * τ) ^ m := by
    intro m k hn hB
    have q := dig1_ev (B := B) (n := n) (p := mul (ppow [(a : ℤ), b] k) (ppow [(e : ℤ), e] m))
      (nn_mul (nn_ppow (by simp [Nn]) k) (nn_ppow (by simp [Nn]) m)) ?_ ?_
      (s := (a + b * B) ^ k * (e + e * B) ^ m) ?_ τ
    · rw [q, ev_mul, ppow_ev, ppow_ev]; simp [mul_comm τ]
    · have := len_mul _ _ (ppow_ne (a : ℤ) [(b : ℤ)] k) (ppow_ne (e : ℤ) [(e : ℤ)] m)
      have := ppow_len a b k; have := ppow_len e e m; omega
    · refine lt_of_le_of_lt ?_ hB
      refine (nrm_mul _ _).trans ?_
      rw [pow_add]
      refine Nat.mul_le_mul ((ppow_nrm _ k).trans (Nat.pow_le_pow_left ?_ k)) ((ppow_nrm _ m).trans (Nat.pow_le_pow_left ?_ m)) <;>
        simp [nrm] <;> omega
    · rw [horI_mul, ppow_hor, ppow_hor]; simp [horI, mul_comm (B : ℤ)]
  induction m generalizing k vs with
  | zero =>
    have q := dig 0 k hn hB
    rw [pow_zero, mul_one, pow_zero, mul_one] at q
    cases vs with
    | nil => simp [mixL, cellW, evR]
    | cons v vs =>
      have : vs = [] := by simpa using hv
      subst this
      simp only [cellW, mixL, q, evR]; ring
  | succ m ih =>
    cases vs with
    | nil => simp [mixL, cellW, evR]
    | cons v vs =>
      simp only [cellW, mixL, evR, dig (m+1) k hn hB]
      rw [ih (k+1) (by omega) (by rwa [show k + 1 + m = k + (m+1) by ring]) (by simpa using hv), pow_succ, hx]; ring

theorem cellsOK_sound {n T ρ w : ℕ} {t : ℝ} (t0 : 0 ≤ t) (hρ : ρ < T) {U : List PK} {us : List ℝ}
    (hU : List.Forall₂ (LR (2 * 2^w) n T ρ t) U us) {S : List Ball} {v : ℝ × ℝ × ℝ}
    (hS : ∀ B ∈ S, BR (2 * 2^w) n T ρ t v B) {B m e : ℕ} (e0 : 0 < e) (m3 : 3 ≤ m) (hu : us.length ≤ m + 1) {x : ℝ}
    (hg : 0 ≤ v.1 + v.2.1 * x + v.2.2 * x ^ 2) (l : List ℕ) (a : ℕ) (mu : List (List (ℕ × ℕ × ℕ)))
    (h : cellsOK (2 * 2^w) (2^w) (2^w * (((2 * 2^w) ^ (n * T) - 1) / (2 * 2^w - 1))) U S B m e a l mu = true)
    (h0 : (a : ℝ) ≤ e * x) (h1 : e * x < lastN a l) : 0 ≤ evR us x := by
  induction l generalizing a mu with
  | nil => exact absurd h1 (not_lt.mpr h0)
  | cons b l ih =>
    simp only [cellsOK, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨-, k1, k2, k3⟩ := h
    replace k2 := cellT_test (X := 2 * 2^w) k2
    rcases lt_or_ge (e * x) (b : ℝ) with g | g
    · have ep : (0 : ℝ) < e := by exact_mod_cast e0
      have bp : 0 < b - e * x := by linarith
      set τ := (e * x - a) / (b - e * x) with ht
      have τ0 : 0 ≤ τ := div_nonneg (by linarith) bp.le
      have hx : (a : ℝ) + b * τ = (e + e * τ) * x := by rw [ht]; field_simp; ring
      obtain ⟨vs, i1, i2, i3⟩ : ∃ vs, List.Forall₂ (LR (2 * 2^w) n T ρ t)
          (match mu with | [] => [] | s :: _ => cellM (2 * 2^w) a b e S s) vs ∧ vs.length ≤ 4 ∧ evR vs x ≤ 0 := by
        cases mu with
        | nil => exact ⟨[], .nil, by simp, by simp [evR]⟩
        | cons s mu => exact cellM_sound h0 g.le hg s S hS
      have q := cellTest_sound t0 hρ τ0 (yadd_lr hU i1) _ _ k2
      rw [cellW_sound τ hx m 0 (by omega) (by simpa using k1) (by rw [addL_length]; omega), evR_addL] at q
      have : 0 < ((a : ℝ) + b * τ) ^ 0 * (e + e * τ) ^ m := by positivity
      have := nonneg_of_mul_nonneg_right q this
      linarith
    · exact ih b _ k3 g (by simpa [lastN] using h1)

/-- `∑ x^b Q_b(r)`. -/
def evQ : List Poly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: l, r, x => ev p r + x * evQ l r x

theorem lenOK_sound {n : ℕ} {Q : List Poly} (h : lenOK n Q = true) : ∀ q ∈ Q, q.length ≤ n := by
  induction Q with
  | nil => simp
  | cons p Q ih =>
    simp only [lenOK, Bool.and_eq_true, Nat.ble_eq] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

theorem boxes_sound {v vx n1 L d rc : ℕ} {rl : List ℕ} {e xc : ℕ} {xl : List ℕ} {mus : List (List (ℕ × ℕ × ℕ))}
    {Q : List Poly} {g : Poly × Poly × Poly} (h : boxesOK v vx n1 L d rc rl e xc xl mus Q g = true)
    (n0 : 0 < n1) (d0 : 0 < d) (e0 : 0 < e) {r x : ℝ} (r0 : (rc : ℝ) ≤ d * r) (r1 : d * r < lastN rc rl)
    (x0 : (xc : ℝ) ≤ e * x) (x1 : e * x < lastN xc xl)
    (hg : 0 ≤ ev g.1 r + ev g.2.1 r * x + ev g.2.2 r * x ^ 2) : 0 ≤ evQ Q r x := by
  obtain ⟨m, rfl⟩ : ∃ m, n1 = m + 1 := ⟨n1 - 1, by omega⟩
  simp only [boxesOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have G := lenOK_sound h2
  obtain ⟨ρ, t, D, t0, hρ, D0, R1, R2⟩ := rows_sound (X := 2 * 2^v) (m := m) d0 g (G _ (by simp)) (G _ (by simp)) (G _ (by simp)) rfl rl rc r0 r1
  have S := R2 0
  rw [mul_zero, pow_zero] at S
  have U : ∀ Q : List Poly, (∀ q ∈ Q, q.length ≤ m + 1) → List.Forall₂ (LR (2 * 2^v) (m+1) rl.length ρ t)
      (Q.map fun q => dotP (2 * 2^v) q (allRows (2 * 2^v) ((2 * 2^v) ^ (m+1))
        (rowTab (2 * 2^v) (powD (2 * 2^v) ((pk (2 * 2^v)).of [Int.ofNat d, Int.ofNat d]) m) rc rl)))
      (Q.map fun q => D ^ m * ev q r) := by
    intro Q hQ
    induction Q with
    | nil => exact .nil
    | cons q Q ih => exact .cons ((dotP_sound rfl q R1 (hQ q (by simp))).congr (by ring)) (ih fun q h => hQ q (by simp [h]))
  have E : ∀ Q : List Poly, evR (Q.map fun q => D ^ m * ev q r) x = D ^ m * evQ Q r x := by
    intro Q
    induction Q with
    | nil => simp [evR, evQ]
    | cons q Q ih => simp only [List.map_cons, evR, evQ, ih]; ring
  have K := cellsOK_sound t0 hρ (U Q (lenOK_sound h1)) S e0 h4 (by simpa using h3) (x := x) (by
    have : 0 ≤ D ^ m := by positivity
    have := mul_nonneg this hg
    simp only; linarith) xl xc mus (by simpa using h5) x0 x1
  rw [E] at K
  exact nonneg_of_mul_nonneg_right K (by positivity)

end T21.Two
