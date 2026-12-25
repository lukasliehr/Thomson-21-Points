import T21.TwoTableSound

/-! The statement that the packed table proves. -/
noncomputable section
namespace T21.Two
open Finset

theorem rows8_map (L : List ℕ) (f0 f1 f2 f3 f4 f5 f6 f7 : ℕ → ℕ) :
    rows8 (L.map f0) (L.map f1) (L.map f2) (L.map f3) (L.map f4) (L.map f5) (L.map f6) (L.map f7) =
      L.map fun i => ⟨f0 i, f1 i, f2 i, f3 i, f4 i, f5 i, f6 i, f7 i⟩ := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [rows8, ih]

theorem digs_pad {X q : ℕ} {H : ℤ} {n : ℕ} {p : Poly} (h : ∀ i, p.getD i 0 + H < X) (X0 : 0 < X) :
    digs X q n (horN X (pad H n p)) = (List.range n).map fun i => (p.getD i 0 + H).toNat / q := by
  have a := digs_hor (X := X) (q := q) (pad H n p) (by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := h i; omega)
  rw [pad, List.length_map, List.length_range, List.map_map] at a
  rw [pad, a]; rfl

/-- The parameters of the test. -/
def mkPar (H M d n q1 q2 : ℕ) : Par :=
  ⟨2 * H, H, M, d, n, q1, q2, hN (2 * H) (List.replicate (n + 1) H) (List.replicate (n + 1) 1),
      powL (d + d * (2 * H)) n, List.replicate n 1⟩

theorem hN_off (X H n : ℕ) :
    ((hN X (List.replicate n H) (List.replicate n 1) : ℕ) : ℤ) = ∑ i ∈ range n, (H : ℤ) * (X : ℤ) ^ i := by
  induction n with
  | zero => simp [hN]
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, hN, sum_range_succ']
    push_cast
    rw [ih, mul_sum, pow_zero, add_comm]
    exact congrArg (· + (H : ℤ) * 1) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

section segment
variable {H M d n q1 q2 K e : ℕ} (d0 : 0 < d) (n9 : 9 ≤ n) (Hq : H = K * q1) (q10 : 0 < q1) (q20 : 0 < q2)
  (big : (2 * e) ^ 9 * (2 * d) ^ (n - 9) < H) (de : d ≤ e)
  {a b : ℕ} (hab : a < b) (hbe : b ≤ e)

include hab hbe in
theorem segA_digits {c : Poly} (hc : c.length = n) (hM : bdL M c = true)
    (hn : hN (2 * e) (absL c) (powL (2 * d) n) < H) :
    let p := (hom [(a : ℤ), b] [(d : ℤ), d] c).1
    (∀ i, |p.getD i 0| < H) ∧ p.length ≤ n + 1 ∧
    digs (2 * H) q1 (n + 1) (segA (mkPar H M d n q1 q2) (a + b * (2 * H))
      (hN (a + b * (2 * H)) (List.replicate n 1) (powL (d + d * (2 * H)) n)) (shiftL M c)) =
      (List.range (n + 1)).map fun i => (p.getD i 0 + H).toNat / q1 := by
  intro p
  have N : nrm p < H := by
    refine lt_of_le_of_lt (hom_nrm a b d c).1 (lt_of_le_of_lt ?_ hn)
    have e1 : nrm [(a : ℤ), (b : ℤ)] = a + b := by simp [nrm]
    have e2 : nrm [(d : ℤ), (d : ℤ)] = 2 * d := by simp [nrm]; ring
    rw [e1, e2, hc]
    exact hN_mono (by omega) _ _
  have C : ∀ i, |p.getD i 0| < H := fun i => lt_of_le_of_lt (coef_le_nrm p i) (by exact_mod_cast N)
  have L : p.length ≤ n + 1 := by have := (hom_len a b d c).1; rwa [hc] at this
  refine ⟨C, L, ?_⟩
  have S := (shift_horner M (a + b * (2 * H)) (d + d * (2 * H)) (2 * H) a b d
    (by simp [horI]; ring) (by simp [horI]; ring) c hM).1
  rw [hc] at S
  have P := horN_pad (X := 2 * H) (H := (H : ℤ)) (n := n + 1) L
    (fun i => by have := abs_lt.mp (C i); omega)
  have O := hN_off (2 * H) H (n + 1)
  have T : segA (mkPar H M d n q1 q2) (a + b * (2 * H))
      (hN (a + b * (2 * H)) (List.replicate n 1) (powL (d + d * (2 * H)) n)) (shiftL M c) =
      horN (2 * H) (pad H (n + 1) p) := by
    simp only [segA, mkPar]
    zify at P ⊢
    rw [Nat.cast_sub]
    · push_cast at S P O ⊢
      rw [O, S, P]; ring
    · zify
      have : (0 : ℤ) ≤ (horN (2 * H) (pad H (n + 1) p) : ℕ) := Int.natCast_nonneg _
      push_cast at S P O this ⊢
      rw [O, S]; rw [P] at this; linarith
  rw [T]
  exact digs_pad (fun i => by have := abs_lt.mp (C i); push_cast; omega) (by omega)

include hab hbe de big n9 in
theorem segW_digits (k : ℕ) (hk : k ≤ 9) :
    let p := mul (ppow [(a : ℤ), b] k) (ppow [(d : ℤ), d] (n - k))
    (∀ i, 0 ≤ p.getD i 0 ∧ p.getD i 0 < H) ∧ p.length ≤ n + 1 ∧
    digs (2 * H) q2 (n + 1) (segW (mkPar H M d n q1 q2) (a + b * (2 * H)) k) =
      (List.range (n + 1)).map fun i => (p.getD i 0).toNat / q2 := by
  intro p
  have N : nrm p < H := by
    refine lt_of_le_of_lt ((nrm_mul _ _).trans (Nat.mul_le_mul (ppow_nrm _ _) (ppow_nrm _ _))) ?_
    have e1 : nrm [(a : ℤ), (b : ℤ)] = a + b := by simp [nrm]
    have e2 : nrm [(d : ℤ), (d : ℤ)] = 2 * d := by simp [nrm]; ring
    rw [e1, e2]
    refine lt_of_le_of_lt ?_ big
    have s1 : n - k = (9 - k) + (n - 9) := by omega
    calc (a + b)^k * (2 * d)^(n-k) ≤ (2 * e)^k * ((2 * e)^(9-k) * (2 * d)^(n-9)) := by
          rw [s1, pow_add]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = (2 * e)^9 * (2 * d)^(n-9) := by rw [← mul_assoc, ← pow_add]; congr 2; omega
  have nn : Nn p := by
    refine nn_mul (nn_ppow ?_ _) (nn_ppow ?_ _) <;> intro c hc <;> simp at hc
    · rcases hc with rfl | rfl <;> positivity
    · subst hc; positivity
  have C : ∀ i, 0 ≤ p.getD i 0 ∧ p.getD i 0 < H := by
    intro i
    constructor
    · rw [List.getD_eq_getElem?_getD]
      by_cases h : i < p.length
      · rw [List.getElem?_eq_getElem h]; exact nn _ (List.getElem_mem h)
      · rw [List.getElem?_eq_none (by omega)]; rfl
    · exact lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (coef_le_nrm p i) (by exact_mod_cast N))
  have L : p.length ≤ n + 1 := by
    have a1 := len_mul (ppow [(a : ℤ), b] k) (ppow [(d : ℤ), d] (n - k)) (ppow_ne _ _ _) (ppow_ne _ _ _)
    have a2 := ppow_len a b k
    have a3 := ppow_len d d (n - k)
    show (mul _ _).length ≤ _
    omega
  refine ⟨C, L, ?_⟩
  have P := horN_pad (X := 2 * H) (H := 0) (n := n + 1) L (fun i => by have := C i; omega)
  have T : segW (mkPar H M d n q1 q2) (a + b * (2 * H)) k = horN (2 * H) (pad 0 (n + 1) p) := by
    simp only [segW, mkPar]
    zify at P ⊢
    rw [P, horI_mul, ppow_hor, ppow_hor]
    simp only [horI, zero_mul, sum_const_zero]
    push_cast; ring
  rw [T, digs_pad (fun i => by have := C i; push_cast; omega) (by have := C 0; omega)]
  simp

include d0 n9 Hq q10 q20 big de hab hbe in
theorem segment_cone {A : Fin 4 → Poly} (hA : ∀ j, (A j).length = n ∧ bdL M (A j) = true ∧
      hN (2 * e) (absL (A j)) (powL (2 * d) n) < H)
    {r : ℝ} (h0 : (a : ℝ) ≤ d * r) (h1 : d * r < b) :
    (∀ s ∈ segRows (mkPar H M d n q1 q2) (shiftL M (A 0)) (shiftL M (A 1)) (shiftL M (A 2))
      (shiftL M (A 3)) (a + b * (2 * H)), Bdd (2 * K) (2 * H / q2) s) ∧
    ∃ D : ℝ, 0 < D ∧ Cone (segRows (mkPar H M d n q1 q2) (shiftL M (A 0)) (shiftL M (A 1))
      (shiftL M (A 2)) (shiftL M (A 3)) (a + b * (2 * H))) q1 q2 K (fun j => D * ev (A j) r)
      (fun j => D * r ^ (3 + 2 * (j : ℕ))) := by
  have SA := fun j => segA_digits (q1 := q1) (q2 := q2) hab hbe (hA j).1 (hA j).2.1 (hA j).2.2
  have SW := fun k hk => segW_digits (M := M) (q1 := q1) (q2 := q2) n9 big de hab hbe k hk
  set p : Fin 4 → Poly := fun j => (hom [(a : ℤ), b] [(d : ℤ), d] (A j)).1 with hp
  set w : Fin 4 → Poly := fun j =>
    mul (ppow [(a : ℤ), b] (3 + 2 * (j : ℕ))) (ppow [(d : ℤ), d] (n - (3 + 2 * (j : ℕ)))) with hw
  let R : ℕ → Row := fun i => ⟨((p 0).getD i 0 + H).toNat / q1, ((p 1).getD i 0 + H).toNat / q1,
    ((p 2).getD i 0 + H).toNat / q1, ((p 3).getD i 0 + H).toNat / q1,
    ((w 0).getD i 0).toNat / q2, ((w 1).getD i 0).toNat / q2, ((w 2).getD i 0).toNat / q2,
    ((w 3).getD i 0).toNat / q2⟩
  have E : segRows (mkPar H M d n q1 q2) (shiftL M (A 0)) (shiftL M (A 1)) (shiftL M (A 2))
      (shiftL M (A 3)) (a + b * (2 * H)) = (List.range (n + 1)).map R := by
    rw [← rows8_map]
    have a0 := (SA 0).2.2; have a1 := (SA 1).2.2; have a2 := (SA 2).2.2; have a3 := (SA 3).2.2
    have b0 := (SW 3 (by norm_num)).2.2; have b1 := (SW 5 (by norm_num)).2.2
    have b2 := (SW 7 (by norm_num)).2.2; have b3 := (SW 9 (by norm_num)).2.2
    rw [segRows]
    exact congrArg₂ (· <| ·) (congrArg₂ (· <| ·) (congrArg₂ (· <| ·) (congrArg₂ (· <| ·)
      (congrArg₂ (· <| ·) (congrArg₂ (· <| ·) (congrArg₂ rows8 a0 a1) a2) a3) b0) b1) b2) b3
  have Rl : ∀ i j, (R i).l j = ((p j).getD i 0 + H).toNat / q1 := by intro i j; fin_cases j <;> rfl
  have Rm : ∀ i j, (R i).m j = ((w j).getD i 0).toNat / q2 := by intro i j; fin_cases j <;> rfl
  have W : ∀ j : Fin 4, (∀ i, 0 ≤ (w j).getD i 0 ∧ (w j).getD i 0 < H) ∧ (w j).length ≤ n + 1 :=
    fun j => ⟨(SW _ (by omega)).1, (SW _ (by omega)).2.1⟩
  rw [E]
  constructor
  · intro s hs j
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    rw [Rl, Rm]
    constructor
    · have cc : |(p j).getD i 0| < H := (SA j).1 i
      have := abs_lt.mp cc
      calc _ ≤ (2 * K * q1) / q1 := Nat.div_le_div_right (by
            have : (2 * K * q1 : ℕ) = 2 * H := by rw [Hq]; ring
            rw [this]; omega)
        _ = 2 * K := Nat.mul_div_cancel _ q10
    · exact Nat.div_le_div_right (by have := (W j).1 i; omega)
  · have dR : (0 : ℝ) < d := Nat.cast_pos.mpr d0
    set y : ℝ := (d * r - a) / (b - d * r) with hy
    have y0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
    have eq : ev [(a : ℤ), b] y = ev [(d : ℤ), d] y * r := by
      have : (b : ℝ) - d * r ≠ 0 := by linarith
      simp only [ev_cons, ev_nil, hy]; push_cast; field_simp; ring
    have B0 : 0 < ev [(d : ℤ), d] y := by simp only [ev_cons, ev_nil]; push_cast; positivity
    refine ⟨ev [(d : ℤ), d] y ^ n, by positivity, n + 1, fun i => y ^ i, R,
      fun i hi => ⟨by positivity, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩, fun j => ?_⟩
    have pe : ev [(d : ℤ), d] y ^ n * ev (A j) r = ev (p j) y := by
      rw [hp]; beta_reduce; rw [hom_fst _ _ _ y eq, (hA j).1]
    have we : ev [(d : ℤ), d] y ^ n * r ^ (3 + 2 * (j : ℕ)) = ev (w j) y := by
      have s : n = (3 + 2 * (j : ℕ)) + (n - (3 + 2 * (j : ℕ))) := by omega
      rw [hw]; beta_reduce
      rw [ev_mul, ppow_ev, ppow_ev, eq, mul_pow]
      nth_rewrite 1 [s]; rw [pow_add]; ring
    beta_reduce
    rw [pe, we, ev_sum (p j) (n+1) (SA j).2.1, ev_sum (w j) (n+1) (W j).2]
    refine ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity),
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity),
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    · rw [Rl]
      have cc : |(p j).getD i 0| < H := (SA j).1 i
      have c := abs_lt.mp cc
      have g : q1 * (((p j).getD i 0 + H).toNat / q1) ≤ ((p j).getD i 0 + H).toNat := Nat.mul_div_le _ _
      have u : (((p j).getD i 0 + H).toNat : ℤ) = (p j).getD i 0 + H := Int.toNat_of_nonneg (by omega)
      generalize ((p j).getD i 0 + H).toNat / q1 = N at g ⊢
      have g' : (q1 : ℤ) * N ≤ (p j).getD i 0 + H := by rw [← u]; exact_mod_cast g
      have g'' : (q1 : ℝ) * N ≤ ((p j).getD i 0 : ℝ) + H := by exact_mod_cast g'
      have hq : (H : ℝ) = K * q1 := by rw [Hq]; push_cast; ring
      rw [hq] at g''
      linarith
    · rw [Rm]
      have g : q2 * (((w j).getD i 0).toNat / q2) ≤ ((w j).getD i 0).toNat := Nat.mul_div_le _ _
      have u : (((w j).getD i 0).toNat : ℤ) = (w j).getD i 0 := Int.toNat_of_nonneg ((W j).1 i).1
      generalize ((w j).getD i 0).toNat / q2 = N at g ⊢
      have g' : (q2 : ℤ) * N ≤ (w j).getD i 0 := by rw [← u]; exact_mod_cast g
      exact_mod_cast g'
    · rw [Rm]
      have g : ((w j).getD i 0).toNat < q2 * (((w j).getD i 0).toNat / q2 + 1) := by
        have := Nat.lt_div_mul_add q20 (a := ((w j).getD i 0).toNat); nlinarith
      have u : (((w j).getD i 0).toNat : ℤ) = (w j).getD i 0 := Int.toNat_of_nonneg ((W j).1 i).1
      generalize ((w j).getD i 0).toNat / q2 = N at g ⊢
      have g' : (w j).getD i 0 < (q2 : ℤ) * (N + 1) := by rw [← u]; exact_mod_cast g
      exact_mod_cast g'.le
end segment

theorem cone_mono {T T' : List Row} (h : ∀ r ∈ T, r ∈ T') {q1 q2 K : ℕ} {a w : Fin 4 → ℝ}
    (c : Cone T q1 q2 K a w) : Cone T' q1 q2 K a w := by
  obtain ⟨n, γ, ρ, g, k⟩ := c
  exact ⟨n, γ, ρ, fun i hi => ⟨(g i hi).1, h _ (g i hi).2⟩, k⟩

theorem table_cone {H M d n q1 q2 K e : ℕ} (d0 : 0 < d) (n9 : 9 ≤ n) (Hq : H = K * q1) (q10 : 0 < q1)
    (q20 : 0 < q2) (big : (2 * e) ^ 9 * (2 * d) ^ (n - 9) < H) (de : d ≤ e)
    {A : Fin 4 → Poly} (hA : ∀ j, (A j).length = n ∧ bdL M (A j) = true ∧
      hN (2 * e) (absL (A j)) (powL (2 * d) n) < H) (a : ℕ) (l : List ℕ)
    (hl : cutsOk e a l = true) :
    (a ≤ e) ∧ (∀ s ∈ tabRows (mkPar H M d n q1 q2) (shiftL M (A 0)) (shiftL M (A 1)) (shiftL M (A 2))
      (shiftL M (A 3)) a l, Bdd (2 * K) (2 * H / q2) s) ∧
    ∀ r : ℝ, (a : ℝ) ≤ d * r → d * r < e → ∃ D : ℝ, 0 < D ∧
      Cone (tabRows (mkPar H M d n q1 q2) (shiftL M (A 0)) (shiftL M (A 1)) (shiftL M (A 2))
        (shiftL M (A 3)) a l) q1 q2 K (fun j => D * ev (A j) r) (fun j => D * r ^ (3 + 2 * (j : ℕ))) := by
  induction l generalizing a with
  | nil =>
    have : a = e := Nat.eq_of_beq_eq_true hl
    subst this
    exact ⟨le_rfl, by simp [tabRows], fun r h0 h1 => absurd h0 (not_le.mpr h1)⟩
  | cons b l ih =>
    simp only [cutsOk, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨i1, i2, i3⟩ := ih b hl.2
    have S := fun r => segment_cone (r := r) d0 n9 Hq q10 q20 big de hl.1 i1 hA
    refine ⟨by omega, ?_, fun r h0 h1 => ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · have dR : (0 : ℝ) < d := Nat.cast_pos.mpr d0
        have ab : (a : ℝ) < b := by exact_mod_cast hl.1
        exact (S (a / d) (by field_simp; exact le_rfl) (by field_simp; exact ab)).1 s hs
      · exact i2 s hs
    · rcases lt_or_ge (d * r) (b : ℝ) with g | g
      · obtain ⟨D, D0, c⟩ := (S r h0 g).2
        exact ⟨D, D0, cone_mono (fun s hs => List.mem_append.mpr (Or.inl hs)) c⟩
      · obtain ⟨D, D0, c⟩ := i3 r g h1
        exact ⟨D, D0, cone_mono (fun s hs => List.mem_append.mpr (Or.inr hs)) c⟩

theorem tableOk_sound {H M d n q1 q2 K v e a1 : ℕ} {l1 : List ℕ} {a2 : ℕ} {l2 : List ℕ}
    {A : Fin 4 → Poly} (h : tableOk H M d n q1 q2 K v e a1 l1 a2 l2 (A 0) (A 1) (A 2) (A 3) = true)
    {r s : ℝ} (r0 : (a1 : ℝ) ≤ d * r) (r1 : d * r < e) (s0 : (a2 : ℝ) ≤ d * s) (s1 : d * s < e) :
    0 ≤ ∑ j : Fin 4, (ev (A j) r * s ^ (3 + 2 * (j : ℕ)) + r ^ (3 + 2 * (j : ℕ)) * ev (A j) s) := by
  simp only [tableOk, parOk, normOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨-, d0, n9, q10, q20, big, de⟩, a0, a1', a2', a3', c1, c2, Hq, bg, ok⟩ := h
  have hA : ∀ j, (A j).length = n ∧ bdL M (A j) = true ∧
      hN (2 * e) (absL (A j)) (powL (2 * d) n) < H := by
    intro j; fin_cases j
    · exact a0
    · exact a1'
    · exact a2'
    · exact a3'
  obtain ⟨-, b1, C1⟩ := table_cone d0 n9 Hq q10 q20 big de hA a1 l1 c1
  obtain ⟨-, b2, C2⟩ := table_cone d0 n9 Hq q10 q20 big de hA a2 l2 c2
  obtain ⟨D, D0, k1⟩ := C1 r r0 r1
  obtain ⟨D', D0', k2⟩ := C2 s s0 s1
  have G := cone_pos (fun x hx => rowOk_sound b2 (b1 x hx) bg (allOk_sound ok x hx)) k1 k2
  have e : ∑ j : Fin 4, (D * ev (A j) r * (D' * s ^ (3 + 2 * (j : ℕ))) +
      D * r ^ (3 + 2 * (j : ℕ)) * (D' * ev (A j) s)) = (D * D') *
      ∑ j : Fin 4, (ev (A j) r * s ^ (3 + 2 * (j : ℕ)) + r ^ (3 + 2 * (j : ℕ)) * ev (A j) s) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e] at G
  exact nonneg_of_mul_nonneg_right G (by positivity)

end T21.Two
