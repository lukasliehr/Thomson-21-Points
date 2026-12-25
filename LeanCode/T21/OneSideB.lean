import T21.OneSide
import T21.OneAxT

/-! # The packed test of the side functions gives the rules of `T21/FaceKernel3.lean` -/
noncomputable section
namespace T21.One
open Finset Real T21.Face T21.Face.K T21.One.K

section
variable {α : Type} {A : AX} {m : ℕ} {P Q : α → List ℕ} {d : α} {R : List α} {F : FV α} {a b : List ℕ}

theorem fvOK_sound (h : fvOK F d R = true) : ∀ i < R.length, (F.u (R.getD i d) < 1152921504606846976 ∧ F.w (R.getD i d) < 1152921504606846976) ∧
    (F.c (R.getD i d) (R.getD (i + 1) d) < 1152921504606846976 ∧ F.e (R.getD i d) (R.getD (i + 1) d) < 1152921504606846976) := fun i hi => by
  have := allN_sound h i hi
  simp only [Bool.and_eq_true] at this
  exact ⟨⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2⟩, ⟨Nat.le_of_ble_eq_true this.2.1, Nat.le_of_ble_eq_true this.2.2⟩⟩

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 18446744073709551616) : pack n f < 18446744073709551616 ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h0 := h 0 (by omega)
    have h1 := ih (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    simp only [pack]; rw [pow_succ]; omega
/-- The payment on interval `i`. -/
def pay (A : AX) (m : ℕ) (d : α) (R : List α) (F : FV α) (a b : List ℕ) (i : ℕ) : ℕ :=
  if i < m then max (F.e (R.getD i d) (R.getD (i + 1) d)) (F.c (R.getD i d) (R.getD (i + 1) d) + dl A.qp A.qn a b i - 16777216 * (K.sum a + K.sum b)) else 0

theorem sideM_eq (G : GAX A m P Q d R) (hF : fvOK F d R = true) (ha : a.length = 8) (hb : b.length = 8) (hs : K.sum a + K.sum b ≤ 2147483648) :
    sideM A (svOf F R) a b = pack (m + 1) (pay A m d R F a b) ∧ ∀ i < m + 1, dl A.qp A.qn a b i ≤ 576460752303423488 := by
  have fv := fvOK_sound hF
  rw [G.len] at fv
  have q1 : ∀ x ∈ A.qp, x < 18446744073709551616 ^ (m + 1) ∧ ∀ i < m + 1, lane x i ≤ 268435456 := fun x hx => G.sm x (by simp [hx])
  have q2 : ∀ x ∈ A.qn, x < 18446744073709551616 ^ (m + 1) ∧ ∀ i < m + 1, lane x i ≤ 268435456 := fun x hx => G.sm x (by simp [hx])
  have D : ∀ i < m + 1, dl A.qp A.qn a b i ≤ 576460752303423488 := fun i hi => by
    have h1 := dot_le' (i := i) a A.qp fun v h => (q1 v h).2 i hi
    have h2 := dot_le' (i := i) b A.qn fun v h => (q2 v h).2 i hi
    unfold dl; omega
  refine ⟨?_, D⟩
  have z := dl_zero ha hb G.l3 G.l4 G.q'
  simp only [sideM, svOf, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  have hs' : 16777216 * (K.sum a + K.sum b) ≤ 36028797018963968 := by omega
  have pe : pay A m d R F a b = fun i => if i < m then max (F.e (R.getD i d) (R.getD (i + 1) d)) (F.c (R.getD i d) (R.getD (i + 1) d) + dl A.qp A.qn a b i - 16777216 * (K.sum a + K.sum b)) else 0 := rfl
  rw [pe]
  clear pe
  generalize 16777216 * (K.sum a + K.sum b) = s at *
  rw [dl_pack a b (fun x hx => (q1 x hx).1) (fun x hx => (q2 x hx).1), pkl2_eq F.c d, pkl2_eq F.e d, G.len, G.o', G.h, pack_mul, pack_add, pack_add,
    mxp_pack (fun i hi => by have := (fv i hi).2.2; split_ifs <;> omega) (fun i hi => by have := (fv i hi).2.1; have := D i hi; split_ifs <;> omega),
    pack_sub fun i hi => by split_ifs <;> omega]
  refine pack_congr fun i hi => ?_
  by_cases c : i < m
  · have c' : i + 1 < m + 1 := by omega
    simp only [c, c', if_true]; omega
  · have c' : ¬ i + 1 < m + 1 := by omega
    have : i = m := by omega
    subst this
    simp only [c, c', if_false, z]; simp

/-- What the test says: `b_i` with the payments of both intervals. -/
theorem sideK_sound (G : GAX A m P Q d R) (hF : fvOK F d R = true) (ha : a.length = 8) (hb : b.length = 8) {f : ℕ → Bool}
    (h : sideK A (svOf F R) a b f = true) : f (sideB A (svOf F R) a b) = true ∧ sideB A (svOf F R) a b < 18446744073709551616 ^ (m + 1) ∧
    (∀ i < m + 1, lane (sideB A (svOf F R) a b) i ≤ 2305843009213693952) ∧ ∀ i < m, ∀ j, (j = i ∨ j = i + 1) →
      lane (sideB A (svOf F R) a b) j + (dl A.pp A.pn a b j + (F.w (R.getD j d) + pay A m d R F a b i)) ≤ F.u (R.getD j d) + 16777216 * (K.sum a + K.sum b) := by
  simp -implicitDefEqProofs only [sideK, force_eq, Bool.and_eq_true] at h
  obtain ⟨hs, h1, h2⟩ := h
  have hs := Nat.le_of_ble_eq_true hs
  have hs : K.sum a + K.sum b ≤ 2147483648 := hs
  have fv := fvOK_sound hF
  rw [G.len] at fv
  obtain ⟨M, D⟩ := sideM_eq G hF ha hb hs
  have p1 : ∀ x ∈ A.pp, x < 18446744073709551616 ^ (m + 1) ∧ ∀ i < m + 1, lane x i ≤ 268435456 := fun x hx => G.sm x (by simp [hx])
  have p2 : ∀ x ∈ A.pn, x < 18446744073709551616 ^ (m + 1) ∧ ∀ i < m + 1, lane x i ≤ 268435456 := fun x hx => G.sm x (by simp [hx])
  have DP : ∀ i < m + 1, dl A.pp A.pn a b i ≤ 576460752303423488 := fun i hi => by
    have h1 := dot_le' (i := i) a A.pp fun v h => (p1 v h).2 i hi
    have h2 := dot_le' (i := i) b A.pn fun v h => (p2 v h).2 i hi
    unfold dl; omega
  have B : ∀ i < m + 1, pay A m d R F a b i ≤ 1729382256910270464 := fun i hi => by
    have := (fv i hi).2; have := D i hi
    unfold pay; split_ifs <;> omega
  set sh : ℕ → ℕ := fun i => if i = 0 then 0 else pay A m d R F a b (i - 1) with hsh
  have B' : ∀ i < m + 1, sh i ≤ 1729382256910270464 := fun i hi => by
    simp only [hsh]; split_ifs
    · omega
    · exact B _ (by omega)
  have eR : sideR A (svOf F R) a b (sideM A (svOf F R) a b) =
      pack (m + 1) fun i => dl A.pp A.pn a b i + (F.w (R.getD i d) + max (pay A m d R F a b i) (sh i)) := by
    rw [M]
    simp only [sideR, svOf, Nat.mul_eq, Nat.add_eq]
    rw [dl_pack a b (fun x hx => (p1 x hx).1) (fun x hx => (p2 x hx).1), pack_shift (by unfold pay; simp), pkl_eq F.w d, G.len, G.h,
      mxp_pack (fun i hi => by have := B i hi; omega) (fun i hi => by have := B' i hi; simp only [hsh] at this; omega), pack_add, pack_add]
  have eL : sideL' A (svOf F R) a b = pack (m + 1) fun i => F.u (R.getD i d) + 16777216 * (K.sum a + K.sum b) := by
    simp only [sideL', svOf, Nat.mul_eq, Nat.add_eq]
    rw [pkl_eq F.u d, G.len, G.o, pack_mul, pack_add]; simp only [mul_one]
  have hsb : sideB A (svOf F R) a b = sideL' A (svOf F R) a b - sideR A (svOf F R) a b (sideM A (svOf F R) a b) := rfl
  have h2 : f (sideB A (svOf F R) a b) = true := h2
  have h1 := Nat.eq_of_beq_eq_true h1
  have RB : ∀ i < m + 1, dl A.pp A.pn a b i + (F.w (R.getD i d) + max (pay A m d R F a b i) (sh i)) < 9223372036854775808 := fun i hi => by
    have := B i hi; have := B' i hi; have := DP i hi; have := (fv i hi).1; omega
  have LB : ∀ i < m + 1, F.u (R.getD i d) + 16777216 * (K.sum a + K.sum b) ≤ 2305843009213693952 := fun i hi => by have := (fv i hi).1; omega
  change Nat.land A.h (sideL' A (svOf F R) a b + A.h - sideR A (svOf F R) a b (sideM A (svOf F R) a b)) = A.h at h1
  rw [eL, eR, G.h, pack_add, pack_sub fun i hi => by have := RB i hi; omega] at h1
  have T := top_sound (fun i hi => by have := LB i hi; omega) h1
  have le : ∀ i < m + 1, dl A.pp A.pn a b i + (F.w (R.getD i d) + max (pay A m d R F a b i) (sh i)) ≤ F.u (R.getD i d) + 16777216 * (K.sum a + K.sum b) := fun i hi => by
    have := T i hi; have := RB i hi; omega
  rw [eL, eR, pack_sub le] at hsb
  have lan : ∀ i < m + 1, lane (sideB A (svOf F R) a b) i = F.u (R.getD i d) + 16777216 * (K.sum a + K.sum b) -
      (dl A.pp A.pn a b i + (F.w (R.getD i d) + max (pay A m d R F a b i) (sh i))) := fun i hi => by
    rw [hsb]; exact lane_pack (fun i hi => by have := LB i hi; omega) hi
  refine ⟨h2, ?_, fun i hi => by rw [lan i hi]; have := LB i hi; omega, fun i hi j hj => ?_⟩
  · rw [hsb]; exact pack_lt fun i hi => by have := LB i hi; omega
  · have := le j (by omega)
    rw [lan j (by omega)]
    rcases hj with rfl | rfl
    · omega
    · have : sh (i + 1) = pay A m d R F a b i := by simp [hsh]
      omega
end

/-! ### Short sides -/
/-- The table as a list. -/
def lsB (n b : ℕ) : List ℕ := (List.range n).map fun i => lane b i
theorem lsB_get {n b i : ℕ} (h : i < n) : (lsB n b).getD i 0 = lane b i := by unfold lsB; simp [List.getD, h]
theorem lsB_len (n b : ℕ) : (lsB n b).length = n := by simp [lsB]
theorem chkS_of {p : Pr} {hs : ℕ} {H : List ℕ} {R : List Row} {B : List ℕ} (len : R.length = B.length)
    (h : ∀ i, i + 1 < R.length → intS p hs H (R.getD i r0) (R.getD (i + 1) r0) (B.getD i 0) (B.getD (i + 1) 0) = true) : chkS p hs H R B = true := by
  induction R generalizing B with
  | nil => cases B with
    | nil => rfl
    | cons b B => simp at len
  | cons r R ih =>
    cases B with
    | nil => simp at len
    | cons b B =>
      rw [chkS.eq_def]
      dsimp only
      rw [Bool.and_eq_true]
      refine ⟨?_, ih (by simpa using len) fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩
      cases R with
      | nil => cases B with
        | nil => rfl
        | cons b' B => simp at len
      | cons r' R =>
        cases B with
        | nil => simp at len
        | cons b' B => simpa using h 0 (by simp)
theorem chkL_of {p : Pr} {hs : ℕ} {H : List ℕ} {R : List RowL} {B : List ℕ} (len : R.length = B.length)
    (h : ∀ i, i + 1 < R.length → intL p hs H (R.getD i rl0) (R.getD (i + 1) rl0) (B.getD i 0) (B.getD (i + 1) 0) = true) : chkL p hs H R B = true := by
  induction R generalizing B with
  | nil => cases B with
    | nil => rfl
    | cons b B => simp at len
  | cons r R ih =>
    cases B with
    | nil => simp at len
    | cons b B =>
      rw [chkL.eq_def]
      dsimp only
      rw [Bool.and_eq_true]
      refine ⟨?_, ih (by simpa using len) fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩
      cases R with
      | nil => cases B with
        | nil => rfl
        | cons b' B => simp at len
      | cons r' R =>
        cases B with
        | nil => simp at len
        | cons b' B => simpa using h 0 (by simp)

variable {a b : List ℕ} {p : Pr}
theorem gaxS : GAX axS1 39 Row.P Row.Q r0 rowS := axOK_sound axS1_ok
theorem gaxL : GAX axL1 20 RowL.P RowL.Q rl0 rowL := axOK_sound axL1_ok
/-- The vector of the short side. -/
def bS (p : Pr) (a b : List ℕ) : ℕ := sideB axS1 (svOf (fvS p) rowS) a b
def bL (p : Pr) (a b : List ℕ) : ℕ := sideB axL1 (svOf (fvL p) rowL) a b

theorem fvS_u (p : Pr) (r : Row) : (fvS p).u r = 144115188075855872 + r.I := by simp only [fvS, Nat.add_eq]
theorem fvS_w (p : Pr) (r : Row) : (fvS p).w r = p.k * (2 * r.g * (23148 + r.x)) := by simp only [fvS, Nat.add_eq, Nat.mul_eq]
theorem fvL_u (p : Pr) (r : RowL) : (fvL p).u r = 144115188075855872 + (r.I + (p.aa r.s * 1048576 + p.kk r.s r.l * 65536)) := by
  simp only [fvL, Nat.add_eq, Nat.mul_eq]
theorem fvL_w (p : Pr) (r : RowL) : (fvL p).w r = p.bb r.s * 4194304 + ((Nat.div (p.cc r.s r.l * (16384 + r.x)) 128 + 1) +
    (p.kk r.s r.l * 51328 + p.mm r.B0 r.B1 r.B2 * 4194304)) := by simp only [fvL, Nat.add_eq, Nat.mul_eq]
theorem mx_max (a b : ℕ) : mx a b = max a b := mx_eq a b
theorem nodS_of {k hs b M W U : ℕ} {H : List ℕ} {r : Row} (hU : U = 144115188075855872 + r.I) (hW : W = k * (2 * r.g * (23148 + r.x)))
    (h : b + (dot H r.P + (W + M)) ≤ U + 16777216 * hs) : nodS k hs H r b M = true := by
  unfold T21.Face.K.nodS
  simp -implicitDefEqProofs only [Nat.ble_eq, Nat.mul_eq, Nat.add_eq]
  subst hU hW; omega
theorem sideS_rules (ha : a.length = 8) (hb : b.length = 8) (hF : fvOK (fvS p) r0 rowS = true) {f : ℕ → Bool}
    (h : sideK axS1 (svOf (fvS p) rowS) a b f = true) : chkS p (K.sum (hl a b)) (hl a b) rowS (lsB 40 (bS p a b)) = true := by
  obtain ⟨-, -, -, KK⟩ := sideK_sound gaxS hF ha hb h
  refine chkS_of (by rw [gaxS.len, lsB_len]) fun i hi => ?_
  rw [gaxS.len] at hi
  rw [lsB_get (by omega), lsB_get (by omega), sum_hl]
  have k0 := KK i (by omega) i (.inl rfl)
  have k1 := KK i (by omega) (i + 1) (.inr rfl)
  rw [dl_eq ha hb gaxS.l1 gaxS.l2 (gaxS.lp _ (by omega)).1 (gaxS.p _ (by omega))] at k0 k1
  have e : pay axS1 39 r0 rowS (fvS p) a b i = mx (p.lam * (rowS.getD i r0).e) ((rowS.getD i r0).C + (dot (hl a b) (rowS.getD i r0).Q +
      p.k * (Nat.div (((rowS.getD i r0).g - (rowS.getD (i + 1) r0).g) * ((rowS.getD (i + 1) r0).x - (rowS.getD i r0).x)) 2 + 1)) - (K.sum a + K.sum b) * 16777216) := by
    rw [pay, if_pos (by omega), dl_eq ha hb gaxS.l3 gaxS.l4 (gaxS.lp _ (by omega)).2 (gaxS.q _ (by omega)), mx_max]
    simp only [fvS, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    congr 2
    · ring
    · ring
  rw [e] at k0 k1
  unfold T21.Face.K.intS
  simp -implicitDefEqProofs only [Bool.and_eq_true, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  exact ⟨nodS_of (fvS_u ..) (fvS_w ..) k0, nodS_of (fvS_u ..) (fvS_w ..) k1⟩

theorem nodL_of {hs b M W U : ℕ} {H : List ℕ} {r : RowL}
    (hU : U = 144115188075855872 + (r.I + (p.aa r.s * 1048576 + p.kk r.s r.l * 65536)))
    (hW : W = p.bb r.s * 4194304 + ((Nat.div (p.cc r.s r.l * (16384 + r.x)) 128 + 1) + (p.kk r.s r.l * 51328 + p.mm r.B0 r.B1 r.B2 * 4194304)))
    (h : b + (dot H r.P + (W + M)) ≤ U + 16777216 * hs) : nodL p hs H r b M = true := by
  subst hU hW
  have e : ∀ (l1 l2 A B C D E F G b I hs x : ℕ), b + (x + (B * l1 + ((C + 1) + (D * 51328 + E * l1)) + M)) ≤ l2 + (I + (A * 1048576 + F * 65536)) + 16777216 * hs →
      Nat.ble (Nat.add b (Nat.add x (Nat.add (Nat.mul B l1) (Nat.add (Nat.add C 1) (Nat.add (Nat.mul D 51328) (Nat.add (Nat.mul E l1) M))))))
        (Nat.add l2 (Nat.add I (Nat.add (Nat.mul hs 16777216) (Nat.add (Nat.mul A 1048576) (Nat.mul F 65536))))) = true := by
    intros; simp only [Nat.ble_eq, Nat.mul_eq, Nat.add_eq]; omega
  exact e 4194304 144115188075855872 _ _ _ _ _ _ 0 _ _ _ _ h
theorem sideL_rules (ha : a.length = 8) (hb : b.length = 8) (hF : fvOK (fvL p) rl0 rowL = true) {f : ℕ → Bool}
    (h : sideK axL1 (svOf (fvL p) rowL) a b f = true) : chkL p (K.sum (hl a b)) (hl a b) rowL (lsB 21 (bL p a b)) = true := by
  obtain ⟨-, -, -, KK⟩ := sideK_sound gaxL hF ha hb h
  refine chkL_of (by rw [gaxL.len, lsB_len]) fun i hi => ?_
  rw [gaxL.len] at hi
  rw [lsB_get (by omega), lsB_get (by omega), sum_hl]
  have k0 := KK i (by omega) i (.inl rfl)
  have k1 := KK i (by omega) (i + 1) (.inr rfl)
  rw [dl_eq ha hb gaxL.l1 gaxL.l2 (gaxL.lp _ (by omega)).1 (gaxL.p _ (by omega))] at k0 k1
  have e : pay axL1 20 rl0 rowL (fvL p) a b i = mx (p.lam * (rowL.getD i rl0).e) ((rowL.getD i rl0).C + (dot (hl a b) (rowL.getD i rl0).Q +
      ((Nat.div ((p.cc (rowL.getD i rl0).s (rowL.getD i rl0).l - p.cc (rowL.getD (i + 1) rl0).s (rowL.getD (i + 1) rl0).l) * ((rowL.getD (i + 1) rl0).x - (rowL.getD i rl0).x)) 512 + 1) +
      (Nat.div (((p.mm (rowL.getD i rl0).B0 (rowL.getD i rl0).B1 (rowL.getD i rl0).B2 - p.mm (rowL.getD (i + 1) rl0).B0 (rowL.getD (i + 1) rl0).B1 (rowL.getD (i + 1) rl0).B2) *
        ((rowL.getD (i + 1) rl0).x - (rowL.getD i rl0).x)) * 262144) 3251 + 1))) - (K.sum a + K.sum b) * 16777216) := by
    rw [pay, if_pos (by omega), dl_eq ha hb gaxL.l3 gaxL.l4 (gaxL.lp _ (by omega)).2 (gaxL.q _ (by omega)), mx_max]
    simp only [fvL, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    congr 2
    · ring
    · ring
  rw [e] at k0 k1
  unfold T21.Face.K.intL
  simp -implicitDefEqProofs only [Bool.and_eq_true, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  exact ⟨nodL_of (fvL_u ..) (fvL_w ..) k0, nodL_of (fvL_u ..) (fvL_w ..) k1⟩

/-- Both parts of the side function of an edge. -/
theorem sdS_sound (ha : a.length = 8) (hb : b.length = 8) (hF : fvOK (fvS p) r0 rowS = true) {f : ℕ → Bool}
    (h : sideK axS1 (svOf (fvS p) rowS) a b f = true) {i : ℕ} (hi : i + 1 < 40) : SdS leg2 p (hl a b) (lsB 40 (bS p a b)) i :=
  chkS_sound tabs.S (by rw [hl]; simp [ha, hb]) (sideS_rules ha hb hF h) (by rw [lenS]; exact hi)
theorem sdL_sound (ha : a.length = 8) (hb : b.length = 8) (hF : fvOK (fvL p) rl0 rowL = true) {f : ℕ → Bool}
    (h : sideK axL1 (svOf (fvL p) rowL) a b f = true) {i : ℕ} (hi : i + 1 < 21) : SdL leg2 p (hl a b) (lsB 21 (bL p a b)) i :=
  chkL_sound tabs.L (by rw [hl]; simp [ha, hb]) (sideL_rules ha hb hF h) (by rw [lenL]; exact hi)
end T21.One
#print axioms T21.One.sideK_sound
#print axioms T21.One.sdS_sound
#print axioms T21.One.sdL_sound
