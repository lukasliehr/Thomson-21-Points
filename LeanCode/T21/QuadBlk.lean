import T21.QuadPoly

/-! # Sums of squares with weights: the meaning of `sqs` and `blks` -/
noncomputable section
namespace T21.Quad
open Finset K MvPolynomial

variable {n : ℕ}

/-- all variables of the tree are below `n` -/
def vb (n : ℕ) : Ht → Bool
  | .lf _ => true
  | .nd i _ a b => Nat.blt i n && vb n a && vb n b
  | .mu i _ b => Nat.blt i n && vb n b
theorem tev_congr {A : Type*} [CommRing A] {x y : ℕ → A} (h : ∀ i < n, x i = y i) (c : ℕ → ℤ) : ∀ {t}, vb n t = true → tev x c t = tev y c t
  | .lf k, _ => rfl
  | .nd i g a b, hv => by
    simp only [vb, Bool.and_eq_true, Nat.blt_eq] at hv
    rw [tev, tev, tev_congr h c hv.1.2, tev_congr h c hv.2, h i hv.1.1]
  | .mu i g b, hv => by
    simp only [vb, Bool.and_eq_true, Nat.blt_eq] at hv
    rw [tev, tev, tev_congr h c hv.2, h i hv.1]

/-- Kronecker point -/
def kr (n L : ℕ) (g : ℕ → ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ := eval fun i : Fin n => (2 : ℤ) ^ (L * g i)
theorem kr_xv (L : ℕ) (g : ℕ → ℕ) {i : ℕ} (h : i < n) : kr n L g (xv n i) = 2 ^ (L * g i) := by simp [kr, xv, h]

/-- the polynomial of a row -/
def rowP (n w D : ℕ) (t : Ht) : MvPolynomial (Fin n) ℤ := tev (xv n) (dig w D) t
/-- sum of the squares of the rows -/
def sqP (n w : ℕ) : List ℕ → List Ht → MvPolynomial (Fin n) ℤ
  | D :: Ds, t :: Ts => rowP n w D t * rowP n w D t + sqP n w Ds Ts
  | _, _ => 0
/-- the trees of a table fit to the point -/
def tabOk (n L : ℕ) (g : ℕ → ℕ) (Ts : List Ht) : Bool := Ts.all fun t => vb n t && tok (fun i => L * g i) t

theorem kr_rowP {L : ℕ} {g : ℕ → ℕ} (w D : ℕ) {t : Ht} (hv : vb n t = true) (ht : tok (fun i => L * g i) t = true) :
    kr n L g (rowP n w D t) = (ex w (Nat.pred (Nat.pow 2 w)) D t : ℤ) - 2 ^ (w - 1) * one t := by
  rw [rowP, map_tev, tev_congr (y := fun i => (2 : ℤ) ^ (L * g i)) (fun i hi => kr_xv L g hi) _ hv, ex_exv _ _ _ ht, one_onev ht, exv_dig]

theorem sq_trunc (a b : ℕ) : (((a - b + (b - a)) * (a - b + (b - a)) : ℕ) : ℤ) = ((a : ℤ) - b) * (a - b) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [Nat.cast_sub h]; ring

theorem sqs_sound {L : ℕ} {g : ℕ → ℕ} {w : ℕ} {f : ℕ → Bool} : ∀ {Ds : List ℕ} {Ts : List Ht} {s : ℕ}, tabOk n L g Ts = true →
    sqs w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) Ds f Ts (Ts.map one) s = true → ∃ S : ℕ, f S = true ∧ (S : ℤ) = s + kr n L g (sqP n w Ds Ts)
  | [], Ts, s, _, h => ⟨s, h, by simp [sqP]⟩
  | D :: Ds, [], s, _, h => absurd h (by simp [sqs])
  | D :: Ds, t :: Ts, s, ht, h => by
    simp only [tabOk, List.all_cons, Bool.and_eq_true] at ht
    have h' : sqs w (Nat.pred (Nat.pow 2 w)) (Nat.pow 2 (Nat.pred w)) Ds f Ts (Ts.map one)
      (s + (ex w (Nat.pred (Nat.pow 2 w)) D t - 2 ^ (w - 1) * one t + (2 ^ (w - 1) * one t - ex w (Nat.pred (Nat.pow 2 w)) D t))
        * (ex w (Nat.pred (Nat.pow 2 w)) D t - 2 ^ (w - 1) * one t + (2 ^ (w - 1) * one t - ex w (Nat.pred (Nat.pow 2 w)) D t))) = true := h
    obtain ⟨S, h1, h2⟩ := sqs_sound (Ts := Ts) (by simpa [tabOk] using ht.2) h'
    refine ⟨S, h1, ?_⟩
    rw [h2, Nat.cast_add, sq_trunc, sqP, map_add, map_mul, kr_rowP w D ht.1.1 ht.1.2]
    push_cast; ring

/-- `∑ W 2^s ∑ row^2` over the blocks; every block has a list of trees and a weight -/
def blkP (n : ℕ) : List Blk → List (List Ht × MvPolynomial (Fin n) ℤ) → MvPolynomial (Fin n) ℤ
  | b :: l, w :: ws => w.2 * (2 ^ b.s * sqP n b.w b.D w.1) + blkP n l ws
  | _, _ => 0

theorem blks_sound {L : ℕ} {g : ℕ → ℕ} {f : ℤ → Bool} : ∀ {l : List Blk} {ws : List (List Ht × MvPolynomial (Fin n) ℤ)} {Z : ℤ},
    (∀ w ∈ ws, tabOk n L g w.1 = true) → blks f l (ws.map fun w => ⟨w.1, w.1.map one, kr n L g w.2⟩) Z = true →
    ∃ Z', f Z' = true ∧ Z' = Z + kr n L g (blkP n l ws)
  | [], ws, Z, _, h => ⟨Z, h, by simp [blkP]⟩
  | b :: l, [], Z, _, h => absurd h (by simp [blks])
  | b :: l, w :: ws, Z, ht, h => by
    have h' : sqs b.w (Nat.pred (Nat.pow 2 b.w)) (Nat.pow 2 (Nat.pred b.w)) b.D (fun S => frc (Nat.shiftLeft S b.s) fun S =>
        frcZ (Int.add Z (Int.mul (kr n L g w.2) (Int.ofNat S))) fun Z' => blks f l (ws.map fun w => ⟨w.1, w.1.map one, kr n L g w.2⟩) Z')
        w.1 (w.1.map one) 0 = true := h
    obtain ⟨S, h1, h2⟩ := sqs_sound (n := n) (ht w (List.mem_cons_self ..)) h'
    simp only [frc_eq, frcZ_eq] at h1
    obtain ⟨Z', h3, h4⟩ := blks_sound (fun w hw => ht w (List.mem_cons_of_mem _ hw)) h1
    refine ⟨Z', h3, ?_⟩
    change Z' = Z + kr n L g w.2 * ((S <<< b.s : ℕ) : ℤ) + _ at h4
    rw [h4, blkP, map_add, map_mul, map_mul, map_pow, Nat.shiftLeft_eq, Nat.cast_mul, h2]
    simp only [map_ofNat]; push_cast; ring

theorem sqP_nonneg (x : ℕ → ℝ) (w : ℕ) : ∀ (Ds : List ℕ) (Ts : List Ht), 0 ≤ rv x (sqP n w Ds Ts)
  | [], _ => by simp [sqP]
  | _ :: _, [] => by simp [sqP]
  | D :: Ds, t :: Ts => by rw [sqP, map_add, map_mul]; exact add_nonneg (mul_self_nonneg _) (sqP_nonneg x w Ds Ts)
theorem blkP_nonneg {x : ℕ → ℝ} : ∀ {l : List Blk} {ws : List (List Ht × MvPolynomial (Fin n) ℤ)}, (∀ w ∈ ws, 0 ≤ rv x w.2) → 0 ≤ rv x (blkP n l ws)
  | [], _, _ => by simp [blkP]
  | _ :: _, [], _ => by simp [blkP]
  | b :: l, w :: ws, h => by
    rw [blkP, map_add, map_mul, map_mul]
    refine add_nonneg (mul_nonneg (h w (List.mem_cons_self ..)) (mul_nonneg ?_ (sqP_nonneg x _ _ _))) (blkP_nonneg fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp [map_pow, map_ofNat]

theorem Bd.zero {d : ℕ} {b : ℤ} (h : 0 ≤ b) : Bd (0 : MvPolynomial (Fin n) ℤ) d b := ⟨by simp, by rwa [l1_zero]⟩
/-- `∑ (number of leaves)^2` -/
def lv2 (Ts : List Ht) : ℕ := (Ts.map fun t => lvs t * lvs t).sum
theorem Bd.rowP (w D : ℕ) (t : Ht) : Bd (rowP n w D t) (dgr t) (lvs t * 2 ^ (w - 1)) := Bd.tev Bd.xv (dig_abs w D) t
theorem Bd.sqP {w d : ℕ} : ∀ (Ds : List ℕ) (Ts : List Ht), (Ts.all fun t => Nat.ble (dgr t) d) = true → Bd (sqP n w Ds Ts) (2 * d) (lv2 Ts * (2 ^ (w - 1) * 2 ^ (w - 1)))
  | [], Ts, _ => Bd.zero (by positivity)
  | _ :: _, [], _ => Bd.zero (by positivity)
  | D :: Ds, t :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h
    have h1 := Bd.rowP (n := n) w D t
    refine ((h1.mul h1).mono (by omega) le_rfl).add (Bd.sqP Ds Ts h.2) |>.mono le_rfl (le_of_eq ?_)
    simp only [lv2, List.map_cons, List.sum_cons]; push_cast; ring
theorem okB_pow {b : Blk} (h : okB b = true) : (2 : ℤ) ^ b.s * (2 ^ (b.w - 1) * 2 ^ (b.w - 1)) ≤ 2 ^ 76 := by
  simp only [okB, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1; have h2 : 2 * b.w + b.s ≤ 78 := Nat.le_of_ble_eq_true h.2
  rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- total bound of the weights: `∑ (norm of the weight) * lv2` -/
theorem Bd.blkP {d : ℕ} : ∀ {l : List Blk} {ws : List (List Ht × MvPolynomial (Fin n) ℤ)} {ks : List ℕ}, l.all okB = true →
    List.Forall₂ (fun w k => ∃ d1 d2 c : ℕ, 2 * d1 + d2 ≤ d ∧ (w.1.all fun t => Nat.ble (dgr t) d1) = true ∧ Bd w.2 d2 (c : ℤ) ∧ c * lv2 w.1 = k) ws ks →
    Bd (blkP n l ws) d (ks.sum * 2 ^ 76 : ℕ)
  | [], _, _, _, _ => Bd.zero (by positivity)
  | _ :: _, [], _, _, _ => Bd.zero (by positivity)
  | b :: l, w :: ws, k :: ks, hb, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    obtain ⟨⟨d1, d2, c, e1, e2, e3, e4⟩, h'⟩ := List.forall₂_cons.1 h
    have h1 := Bd.sqP (n := n) (w := b.w) b.D w.1 e2
    have h2 : Bd ((2 : MvPolynomial (Fin n) ℤ) ^ b.s) 0 (2 ^ b.s) := by
      have := Bd.int (n := n) (2 ^ b.s); rw [abs_of_pos (by positivity)] at this; push_cast at this; exact this
    have h3 := (e3.mul (h2.mul h1)).mono (d' := d) (b := (k * 2 ^ 76 : ℕ)) (by omega) (by
      have := okB_pow hb.1
      rw [← e4]; push_cast
      calc (c : ℤ) * (2 ^ b.s * (lv2 w.1 * (2 ^ (b.w - 1) * 2 ^ (b.w - 1)))) = c * lv2 w.1 * (2 ^ b.s * (2 ^ (b.w - 1) * 2 ^ (b.w - 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity))
    refine (h3.add (Bd.blkP hb.2 h')).mono le_rfl (le_of_eq ?_)
    simp only [List.sum_cons]; push_cast; ring
end T21.Quad
