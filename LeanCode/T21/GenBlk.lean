import T21.GenBlkK
import T21.GenGood
import T21.GenPackU
import T21.GenEight

/-! # Long lists of hulls in blocks: the same as one long list -/
noncomputable section
set_option exponentiation.threshold 1100
namespace T21.Gen
open T21.Hull27

/-- one number with the hulls `h 0, ..., h (n - 1)`; it is never computed -/
def joinH (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => joinH h n + 2 ^ (912 * n) * h n
/-- the list of a tree of blocks as one number -/
def listB (T : Tr) (n : ℕ) : ℕ := joinH (hullB T) n

variable {h : ℕ → ℕ} {T : Tr} {n : ℕ}

theorem joinH_lt (hb : ∀ k, h k < 2 ^ 912) : ∀ n, joinH h n < 2 ^ (912 * n)
  | 0 => by simp [joinH]
  | n + 1 => by
    have a := joinH_lt hb n
    have b : 2 ^ (912 * n) * h n ≤ 2 ^ (912 * n) * (2 ^ 912 - 1) := Nat.mul_le_mul_left _ (by have := hb n; omega)
    have c : 2 ^ (912 * (n + 1)) = 2 ^ (912 * n) * 2 ^ 912 := by rw [← pow_add]; ring_nf
    have d : 1 ≤ 2 ^ 912 := Nat.one_le_two_pow
    rw [joinH, c]
    generalize 2 ^ (912 * n) = p at *
    generalize 2 ^ 912 = q at *
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le d
    simp only [Nat.add_sub_cancel_left] at b
    nlinarith

theorem hullAt_join (hb : ∀ k, h k < 2 ^ 912) : ∀ n, ∀ k < n, hullAt (joinH h n) k = h k
  | 0, _, hk => absurd hk (by omega)
  | n + 1, k, hk => by
    rw [hullAt_eq, joinH]
    rcases Nat.lt_or_ge k n with l | l
    · have ih := hullAt_join hb n k l
      rw [hullAt_eq] at ih
      obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      have e : 2 ^ (912 * (k + 1 + d)) * h (k + 1 + d) = 2 ^ (912 * k) * (2 ^ 912 * (2 ^ (912 * d) * h (k + 1 + d))) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih
    · obtain rfl : k = n := by omega
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (joinH_lt hb k), zero_add]
      exact Nat.mod_eq_of_lt (hb k)

theorem hullB_lt (T : Tr) (k : ℕ) : hullB T k < 2 ^ 912 := by
  unfold hullB; rw [hullAt_eq]; exact Nat.mod_lt _ (by positivity)

/-- **The hulls of the long list** -/
theorem hullAt_listB {k : ℕ} (hk : k < n) : hullAt (listB T n) k = hullB T k := hullAt_join (hullB_lt T) n k hk

theorem hullJB_eq (T : Tr) (n m P Q k w : ℕ) : hullJB T n [m, P, Q, k] w = and (Nat.blt (numB m k) n) (and (perms P Q 21 8)
    (Bool.rec (motive := fun _ => Bool) (facesM w P 38 (hullB T (numB m k))) (faces w P 38 (hullB T (numB m k))) (Nat.beq (Nat.land m 1) 0))) := by
  rw [hullJB, frc']

theorem hullJB_sub (T : Tr) (n : ℕ) : Sub (hullJB T n) (hullJ (listB T n) n) := by
  intro d w h
  match d, h with
  | [m, P, Q, k], h =>
    rw [hullJB_eq] at h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h2
    refine ⟨[Nat.land m 1, P, Q, numB m k], and_iff.mpr ⟨h1, and_iff.mpr ⟨h2, ?_⟩⟩⟩
    rw [hullAt_listB (Nat.blt_eq.mp h1)]
    exact h3
  | [], h => cases h
  | [_], h => cases h
  | [_, _], h => cases h
  | [_, _, _], h => cases h
  | _ :: _ :: _ :: _ :: _ :: _, h => cases h

/-- A search with a list in blocks is a search with one long list. -/
theorem Search.blk {J : List ℕ → ℕ → Bool} {D : List Cls} {C : Cls} {N : List ℕ}
    (h : Search (orJ (sumJ D) (orJ J (hullJB T n))) C N) : Search (orJ (sumJ D) (orJ J (hullJ (listB T n) n))) C N := by
  have s : Sub (orJ (sumJ D) (orJ J (hullJB T n))) (orJ (sumJ D) (orJ J (hullJ (listB T n) n))) := (Sub.refl _).or ((Sub.refl _).or (hullJB_sub T n))
  exact fun T c I n1 n2 => h T c I (s.never n1) (s.never n2)

theorem Shuts8.sub {J' J : List ℕ → ℕ → Bool} (s : Sub J' J) {N : List ℕ} {C : Cls} {R : List (List ℕ)} (h : Shuts8 J' N C R) : Shuts8 J N C R := fun r hr => by
  obtain ⟨b, hb, cl⟩ := h r hr
  exact ⟨b, hb, fun T c X K num no => cl T c X K num (s.never no)⟩
/-- the same for a root of degree 8 -/
theorem Shuts8.blk {J : List ℕ → ℕ → Bool} {D : List Cls} {C : Cls} {N : List ℕ} {R : List (List ℕ)}
    (h : Shuts8 (orJ (sumJ D) (orJ J (hullJB T n))) N C R) : Shuts8 (orJ (sumJ D) (orJ J (hullJ (listB T n) n))) N C R :=
  h.sub ((Sub.refl _).or ((Sub.refl _).or (hullJB_sub T n)))

/-! ## Statements for all hulls from the blocks -/

/-- `P` holds for the hulls of the block `B`, the block with the number `j` of a list of `n` hulls. -/
def InBlk (P : ℕ → Prop) (n j B : ℕ) : Prop := ∀ i < 256, 256 * j + i < n → P (hullAt B i)
/-- `P` holds for the hulls of the first `m` blocks. -/
def Blks (P : ℕ → Prop) (T : Tr) (n m : ℕ) : Prop := ∀ j < m, InBlk P n j (T.get j)
theorem Blks.nil {P : ℕ → Prop} : Blks P T n 0 := fun _ h => absurd h (by omega)
theorem Blks.snoc {P : ℕ → Prop} {m B : ℕ} (H : Blks P T n m) (h : InBlk P n m B) (e : T.get m = B) : Blks P T n (m + 1) := fun j hj => by
  rcases Nat.lt_or_ge j m with l | l
  · exact H j l
  · obtain rfl : j = m := by omega
    rw [e]; exact h
/-- **All hulls of the list** -/
theorem Blks.all {P : ℕ → Prop} {m : ℕ} (H : Blks P T n m) (hm : n ≤ 256 * m) : ∀ k < n, P (hullAt (listB T n) k) := fun k hk => by
  rw [hullAt_listB hk]
  have a : Nat.shiftRight k 8 = k / 256 := Nat.shiftRight_eq_div_pow k 8
  have b : Nat.land k 255 = k % 256 := Nat.and_two_pow_sub_one_eq_mod k 8
  unfold hullB; rw [a, b]
  exact H (k / 256) (by omega) (k % 256) (Nat.mod_lt _ (by norm_num)) (by have := Nat.div_add_mod k 256; omega)

/-- the darts of a hull are different -/
def Good (F : ℕ) : Prop := darts 38 F 0 = true
theorem inBlk_good {c j B : ℕ} (h : goodHulls B c 0 = true) (e : n ≤ 256 * j + c) : InBlk Good n j B := fun i _ hi =>
  goodHulls_ok h i (Nat.zero_le _) (by omega)
/-- a statement for the first `c` hulls of a block -/
theorem inBlk_of {P : ℕ → Prop} {c j B : ℕ} (h : ∀ i < c, P (hullAt B i)) (e : n ≤ 256 * j + c) : InBlk P n j B := fun i _ hi => h i (by omega)
theorem inBlk_full {P : ℕ → Prop} {j B : ℕ} (h : ∀ i < 256, P (hullAt B i)) : InBlk P n j B := fun i hi _ => h i hi
theorem inBlk_good_full {j B : ℕ} (h : goodHulls B 256 0 = true) : InBlk Good n j B := fun i i6 _ =>
  goodHulls_ok h i (Nat.zero_le _) (by omega)
theorem good_blks {m : ℕ} (H : Blks Good T n m) (hm : n ≤ 256 * m) : goodHulls (listB T n) n 0 = true :=
  goodHulls_of fun j hj => by rw [zero_add]; exact H.all hm j hj

end T21.Gen
#print axioms T21.Gen.Search.blk
#print axioms T21.Gen.Shuts8.blk
#print axioms T21.Gen.good_blks
