import T21.GenPackV
import T21.GenNineUse

/-! # The test with nine labels with short data is a case of the test with full data -/
noncomputable section
namespace T21.Gen
open T21.Hull27

theorem pk3_ex {IX : Tr} {V Z R rb a b c F D : ℕ} {k : ℕ → ℕ → Bool} (h : pk3 IX V Z R rb a b c F D k = true) : ∃ F D, k F D = true := by
  unfold pk3 at h; exact ⟨_, _, h⟩
theorem pk2_ex {IX : Tr} {V Z R rb b : ℕ} {k : ℕ → ℕ → Bool} : ∀ (n F D : ℕ), pk2 IX V Z R rb b k n F D = true → ∃ F D, k F D = true
  | 0, F, D, h => ⟨F, D, h⟩
  | n + 1, F, D, h => by
    have e : pk2 IX V Z R rb b k (n + 1) F D = Bool.rec (motive := fun _ => Bool) (pk2 IX V Z R rb b k n F D)
        (pk3 IX V Z R rb (8 * n + 8) b (Nat.land (Nat.shiftRight R (8 * n + 8)) 255) F D (pk2 IX V Z R rb b k n))
        (Nat.blt (8 * n + 8) (Nat.land (Nat.shiftRight R (8 * n + 8)) 255)) := rfl
    rw [e] at h
    cases c : Nat.blt (8 * n + 8) (Nat.land (Nat.shiftRight R (8 * n + 8)) 255) with
    | false => rw [c] at h; exact pk2_ex n F D h
    | true =>
      rw [c] at h
      obtain ⟨F', D', h⟩ := pk3_ex h
      exact pk2_ex n F' D' h
theorem pk1_ex {IX : Tr} {V Z : ℕ} {k : ℕ → ℕ → Bool} : ∀ (m F D : ℕ), pk1 IX V Z k m F D = true → ∃ F D, k F D = true
  | 0, F, D, h => ⟨F, D, h⟩
  | m + 1, F, D, h => by
    obtain ⟨F', D', h⟩ := pk2_ex m F D (show pk2 IX V Z (Nat.land (Nat.shiftRight V (32 * (8 * m + 8) + 24)) low) (Nat.land (Nat.shiftRight Z (3 * (8 * m + 8))) 15)
      (8 * m + 8) (pk1 IX V Z k m) m F D = true from h)
    exact pk1_ex m F' D' h

/-- every state that the test `J'` closes is closed by `J` with other data -/
def Sub (J' J : List ℕ → ℕ → Bool) : Prop := ∀ d w, J' d w = true → ∃ d', J d' w = true

theorem Sub.refl (J : List ℕ → ℕ → Bool) : Sub J J := fun d _ h => ⟨d, h⟩
theorem Sub.never {J' J : List ℕ → ℕ → Bool} (h : Sub J' J) {T : Atlas} (n : Never J T) : Never J' T := fun d w φ e =>
  (h d w e).elim fun d' e' => n d' w φ e'
theorem orJ0 {J1 J2 : List ℕ → ℕ → Bool} {c w : ℕ} {d : List ℕ} (e : Nat.beq c 0 = true) : orJ J1 J2 (c :: d) w = J1 d w := by
  show (Bool.rec (motive := fun _ => Bool) (J2 d w) (J1 d w) (Nat.beq c 0) : Bool) = _
  rw [e]
theorem orJ1 {J1 J2 : List ℕ → ℕ → Bool} {c w : ℕ} {d : List ℕ} (e : Nat.beq c 0 = false) : orJ J1 J2 (c :: d) w = J2 d w := by
  show (Bool.rec (motive := fun _ => Bool) (J2 d w) (J1 d w) (Nat.beq c 0) : Bool) = _
  rw [e]
theorem Sub.or {J1 J2 K1 K2 : List ℕ → ℕ → Bool} (h1 : Sub J1 K1) (h2 : Sub J2 K2) : Sub (orJ J1 J2) (orJ K1 K2) := by
  intro d w h
  cases d with
  | nil => cases h
  | cons c d =>
    cases e : Nat.beq c 0 with
    | true =>
      rw [orJ0 e] at h
      obtain ⟨d', h⟩ := h1 d w h
      exact ⟨0 :: d', h⟩
    | false =>
      rw [orJ1 e] at h
      obtain ⟨d', h⟩ := h2 d w h
      exact ⟨1 :: d', h⟩
theorem frc' (e : ℕ) (f : ℕ → Bool) : force e f = f e := rfl
theorem look (w j q : ℕ) (hj : j < 2 ^ 24) : Nat.land (Nat.shiftRight (Nat.add (Nat.shiftLeft w 24) j) (Nat.add q 24)) 255 = Nat.land (Nat.shiftRight w q) 255 := by
  show (w <<< 24 + j) >>> (q + 24) &&& 255 = w >>> q &&& 255
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_comm q, pow_add, ← Nat.div_div_eq_div_mul]
  congr 2; omega
theorem ninesV_eq (w j : ℕ) (hj : j < 2 ^ 24) : ∀ n F p, ninesV (Nat.add (Nat.shiftLeft w 24) j) n F p = nines w n F p
  | 0, _, _ => rfl
  | n + 1, F, p => by
    show nineV1 _ (Nat.land F 16777215) p (fun q => ninesV _ n (Nat.shiftRight F 24) q) = nine1 w (Nat.land F 16777215) p fun q => nines w n (Nat.shiftRight F 24) q
    simp only [ninesV_eq w j hj n]
    generalize Nat.land F 16777215 = f
    unfold nineV1 nine1
    simp only [frc', look w j _ hj]
theorem nineL_eq (IX : Tr) (H : ℕ → ℕ → Bool) (Z w m : ℕ) (e : m = 21) :
    nineL IX H [Z] w = pk1 IX (Nat.add (Nat.shiftLeft w 24) (Nat.land Z 16777215)) Z
      (fun F D => force (Nat.add D (labD Z)) fun D => and (ninesV (Nat.add (Nat.shiftLeft w 24) (Nat.land Z 16777215)) 38 F 255) (H F D)) m 0 0 := by
  subst e; rw [nineL, frc']
theorem nineL_sub (IX : Tr) (H : ℕ → ℕ → Bool) : Sub (nineL IX H) (nineJ H) := by
  intro d w h
  match d, h with
  | [Z], h =>
    obtain ⟨m, e⟩ : ∃ m, m = 21 := ⟨_, rfl⟩
    rw [nineL_eq IX H Z w m e] at h
    obtain ⟨F, D, h⟩ := pk1_ex m 0 0 h
    have h : and (ninesV (Nat.add (Nat.shiftLeft w 24) (Nat.land Z 16777215)) 38 F 255) (H F (Nat.add D (labD Z))) = true := h
    have hj : Nat.land Z 16777215 < 2 ^ 24 := by
      show Z &&& (2 ^ 24 - 1) < 2 ^ 24
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    rw [ninesV_eq w _ hj] at h
    exact ⟨[F, Nat.add D (labD Z)], h⟩

  | [], h => cases h
  | _ :: _ :: _, h => cases h

/-- A search with short data is a search with full data. -/
theorem Search.long {IX : Tr} {H : ℕ → ℕ → Bool} {D : List Cls} {HH nH : ℕ} {C : Cls} {N : List ℕ}
    (h : Search (orJ (sumJ D) (orJ (nineL IX H) (hullJ HH nH))) C N) : Search (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) C N := by
  have s : Sub (orJ (sumJ D) (orJ (nineL IX H) (hullJ HH nH))) (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) := (Sub.refl _).or ((nineL_sub IX H).or (Sub.refl _))
  exact fun T c I n1 n2 => h T c I (s.never n1) (s.never n2)

end T21.Gen
#print axioms T21.Gen.Search.long
