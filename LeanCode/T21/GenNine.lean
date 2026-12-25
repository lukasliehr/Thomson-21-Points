import T21.GenNineK
import T21.GenJoin

/-! # A test for one hull, applied to finished states -/

noncomputable section
open Finset
namespace T21.Gen
open Hull27 Hull27.Atlas

variable {T : Atlas} {w F : ℕ} {φ : ℕ → Label}

/-! ## Bits -/

theorem bit_add {M t : ℕ} (h : M.testBit t = false) (j : ℕ) : (M + 2 ^ t).testBit j = (M.testBit j || decide (j = t)) := by
  rcases Nat.lt_trichotomy j t with l | rfl | l
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt l]; simp [show j ≠ t by omega]
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, h]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + (t + 1) := ⟨j - (t + 1), by omega⟩
    rw [Nat.testBit_add, Nat.testBit_add M]
    have q : M / 2 ^ t % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      have := of_decide_eq_false h; omega
    have e : (M + 2 ^ t) / 2 ^ (t + 1) = M / 2 ^ (t + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (by positivity)]; omega
    rw [e]; simp [show k + (t + 1) ≠ t by omega]

/-- Different darts with labels in `1 .. 21` pass the test `darts`. -/
theorem darts_of : ∀ {n F M : ℕ}, (∀ k < 3 * n, ∃ a, 1 ≤ a ∧ a ≤ 21 ∧ byt F k = 8 * a) →
    (∀ k < 3 * n, M.testBit (dn F k) = false) → (∀ k < 3 * n, ∀ l < 3 * n, dn F k = dn F l → k = l) → darts n F M = true
  | 0, _, _, _, _, _ => rfl
  | n + 1, F, M, lab, zero, inj => by
    obtain ⟨a, a1, a2, ha⟩ := lab 0 (by omega)
    obtain ⟨b, b1, b2, hb⟩ := lab 1 (by omega)
    obtain ⟨c, c1, c2, hc⟩ := lab 2 (by omega)
    have l1 : ∀ x, 1 ≤ x → x ≤ 21 → lab1 (8 * x) = true := fun x h1 h2 => by interval_cases x <;> rfl
    have fa : Nat.land F 255 = 8 * a := by rw [land255, ← ha]; simp [byt]
    have fb : Nat.land (Nat.shiftRight F 8) 255 = 8 * b := by rw [show (8 : ℕ) = 8 * 1 from rfl, by_eq, hb]
    have fc : Nat.land (Nat.shiftRight F 16) 255 = 8 * c := by rw [show (16 : ℕ) = 8 * 2 from rfl, by_eq, hc]
    have d0 : dn F 0 = 32 * a + b := by simp [dn, fv, ha, hb]
    have d1 : dn F 1 = 32 * b + c := by simp [dn, fv, hb, hc]
    have d2 : dn F 2 = 32 * c + a := by simp [dn, fv, hc, ha]
    have next : ∀ k, byt (Nat.shiftRight F 24) k = byt F (3 + k) := fun k => by
      rw [show (24 : ℕ) = 8 * 3 from rfl, shr, byt_div]
    have dnext : ∀ k, dn (Nat.shiftRight F 24) k = dn F (3 + k) := fun k => by
      unfold dn fv; rw [next, next, show 3 + (k / 3 * 3 + (k + 1) % 3) = (3 + k) / 3 * 3 + (3 + k + 1) % 3 by omega]
    -- one dart
    have one : ∀ (N x y : ℕ) (k : ℕ → Bool), N.testBit (32 * x + y) = false → k (N + 2 ^ (32 * x + y)) = true → dart1 (8 * x) (8 * y) k N = true := by
      intro N x y k h1 h2
      have e : Nat.add (Nat.mul 4 (8 * x)) (Nat.shiftRight (8 * y) 3) = 32 * x + y := by rw [shr3]; show 4 * (8 * x) + y = _; ring
      unfold dart1
      rw [e, and_iff]; constructor
      · have : Nat.land (Nat.shiftRight N (32 * x + y)) 1 = 0 := by
          rw [show Nat.land (Nat.shiftRight N (32 * x + y)) 1 = Nat.shiftRight N (32 * x + y) % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1,
            show Nat.shiftRight N (32 * x + y) = N / 2 ^ (32 * x + y) from Nat.shiftRight_eq_div_pow _ _]
          rw [Nat.testBit_eq_decide_div_mod_eq] at h1
          have := of_decide_eq_false h1; omega
        rw [this]; rfl
      · rw [show Nat.add N (Nat.shiftLeft 1 (32 * x + y)) = N + 2 ^ (32 * x + y) by rw [show Nat.shiftLeft 1 (32 * x + y) = 1 * 2 ^ (32 * x + y) from Nat.shiftLeft_eq _ _, one_mul]; rfl]
        exact h2
    have z0 := zero 0 (by omega); have z1 := zero 1 (by omega); have z2 := zero 2 (by omega)
    have n01 : dn F 0 ≠ dn F 1 := fun h => by have := inj 0 (by omega) 1 (by omega) h; omega
    have n02 : dn F 0 ≠ dn F 2 := fun h => by have := inj 0 (by omega) 2 (by omega) h; omega
    have n12 : dn F 1 ≠ dn F 2 := fun h => by have := inj 1 (by omega) 2 (by omega) h; omega
    rw [d0] at z0 n01 n02; rw [d1] at z1 n01 n12; rw [d2] at z2 n02 n12
    have t1 : (M + 2 ^ (32 * a + b)).testBit (32 * b + c) = false := by rw [bit_add z0, z1]; simpa using Ne.symm n01
    have t2 : (M + 2 ^ (32 * a + b) + 2 ^ (32 * b + c)).testBit (32 * c + a) = false := by
      rw [bit_add t1, bit_add z0, z2]; simpa using ⟨Ne.symm n02, Ne.symm n12⟩
    have rest := darts_of (n := n) (F := Nat.shiftRight F 24) (M := M + 2 ^ (32 * a + b) + 2 ^ (32 * b + c) + 2 ^ (32 * c + a))
      (fun k hk => by rw [next]; exact lab _ (by omega))
      (fun k hk => by
        have i0 : dn F (3 + k) ≠ dn F 0 := fun h => by have := inj (3 + k) (by omega) 0 (by omega) h; omega
        have i1 : dn F (3 + k) ≠ dn F 1 := fun h => by have := inj (3 + k) (by omega) 1 (by omega) h; omega
        have i2 : dn F (3 + k) ≠ dn F 2 := fun h => by have := inj (3 + k) (by omega) 2 (by omega) h; omega
        rw [d0] at i0; rw [d1] at i1; rw [d2] at i2
        rw [dnext, bit_add t2, bit_add t1, bit_add z0, zero _ (by omega)]; simp [i0, i1, i2])
      (fun k hk l hl h => by rw [dnext, dnext] at h; have := inj _ (by omega) _ (by omega) h; omega)
    show and (lab1 (Nat.land F 255)) (and (lab1 (Nat.land (Nat.shiftRight F 8) 255)) (and (lab1 (Nat.land (Nat.shiftRight F 16) 255))
      (dart1 (Nat.land F 255) (Nat.land (Nat.shiftRight F 8) 255) (dart1 (Nat.land (Nat.shiftRight F 8) 255) (Nat.land (Nat.shiftRight F 16) 255)
        (dart1 (Nat.land (Nat.shiftRight F 16) 255) (Nat.land F 255) (darts n (Nat.shiftRight F 24)))) M))) = true
    rw [fa, fb, fc, and_iff, and_iff, and_iff]
    exact ⟨l1 a a1 a2, l1 b b1 b2, l1 c c1 c2, one _ _ _ _ z0 (one _ _ _ _ t1 (one _ _ _ _ t2 rest))⟩

/-! ## The comparison of a finished state with `F` -/

/-- number of the first dart of the face `i` -/
def ky (F i : ℕ) : ℕ := 32 * fv F (3 * i + 1) + fv F (3 * i)

/-- one face of `F` in the state `w` -/
structure Nine (w F i : ℕ) : Prop where
  a : byt F (3 * i) = 8 * fv F (3 * i)
  b : byt F (3 * i + 1) = 8 * fv F (3 * i + 1)
  c : byt F (3 * i + 2) = 8 * fv F (3 * i + 2)
  c1 : 1 ≤ fv F (3 * i + 2)
  ab : fv F (3 * i) < fv F (3 * i + 1)
  ac : fv F (3 * i) < fv F (3 * i + 2)
  eq : byt w (ky F i) = byt F (3 * i + 2)

theorem nines_ok : ∀ {n F p : ℕ}, nines w n F (8 * p + 7) = true ∨ nines w n F (8 * p) = true → p < 704 ∧
    (∀ i < n, Nine w F i ∧ p < ky F i ∧ ky F i < 704) ∧ ∀ j < n, ∀ i < j, ky F i < ky F j
  | 0, F, p, h => by
    have : p < 704 := by
      rcases h with h | h <;> have := Nat.ble_eq.mp h <;> omega
    exact ⟨this, by simp, by simp⟩
  | n + 1, F, p, h => by
    obtain ⟨p', hp, h⟩ : ∃ p', (p' = 8 * p + 7 ∨ p' = 8 * p) ∧ nines w (n + 1) F p' = true := by
      rcases h with h | h
      · exact ⟨_, .inl rfl, h⟩
      · exact ⟨_, .inr rfl, h⟩
    have h : nine1 w (Nat.land F 16777215) p' (fun q => nines w n (Nat.shiftRight F 24) q) = true := h
    set f := Nat.land F 16777215 with hf
    have ef : f = F % 256 ^ 3 := by rw [hf]; exact Nat.and_two_pow_sub_one_eq_mod F 24
    have b0 : Nat.land f 255 = byt F 0 := by rw [land255, ef, Nat.mod_mod_of_dvd _ (by norm_num)]; simp [byt]
    have b1 : Nat.land (Nat.shiftRight f 8) 255 = byt F 1 := by
      rw [show (8 : ℕ) = 8 * 1 from rfl, by_eq, ef]; unfold byt; omega
    have b2 : Nat.shiftRight f 16 = byt F 2 := by
      rw [show (16 : ℕ) = 8 * 2 from rfl, shr, ef]; unfold byt; omega
    unfold nine1 at h
    simp only [force_eq] at h
    rw [b0, b1, b2] at h
    obtain ⟨h1, h⟩ := and_iff.mp h
    obtain ⟨h2, h⟩ := and_iff.mp h
    obtain ⟨h3, h⟩ := and_iff.mp h
    obtain ⟨h4, h⟩ := and_iff.mp h
    obtain ⟨h5, h⟩ := and_iff.mp h
    obtain ⟨h6, h⟩ := and_iff.mp h
    have h1 : f &&& 460551 = 0 := Nat.eq_of_beq_eq_true h1
    have h2 : 524288 ≤ f := Nat.ble_eq.mp h2
    have h3 : byt F 0 < byt F 1 := Nat.ble_eq.mp h3
    have h4 : byt F 0 < byt F 2 := Nat.ble_eq.mp h4
    have h5 : p' < 32 * byt F 1 + byt F 0 := Nat.ble_eq.mp h5
    have h6 := Nat.eq_of_beq_eq_true h6
    -- all bytes are multiples of 8
    have m : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 → byt F k % 8 = 0 := by
      have g : ∀ k, (460551 >>> (8 * k)) &&& 7 = 7 → (f >>> (8 * k)) % 8 = 0 := fun k e => by
        have : (f &&& 460551) >>> (8 * k) = 0 := by rw [h1]; exact Nat.zero_shiftRight _
        rw [Nat.shiftRight_and_distrib] at this
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← Nat.and_two_pow_sub_one_eq_mod]
        show (f >>> (8 * k)) &&& 7 = 0
        rw [← e, ← Nat.and_assoc, this, Nat.zero_and]
      have s : ∀ k, f >>> (8 * k) = f / 256 ^ k := fun k => shr f k
      rintro k (rfl | rfl | rfl)
      · have := g 0 (by decide); rw [s, ef] at this; unfold byt; omega
      · have := g 1 (by decide); rw [s, ef] at this; unfold byt; omega
      · have := g 2 (by decide); rw [s, ef] at this; unfold byt; omega
    have m0 := m 0 (by simp); have m1 := m 1 (by simp); have m2 := m 2 (by simp)
    have c8 : 8 ≤ byt F 2 := by rw [ef] at h2; unfold byt; omega
    have k0 : 8 * ky F 0 = 32 * byt F 1 + byt F 0 := by show 8 * (32 * (byt F 1 / 8) + byt F 0 / 8) = _; omega
    rw [show Nat.add (Nat.mul 32 (byt F 1)) (byt F 0) = 32 * byt F 1 + byt F 0 from rfl, ← k0] at h6 h
    rw [by_eq] at h6
    obtain ⟨q9, r1, r2⟩ := nines_ok (n := n) (.inr h)
    have next : ∀ k, byt (Nat.shiftRight F 24) k = byt F (3 + k) := fun k => by
      rw [show (24 : ℕ) = 8 * 3 from rfl, shr, byt_div]
    have kn : ∀ i, ky (Nat.shiftRight F 24) i = ky F (i + 1) := fun i => by
      unfold ky fv; rw [next, next, show 3 + (3 * i + 1) = 3 * (i + 1) + 1 by ring, show 3 + 3 * i = 3 * (i + 1) by ring]
    have fn : ∀ k, fv (Nat.shiftRight F 24) k = fv F (3 + k) := fun k => by unfold fv; rw [next]
    have pk : p < ky F 0 := by omega
    refine ⟨by omega, fun i hi => ?_, fun j hj i hi => ?_⟩
    · cases i with
      | zero =>
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, h6⟩, pk, q9⟩ <;> simp only [fv, Nat.mul_zero, Nat.zero_add] <;> omega
      | succ i =>
        obtain ⟨N, l1, l2⟩ := r1 i (by omega)
        rw [kn] at l1 l2
        obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := N
        rw [kn] at n7
        rw [next, fn, show 3 + 3 * i = 3 * (i + 1) by ring] at n1
        rw [next, fn, show 3 + (3 * i + 1) = 3 * (i + 1) + 1 by ring] at n2
        rw [next, fn, show 3 + (3 * i + 2) = 3 * (i + 1) + 2 by ring] at n3
        rw [fn, show 3 + (3 * i + 2) = 3 * (i + 1) + 2 by ring] at n4
        rw [fn, fn, show 3 + 3 * i = 3 * (i + 1) by ring, show 3 + (3 * i + 1) = 3 * (i + 1) + 1 by ring] at n5
        rw [fn, fn, show 3 + 3 * i = 3 * (i + 1) by ring, show 3 + (3 * i + 2) = 3 * (i + 1) + 2 by ring] at n6
        rw [next, show 3 + (3 * i + 2) = 3 * (i + 1) + 2 by ring] at n7
        exact ⟨⟨n1, n2, n3, n4, n5, n6, n7⟩, by omega, l2⟩
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      cases i with
      | zero => have := (r1 j (by omega)).2.1; rwa [kn] at this
      | succ i => have := r2 j (by omega) i (by omega); rwa [kn, kn] at this

/-- The state is the hull `F`, and the darts of `F` are different. -/
theorem nines_fit (S : Shape T w φ) (h : nines w 38 F 255 = true) : Fit T F ∧ darts 38 F 0 = true := by
  obtain ⟨-, N, inc⟩ := nines_ok (p := 31) (.inl h)
  have byl : ∀ k, fv F k ≤ 31 := fun k => by have := byt_lt F k; unfold fv; omega
  have A : ∀ i < 38, lb (fv F (3 * i)) ∧ lb (fv F (3 * i + 1)) ∧ lb (fv F (3 * i + 2)) ∧
      T.Tri (φ (fv F (3 * i))) (φ (fv F (3 * i + 1))) (φ (fv F (3 * i + 2))) := fun i hi => by
    obtain ⟨⟨a, b, c, c1, ab, ac, eq⟩, l1, l2⟩ := N i hi
    have ha := byl (3 * i)
    have eq : byt w (32 * fv F (3 * i + 1) + fv F (3 * i)) = byt F (3 * i + 2) := eq
    unfold ky at l1 l2
    have hb : lb (fv F (3 * i + 1)) := ⟨by omega, by omega⟩
    have h0 : byt w (32 * fv F (3 * i + 1) + fv F (3 * i)) ≠ 0 := by omega
    have hx : lb (fv F (3 * i)) := by by_contra k; exact h0 (S.out _ _ ha k hb)
    obtain ⟨z, hz, e, t⟩ := S.tri _ _ hx hb h0
    obtain rfl : fv F (3 * i + 2) = z := by omega
    exact ⟨hx, hb, hz, t⟩
  refine ⟨⟨φ, fun x y h1 h2 h3 h4 => S.inj x y ⟨h1, h2⟩ ⟨h3, h4⟩, fun i hi => (A i hi).2.2.2⟩, darts_of ?_ (by simp) ?_⟩
  · intro k hk
    obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 3 ∧ k = 3 * i + r := ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨n, -, -⟩ := N i (by omega)
    obtain ⟨a, b, c, -⟩ := A i (by omega)
    interval_cases r
    · exact ⟨_, a.1, a.2, n.a⟩
    · exact ⟨_, b.1, b.2, n.b⟩
    · exact ⟨_, c.1, c.2, n.c⟩
  · intro k hk l hl e
    obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 3 ∧ k = 3 * i + r := ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨j, s, hs, rfl⟩ : ∃ i r, r < 3 ∧ l = 3 * i + r := ⟨l / 3, l % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    have hi : i < 38 := by omega
    have hj : j < 38 := by omega
    obtain ⟨n, -, -⟩ := N i hi
    obtain ⟨m, -, -⟩ := N j hj
    obtain ⟨a, b, c, t⟩ := A i hi
    obtain ⟨a', b', c', t'⟩ := A j hj
    have key : fv F (3 * i) = fv F (3 * j) → fv F (3 * i + 1) = fv F (3 * j + 1) → i = j := fun h1 h2 => by
      have e : ky F i = ky F j := by unfold ky; rw [h1, h2]
      rcases Nat.lt_trichotomy i j with l | l | l
      · have := inc j hj i l; omega
      · exact l
      · have := inc i hi j l; omega
    -- equal first two corners have equal third corners
    have thr : ∀ {x y z x' y' z' : ℕ}, lb z → lb z' → T.turn (φ x) (φ y) = φ z → T.turn (φ x') (φ y') = φ z' → x = x' → y = y' → z = z' := by
      rintro x y z _ _ z' hz hz' e1 e2 rfl rfl
      exact S.inj z z' hz hz' (e1.symm.trans e2)
    have la := a.2; have lb := b.2; have lc := c.2; have la' := a'.2; have lb' := b'.2; have lc' := c'.2
    have ab := n.ab; have ac := n.ac; have ab' := m.ab; have ac' := m.ac
    have D : ∀ i r, r < 3 → dn F (3 * i + r) = 32 * fv F (3 * i + r) + fv F (3 * i + (r + 1) % 3) := fun i r hr => by
      unfold dn; rw [show (3 * i + r) / 3 * 3 + (3 * i + r + 1) % 3 = 3 * i + (r + 1) % 3 by omega]
    rw [D i r hr, D j s hs] at e
    interval_cases r <;> interval_cases s <;> norm_num at e
    · have := key (by omega) (by omega); omega
    · have := thr c a' t.a.next t'.b.next (by omega) (by omega); omega
    · have := thr c b' t.a.next t'.c.next (by omega) (by omega); omega
    · have := thr a c' t.b.next t'.a.next (by omega) (by omega); omega
    · have := thr a a' t.b.next t'.b.next (by omega) (by omega)
      have := key (by omega) (by omega); omega
    · have := thr a b' t.b.next t'.c.next (by omega) (by omega); omega
    · have := thr b c' t.c.next t'.a.next (by omega) (by omega); omega
    · have := thr b a' t.c.next t'.b.next (by omega) (by omega); omega
    · have := thr b b' t.c.next t'.c.next (by omega) (by omega)
      have := key (by omega) (by omega); omega

/-- The test never applies if `H` excludes hulls. -/
theorem nineJ_ok {H : ℕ → ℕ → Bool} (no : ∀ F D, H F D = true → darts 38 F 0 = true → ¬Fit T F) : Never (nineJ H) T := by
  intro d w φ hd S
  match d, hd with
  | [F, D], hd =>
    obtain ⟨h1, h2⟩ := and_iff.mp hd
    obtain ⟨f, g⟩ := nines_fit S h1
    exact no F D h2 g f
  | [], hd => exact absurd hd (by simp [nineJ])
  | [_], hd => exact absurd hd (by simp [nineJ])
  | _ :: _ :: _ :: _, hd => exact absurd hd (by simp [nineJ])

end T21.Gen
#print axioms T21.Gen.nineJ_ok
