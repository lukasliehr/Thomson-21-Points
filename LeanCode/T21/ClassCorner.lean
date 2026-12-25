import T21.ClassRing

/-! # The faces of a triangulation in the list of a class certificate -/
noncomputable section
namespace T21.Cls
open Finset T21.Hull27
open T21.Face.K (Fa)
open scoped Classical

/-! ### Corner values do not depend on the orientation -/
theorem land3 (x : ℕ) : Nat.land x 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
theorem adr_eq (q j k : ℕ) : adr q j k = k / 4 % 4 + (4 * (j % 4) + (16 * (k % 4) + (64 * (j / 4 % 4) + 256 * (q / 16)))) := by
  show Nat.land (k >>> 2) 3 + (4 * Nat.land j 3 + (16 * Nat.land k 3 + (64 * Nat.land (j >>> 2) 3 + 256 * (q >>> 4)))) = _
  simp only [land3, Nat.shiftRight_eq_div_pow]
theorem flip_num {a b c d e : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    flip (a + (4 * b + (16 * c + (64 * d + 256 * e)))) = d + (4 * c + (16 * b + (64 * a + 256 * e))) := by
  have r (n : ℕ) : flip n = 64 * (n % 4) + (16 * (n / 4 % 4) + (4 * (n / 16 % 4) + (n / 64 % 4 + 256 * (n / 256)))) := by
    show 64 * Nat.land n 3 + (16 * Nat.land (n >>> 2) 3 + (4 * Nat.land (n >>> 4) 3 + (Nat.land (n >>> 6) 3 + 256 * (n >>> 8)))) = _
    simp only [land3, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  rw [r]; omega
theorem flip_adr (q j k : ℕ) : flip (adr q j k) = adr q k j := by
  rw [adr_eq, adr_eq, flip_num (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]

theorem symm_sound {M A : ℕ} : ∀ {n : ℕ}, symm M A n = true → ∀ i < n, bit A i = bit A (flip i) ∧
    ent (ch M i) 0 = ent (ch M (flip i)) 0 ∧ ent (ch M i) 24 = ent (ch M (flip i)) 48 ∧ ent (ch M i) 72 = ent (ch M (flip i)) 72
  | 0, _, i, hi => absurd hi (by omega)
  | n + 1, h, i, hi => by
    have h : Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (symm M A n)
      (Nat.beq (bit A n).toNat (bit A (flip n)).toNat)) (Nat.beq (ent (ch M n) 0) (ent (ch M (flip n)) 0)))
      (Nat.beq (ent (ch M n) 24) (ent (ch M (flip n)) 48))) (Nat.beq (ent (ch M n) 72) (ent (ch M (flip n)) 72)) = true := h
    cases e1 : Nat.beq (ent (ch M n) 72) (ent (ch M (flip n)) 72)
    · rw [e1] at h; cases h
    cases e2 : Nat.beq (ent (ch M n) 24) (ent (ch M (flip n)) 48)
    · rw [e1, e2] at h; cases h
    cases e3 : Nat.beq (ent (ch M n) 0) (ent (ch M (flip n)) 0)
    · rw [e1, e2, e3] at h; cases h
    cases e4 : Nat.beq (bit A n).toNat (bit A (flip n)).toNat
    · rw [e1, e2, e3, e4] at h; cases h
    rw [e1, e2, e3, e4] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact symm_sound h i hi
    · exact ⟨by have := Nat.eq_of_beq_eq_true e4; revert this; cases bit A i <;> cases bit A (flip i) <;> simp, Nat.eq_of_beq_eq_true e3, Nat.eq_of_beq_eq_true e2, Nat.eq_of_beq_eq_true e1⟩

/-- `Sy D n`: the entries below `n` pass `symm`. -/
theorem cv_flip {M A n q j k : ℕ} (h : symm M A n = true) (h1 : adr q j k < n) (h2 : adr q k j < n) (x y : Bool) :
    cv M (adr q j k) x y = cv M (adr q k j) y x := by
  have a := symm_sound h _ h1
  have b := symm_sound h _ h2
  rw [flip_adr] at a b
  obtain ⟨-, a0, a1, a2⟩ := a
  obtain ⟨-, -, b1, -⟩ := b
  cases x <;> cases y
  · exact a0
  · exact a1
  · exact b1.symm
  · exact a2
theorem bit_flip {M A n q j k : ℕ} (h : symm M A n = true) (h1 : adr q j k < n) : bit A (adr q j k) = bit A (adr q k j) := by
  have a := (symm_sound h _ h1).1; rwa [flip_adr] at a

/-! ### One face -/
/-- sum of the corner values; `l i`: the side opposite to `q i` is long -/
def gs (M q0 q1 q2 : ℕ) (l0 l1 l2 : Bool) : ℕ :=
  cv M (adr q0 q2 q1) l1 l2 + (cv M (adr q1 q0 q2) l2 l0 + cv M (adr q2 q1 q0) l0 l1)
theorem gs_rot (M q0 q1 q2 : ℕ) (l0 l1 l2 : Bool) : gs M q1 q2 q0 l1 l2 l0 = gs M q0 q1 q2 l0 l1 l2 := by unfold gs; ring
theorem adr_lt {q j k n : ℕ} (h : q < 16 * n) : adr q j k < 256 * n := by rw [adr_eq]; omega
theorem gs_swap {M A n q0 q1 q2 : ℕ} (h : symm M A (256 * n) = true) (h0 : q0 < 16 * n) (h1 : q1 < 16 * n) (h2 : q2 < 16 * n)
    (l0 l1 l2 : Bool) : gs M q0 q2 q1 l0 l2 l1 = gs M q0 q1 q2 l0 l1 l2 := by
  unfold gs
  rw [cv_flip h (adr_lt h0) (adr_lt h0) l2 l1, cv_flip h (adr_lt h2) (adr_lt h2) l1 l0, cv_flip h (adr_lt h1) (adr_lt h1) l0 l2]; ring
theorem use_iff {A q0 q1 q2 : ℕ} : use A q0 q1 q2 = true ↔ bit A (adr q0 q2 q1) = true ∧ bit A (adr q1 q0 q2) = true ∧ bit A (adr q2 q1 q0) = true := by
  have e : use A q0 q1 q2 = Bool.rec false (Bool.rec false (bit A (adr q0 q2 q1)) (bit A (adr q1 q0 q2))) (bit A (adr q2 q1 q0)) := rfl
  rw [e]; cases bit A (adr q0 q2 q1) <;> cases bit A (adr q1 q0 q2) <;> cases bit A (adr q2 q1 q0) <;> simp

/-- The list `F` contains all faces with corners in `Q`. -/
def Full (D : CT) (Q F : List ℕ) : Prop :=
  ∀ q0 ∈ Q, ∀ q1 ∈ Q, ∀ q2 ∈ Q, q0 ≤ q1 → q1 ≤ q2 → use D.A q0 q1 q2 = true → code q0 q1 q2 ∈ F

variable {D : CT} {Q F : List ℕ} {n : ℕ} {ι : Type}

/-- some order of the corners is in the list -/
theorem face_order (hs : symm D.M D.A (256 * n) = true) (hF : Full D Q F) (hQ : ∀ q ∈ Q, q < 16 * n) (q : ι → ℕ) (l : ι → Bool) (x y z : ι)
    (hx : q x ∈ Q) (hy : q y ∈ Q) (hz : q z ∈ Q) (hu : use D.A (q x) (q y) (q z) = true) :
    ∃ a b c, (({a, b, c} : Set ι) = {x, y, z}) ∧ gs D.M (q a) (q b) (q c) (l a) (l b) (l c) = gs D.M (q x) (q y) (q z) (l x) (l y) (l z) ∧
      code (q a) (q b) (q c) ∈ F ∧ q a ∈ Q ∧ q b ∈ Q ∧ q c ∈ Q := by
  obtain ⟨u0, u1, u2⟩ := use_iff.mp hu
  have kx := hQ _ hx; have ky := hQ _ hy; have kz := hQ _ hz
  have v0 := (bit_flip hs (adr_lt kx)).symm.trans u0
  have v1 := (bit_flip hs (adr_lt ky)).symm.trans u1
  have v2 := (bit_flip hs (adr_lt kz)).symm.trans u2
  have r1 := gs_rot D.M (q x) (q y) (q z) (l x) (l y) (l z)
  have r2 := gs_rot D.M (q y) (q z) (q x) (l y) (l z) (l x)
  rcases le_total (q x) (q y) with a | a <;> rcases le_total (q y) (q z) with b | b <;> rcases le_total (q x) (q z) with c | c
  · exact ⟨x, y, z, rfl, rfl, hF _ hx _ hy _ hz a b hu, hx, hy, hz⟩
  · exact ⟨x, y, z, rfl, rfl, hF _ hx _ hy _ hz a b hu, hx, hy, hz⟩
  · exact ⟨x, z, y, by grind, gs_swap hs kx ky kz _ _ _, hF _ hx _ hz _ hy c b (use_iff.mpr ⟨v0, v2, v1⟩), hx, hz, hy⟩
  · exact ⟨z, x, y, by grind, r2.trans r1, hF _ hz _ hx _ hy c a (use_iff.mpr ⟨u2, u0, u1⟩), hz, hx, hy⟩
  · exact ⟨y, x, z, by grind, (gs_swap hs ky kz kx _ _ _).trans r1, hF _ hy _ hx _ hz a c (use_iff.mpr ⟨v1, v0, v2⟩), hy, hx, hz⟩
  · exact ⟨y, z, x, by grind, r1, hF _ hy _ hz _ hx b c (use_iff.mpr ⟨u1, u2, u0⟩), hy, hz, hx⟩
  · exact ⟨z, y, x, by grind, (gs_swap hs kz kx ky _ _ _).trans (r2.trans r1), hF _ hz _ hy _ hx b a (use_iff.mpr ⟨v2, v1, v0⟩), hz, hy, hx⟩
  · exact ⟨z, y, x, by grind, (gs_swap hs kz kx ky _ _ _).trans (r2.trans r1), hF _ hz _ hy _ hx b a (use_iff.mpr ⟨v2, v1, v0⟩), hz, hy, hx⟩

theorem kk_eq (K a b c : ℕ) : kk K a b c = K - (a + (b + c)) * 2 ^ 30 := by
  show K - (a + (b + c)) <<< 30 = _; rw [Nat.shiftLeft_eq]
/-- position of the value for two long spokes -/
def ps (x y : Bool) : ℕ := Bool.rec (Bool.rec 0 24 y) (Bool.rec 48 72 y) x
theorem gs_num (M q0 q1 q2 : ℕ) (l0 l1 l2 : Bool) : gs M q0 q1 q2 l0 l1 l2 =
    ent (ch M (adr q0 q2 q1)) (ps l1 l2) + (ent (ch M (adr q1 q0 q2)) (ps l2 l0) + ent (ch M (adr q2 q1 q0)) (ps l0 l1)) := by
  cases l0 <;> cases l1 <;> cases l2 <;> simp [gs, cv, ps]
theorem faS_k (T : CT) (q0 q1 q2 : ℕ) : (faS T q0 q1 q2).k = T.K - gs T.M q0 q1 q2 false false false * 2 ^ 30 := by
  simp only [faS, kk_eq, gs_num, ps]
theorem faL_k (T : CT) (q0 q1 q2 : ℕ) : (faL T q0 q1 q2).k = T.K - gs T.M q0 q1 q2 true false false * 2 ^ 30 := by
  simp only [faL, kk_eq, gs_num, ps]
theorem faL_k' (T : CT) (q0 q1 q2 : ℕ) : (faL T q0 q1 q2).k' = T.K - gs T.M q0 q1 q2 true true false * 2 ^ 30 := by
  simp only [faL, kk_eq, gs_num, ps]

theorem in_lists {f a b c : ℕ} (m : f ∈ F) (h0 : c0 f = a) (h1 : c1 f = b) (h2 : c2 f = c) :
    faS D a b c ∈ F.map (fS D) ∧ faL D a b c ∈ F.flatMap (fL D) ∧ faL D b c a ∈ F.flatMap (fL D) ∧ faL D c a b ∈ F.flatMap (fL D) := by
  subst h0 h1 h2
  exact ⟨List.mem_map_of_mem m, List.mem_flatMap_of_mem m List.mem_cons_self, List.mem_flatMap_of_mem m (List.mem_cons_of_mem _ List.mem_cons_self),
    List.mem_flatMap_of_mem m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- One face of the hull in the list of the short faces or in the list of the faces with a long side. -/
theorem face_case (hs : symm D.M D.A (256 * n) = true) (hn : n ≤ 256) (hF : Full D Q F) (hQ : ∀ q ∈ Q, q < 16 * n) (q : ι → ℕ) (l : ι → Bool) (x y z : ι)
    (hx : q x ∈ Q) (hy : q y ∈ Q) (hz : q z ∈ Q) (hu : use D.A (q x) (q y) (q z) = true) (hl : ¬ (l x = true ∧ l y = true ∧ l z = true)) :
    ∃ a b c, (({a, b, c} : Set ι) = {x, y, z}) ∧ gs D.M (q a) (q b) (q c) (l a) (l b) (l c) = gs D.M (q x) (q y) (q z) (l x) (l y) (l z) ∧
      ((l a = false ∧ l b = false ∧ l c = false ∧ faS D (q a) (q b) (q c) ∈ F.map (fS D)) ∨
       (l a = true ∧ l c = false ∧ faL D (q a) (q b) (q c) ∈ F.flatMap (fL D))) := by
  obtain ⟨a, b, c, e, g, m, qa, qb, qc⟩ := face_order hs hF hQ q l x y z hx hy hz hu
  have e' : ¬ (l a = true ∧ l b = true ∧ l c = true) := by
    rintro ⟨h1, h2, h3⟩
    have all : ∀ i ∈ ({x, y, z} : Set ι), l i = true := by rw [← e]; rintro i (rfl | rfl | rfl) <;> assumption
    exact hl ⟨all x (by simp), all y (by simp), all z (by simp)⟩
  have ka := hQ _ qa; have kb := hQ _ qb
  obtain ⟨c0e, c1e, c2e⟩ := code_c (q2 := q c) (show q a < 4096 by omega) (show q b < 4096 by omega)
  obtain ⟨mS, m0, m1, m2⟩ := in_lists (D := D) m c0e c1e c2e
  have r1 := gs_rot D.M (q a) (q b) (q c) (l a) (l b) (l c)
  have r2 := gs_rot D.M (q b) (q c) (q a) (l b) (l c) (l a)
  have p1 : ({b, c, a} : Set ι) = {x, y, z} := by rw [← e]; grind
  have p2 : ({c, a, b} : Set ι) = {x, y, z} := by rw [← e]; grind
  cases la : l a <;> cases lb : l b <;> cases lc : l c
  · exact ⟨a, b, c, e, g, .inl ⟨la, lb, lc, mS⟩⟩
  · exact ⟨c, a, b, p2, (r2.trans r1).trans g, .inr ⟨lc, lb, m2⟩⟩
  · exact ⟨b, c, a, p1, r1.trans g, .inr ⟨lb, la, m1⟩⟩
  · exact ⟨b, c, a, p1, r1.trans g, .inr ⟨lb, la, m1⟩⟩
  · exact ⟨a, b, c, e, g, .inr ⟨la, lc, m0⟩⟩
  · exact ⟨c, a, b, p2, (r2.trans r1).trans g, .inr ⟨lc, lb, m2⟩⟩
  · exact ⟨a, b, c, e, g, .inr ⟨la, lc, m0⟩⟩
  · exact absurd ⟨la, lb, lc⟩ e'

/-! ### Corners of the hull -/
/-- number of the corner at `x`; `y`, `z` follow in the orientation -/
def qc (T : Atlas) (Lb : ℕ → ℕ) (x y z : Label) : ℕ := dc T x + 4 * dc T (T.turn z y) + 16 * lb T Lb x
theorem adr_win {T : Atlas} {Lb : ℕ → ℕ} (small : ∀ x, dc T x < 4) {x y z : Label} (e : T.turn x y = z) :
    adr (qc T Lb y z x) (qc T Lb x y z) (qc T Lb z x y) = win T y x + 256 * lb T Lb y := by
  have a := small x; have b := small z; have c := small (T.turn z y); have d := small (T.turn y x); have g := small y
  have g' := small (T.turn x z)
  rw [adr_eq, win, e]; unfold qc; omega

end T21.Cls
