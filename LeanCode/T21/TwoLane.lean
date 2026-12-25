import T21.TwoPlane
import T21.TwoTableMain

/-! Soundness of `boxesOK`: the sums over all rows are computed in the lanes of one number. -/
noncomputable section
namespace T21.Two
open Finset

/-! ### Lanes -/

theorem getD_add (p q : Poly) (i : ℕ) : (add p q).getD i 0 = p.getD i 0 + q.getD i 0 := by
  induction p generalizing q i with
  | nil => simp [add]
  | cons a p ih => cases q with
    | nil => simp [add]
    | cons b q => cases i with
      | zero => simp [add]
      | succ i => simpa [add] using ih q i

theorem getD_smul (c : ℤ) (p : Poly) (i : ℕ) : (smul c p).getD i 0 = c * p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [smul]
  | cons a p ih => cases i with
    | zero => simp [smul]
    | succ i => simpa [smul] using ih i

theorem getD_zeros (k : ℕ) (p : Poly) (i : ℕ) : (zeros k p).getD i 0 = if i < k then 0 else p.getD (i - k) 0 := by
  induction k generalizing i with
  | zero => simp [zeros]
  | succ k ih => cases i with
    | zero => simp [zeros]
    | succ i => simp only [zeros, List.getD_cons_succ, ih]; simp

theorem len_zeros (k : ℕ) (p : Poly) : (zeros k p).length = k + p.length := by
  induction k with
  | zero => simp [zeros]
  | succ k ih => simp only [zeros, List.length_cons, ih]; omega

theorem hor_zeros (X : ℤ) (k : ℕ) (p : Poly) : horI X (zeros k p) = X ^ k * horI X p := by
  induction k with
  | zero => simp [zeros]
  | succ k ih => simp only [zeros, horI, ih, zero_add]; ring

theorem nrm_zeros (k : ℕ) (p : Poly) : nrm (zeros k p) = nrm p := by
  induction k with
  | zero => simp [zeros]
  | succ k ih => simp [zeros, nrm, ih]

theorem ev_zeros (k : ℕ) (p : Poly) (x : ℝ) : ev (zeros k p) x = x ^ k * ev p x := by
  induction k with
  | zero => simp [zeros]
  | succ k ih => simp only [zeros, ev_cons, ih]; push_cast; ring

/-- The value at `t` of the polynomial in the lanes `n ρ, …, n ρ + n - 1`. -/
def lane (n ρ : ℕ) (t : ℝ) (p : Poly) : ℝ := ∑ j ∈ range n, t ^ j * (p.getD (n * ρ + j) 0 : ℝ)

theorem lane_add (n ρ : ℕ) (t : ℝ) (p q : Poly) : lane n ρ t (add p q) = lane n ρ t p + lane n ρ t q := by
  simp only [lane, getD_add, Int.cast_add, mul_add, sum_add_distrib]

theorem lane_smul (n ρ : ℕ) (t : ℝ) (c : ℤ) (p : Poly) : lane n ρ t (smul c p) = c * lane n ρ t p := by
  simp only [lane, getD_smul, Int.cast_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem lane_zeros_lt {n k ρ : ℕ} (h : ρ < k) (t : ℝ) (p : Poly) : lane n ρ t (zeros (n * k) p) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have : n * ρ + j < n * k := by
    have := mem_range.mp hj
    calc n * ρ + j < n * ρ + n := by omega
      _ = n * (ρ + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  rw [getD_zeros, if_pos this]; simp

theorem lane_zeros_add (n k ρ : ℕ) (t : ℝ) (p : Poly) : lane n (ρ + k) t (zeros (n * k) p) = lane n ρ t p := by
  refine sum_congr rfl fun j _ => ?_
  have e : n * (ρ + k) + j = n * k + (n * ρ + j) := by ring
  rw [getD_zeros, e, if_neg (by omega), Nat.add_sub_cancel_left]

theorem lane_long {n ρ : ℕ} (t : ℝ) {p : Poly} (h : p.length ≤ n * ρ) : lane n ρ t p = 0 := by
  refine sum_eq_zero fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

theorem lane_zero {n : ℕ} (t : ℝ) {p : Poly} (h : p.length ≤ n) : lane n 0 t p = ev p t := by
  rw [ev_sum p n h]; simp [lane]

/-- `a` is a packed polynomial with at most `N` coefficients. -/
def LP (X : ℤ) (N : ℕ) (a : PK) : Prop := ∃ p : Poly, horI X p = a.v ∧ nrm p ≤ a.b ∧ p.length ≤ N

/-- The same with the value `v` at `t` in the group `ρ` of lanes. -/
def LR (X : ℤ) (n T ρ : ℕ) (t : ℝ) (a : PK) (v : ℝ) : Prop :=
  ∃ p : Poly, horI X p = a.v ∧ nrm p ≤ a.b ∧ p.length ≤ n * T ∧ lane n ρ t p = v

section
variable {X : ℤ} {n T ρ : ℕ} {t : ℝ} {a b : PK} {u v : ℝ}

theorem LR.lp (h : LR X n T ρ t a v) : LP X (n * T) a := by
  obtain ⟨p, h1, h2, h3, -⟩ := h; exact ⟨p, h1, h2, h3⟩

theorem LR.add (h : LR X n T ρ t a u) (g : LR X n T ρ t b v) : LR X n T ρ t ((pk X).add a b) (u + v) := by
  obtain ⟨p, p1, p2, p3, p4⟩ := h
  obtain ⟨q, q1, q2, q3, q4⟩ := g
  exact ⟨Two.add p q, by rw [horI_add, p1, q1]; rfl, (nrm_add p q).trans (Nat.add_le_add p2 q2),
    by rw [len_add]; exact max_le p3 q3, by rw [lane_add, p4, q4]⟩

theorem LR.smul (c : ℤ) (h : LR X n T ρ t a u) : LR X n T ρ t ((pk X).smul c a) (c * u) := by
  obtain ⟨p, p1, p2, p3, p4⟩ := h
  exact ⟨Two.smul c p, by rw [horI_smul, p1]; rfl, by rw [nrm_smul]; exact Nat.mul_le_mul_left _ p2,
    by rwa [len_smul], by rw [lane_smul, p4]⟩

theorem LR.nil : LR X n T ρ t ⟨0, 0⟩ 0 := ⟨[], rfl, le_rfl, Nat.zero_le _, by simp [lane]⟩

theorem LR.congr (h : LR X n T ρ t a u) (e : u = v) : LR X n T ρ t a v := e ▸ h

theorem LR.shift (k : ℕ) (h : LR X n T ρ t a u) : LR X n (T + k) (ρ + k) t (shf (X ^ (n * k)) a) u := by
  obtain ⟨p, p1, p2, p3, p4⟩ := h
  exact ⟨zeros (n * k) p, by rw [hor_zeros, p1]; rfl, by rwa [nrm_zeros],
    by rw [len_zeros, Nat.mul_add]; omega, by rw [lane_zeros_add, p4]⟩

theorem LP.shift {N k : ℕ} (h : LP X N a) : LP X (k + N) (shf (X ^ k) a) := by
  obtain ⟨p, p1, p2, p3⟩ := h
  exact ⟨zeros k p, by rw [hor_zeros, p1]; rfl, by rwa [nrm_zeros], by rw [len_zeros]; omega⟩

theorem LP.shift_lt {k : ℕ} (h : LP X (n * T) a) (hk : ρ < k) : LR X n (T + k) ρ t (shf (X ^ (n * k)) a) 0 := by
  obtain ⟨p, p1, p2, p3⟩ := h.shift (k := n * k)
  obtain ⟨q, q1, q2, q3⟩ := h
  exact ⟨zeros (n * k) q, by rw [hor_zeros, q1]; rfl, by rwa [nrm_zeros],
    by rw [len_zeros, Nat.mul_add]; omega, lane_zeros_lt hk t q⟩

theorem LP.mono {N M : ℕ} (h : LP X N a) (k : N ≤ M) : LP X M a := by
  obtain ⟨p, p1, p2, p3⟩ := h; exact ⟨p, p1, p2, p3.trans k⟩

theorem LR.mono {T' : ℕ} (h : LR X n T ρ t a v) (k : T ≤ T') : LR X n T' ρ t a v := by
  obtain ⟨p, p1, p2, p3, p4⟩ := h; exact ⟨p, p1, p2, p3.trans (Nat.mul_le_mul_left _ k), p4⟩

end

/-! ### The weights of the rows -/

/-- `p A^i D^(m-i)` for `i = 0, …, m`. -/
def wts (A D : ℝ) : ℕ → ℝ → List ℝ
  | 0, p => [p]
  | m + 1, p => p * D ^ (m + 1) :: wts A D m (p * A)

theorem wts_length (A D : ℝ) (m : ℕ) (p : ℝ) : (wts A D m p).length = m + 1 := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp [wts, ih]

/-- With the number of coefficients. -/
def Rd (X : ℤ) (k : ℕ) (a : PK) (F : ℝ → ℝ) : Prop :=
  ∃ p : Poly, horI X p = a.v ∧ nrm p ≤ a.b ∧ p.length ≤ k + 1 ∧ ∀ x, ev p x = F x

theorem Rd.mul {X : ℤ} {k l : ℕ} {a b : PK} {F G : ℝ → ℝ} (h : Rd X k a F) (g : Rd X l b G) :
    Rd X (k + l) ((pk X).mul a b) fun x => F x * G x := by
  obtain ⟨p, p1, p2, p3, p4⟩ := h
  obtain ⟨q, q1, q2, q3, q4⟩ := g
  refine ⟨Two.mul p q, by rw [horI_mul, p1, q1]; rfl, (nrm_mul p q).trans (Nat.mul_le_mul p2 q2), ?_,
    fun x => by rw [ev_mul, p4, q4]⟩
  by_cases hp : p = []
  · subst hp; simp [Two.mul]
  by_cases hq : q = []
  · subst hq
    have z : ∀ p : Poly, (Two.mul p []).length ≤ p.length := fun p => by
      induction p with
      | nil => simp [Two.mul]
      | cons a p ih => rw [Two.mul, len_add]; simp [Two.smul]; exact ih
    exact (z p).trans (by omega)
  · have := len_mul p q hp hq; omega

theorem Rd.lr {X : ℤ} {k n : ℕ} {a : PK} {F : ℝ → ℝ} (h : Rd X k a F) (hk : k + 1 ≤ n) (t : ℝ) :
    LR X n 1 0 t a (F t) := by
  obtain ⟨p, p1, p2, p3, p4⟩ := h
  exact ⟨p, p1, p2, by omega, by rw [lane_zero t (by omega), p4]⟩

theorem powD_sound {X : ℤ} {D : PK} {F : ℝ → ℝ} (h : Rd X 1 D F) (m : ℕ) :
    ∃ q, Rd X m q (fun x => F x ^ m) ∧ powD X D m = q :: (match m with | 0 => [] | k + 1 => powD X D k) := by
  induction m with
  | zero => exact ⟨_, ⟨[1], rfl, le_rfl, by simp, by simp⟩, rfl⟩
  | succ m ih =>
    obtain ⟨q, q1, q2⟩ := ih
    refine ⟨(pk X).mul D q, ?_, ?_⟩
    · obtain ⟨p, p1, p2, p3, p4⟩ := h.mul q1
      exact ⟨p, p1, p2, by omega, fun x => by rw [p4]; ring⟩
    · show _ = (pk X).mul D q :: powD X D m
      rw [powD, q2]

theorem rowW_sound {X : ℤ} {A D : PK} {F G : ℝ → ℝ} (hA : Rd X 1 A F) (hD : Rd X 1 D G) {n : ℕ} (t : ℝ)
    (m k : ℕ) (hk : k + m + 1 ≤ n) {p : PK} {P : ℝ → ℝ} (hp : Rd X k p P) :
    List.Forall₂ (LR X n 1 0 t) (rowW X A (powD X D m) p) (wts (F t) (G t) m (P t)) := by
  induction m generalizing k p P with
  | zero =>
    obtain ⟨q, q1, q2⟩ := powD_sound hD 0
    rw [q2]
    refine .cons (((hp.mul q1).lr (by omega) t).congr (by simp)) .nil
  | succ m ih =>
    obtain ⟨q, q1, q2⟩ := powD_sound hD (m + 1)
    rw [q2]
    refine .cons ((hp.mul q1).lr (by omega) t) ?_
    exact ih (k + 1) (by omega) (hp.mul hA)

theorem rowW_length {X : ℤ} {A : PK} (ds : List PK) (p : PK) : (rowW X A ds p).length = ds.length := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih => simp [rowW, ih]

/-! ### All rows -/

section
variable {X : ℤ} {n T ρ : ℕ} {t : ℝ}

theorem forall_lp {ws : List PK} {vs : List ℝ} (h : List.Forall₂ (LR X n T ρ t) ws vs) : ∀ w ∈ ws, LP X (n * T) w := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h.lp
    · exact ih w hw

theorem zip_lp {ws ss : List PK} (hw : ∀ w ∈ ws, LP X n w) (hs : ∀ s ∈ ss, LP X (n * T) s) :
    ∀ w ∈ zipShift X (X ^ n) ws ss, LP X (n * (T + 1)) w := by
  induction ws generalizing ss with
  | nil => cases ss <;> simp [zipShift]
  | cons w ws ih =>
    cases ss with
    | nil => simpa only [zipShift] using fun w' h => (hw w' h).mono (by rw [Nat.mul_add]; omega)
    | cons s ss =>
      intro w' h
      rcases List.mem_cons.mp (by simpa only [zipShift] using h) with rfl | h
      · obtain ⟨p, p1, p2, p3⟩ := hw w (by simp)
        obtain ⟨q, q1, q2, q3⟩ := (hs s (by simp)).shift (k := n)
        exact ⟨add p q, by rw [horI_add, p1, q1]; rfl, (nrm_add p q).trans (Nat.add_le_add p2 q2),
          by rw [len_add, Nat.mul_add]; omega⟩
      · exact ih (fun w h => hw w (by simp [h])) (fun s h => hs s (by simp [h])) w' h

theorem zip_zero {ws ss : List PK} {vs : List ℝ} (hw : List.Forall₂ (LR X n 1 0 t) ws vs)
    (hs : ∀ s ∈ ss, LP X (n * T) s) : List.Forall₂ (LR X n (T + 1) 0 t) (zipShift X (X ^ n) ws ss) vs := by
  induction hw generalizing ss with
  | nil => cases ss <;> simp [zipShift]
  | @cons w v ws vs h h' ih =>
    cases ss with
    | nil => exact .cons (h.mono (by omega)) (by simpa [zipShift] using ih (ss := []) (by simp))
    | cons s ss =>
      refine .cons ?_ (ih fun s h => hs s (by simp [h]))
      have := (h.mono (T' := T + 1) (by omega)).add ((hs s (by simp)).shift_lt (t := t) (k := 1) (ρ := 0) (by omega))
      rw [mul_one] at this
      exact this.congr (by ring)

theorem zip_succ {ws ss : List PK} {vs : List ℝ} (hw : ∀ w ∈ ws, LP X n w) (hl : ws.length = ss.length)
    (hs : List.Forall₂ (LR X n T ρ t) ss vs) :
    List.Forall₂ (LR X n (T + 1) (ρ + 1) t) (zipShift X (X ^ n) ws ss) vs := by
  induction hs generalizing ws with
  | nil => rw [List.length_nil, List.length_eq_zero_iff] at hl; subst hl; exact .nil
  | @cons s v ss vs h h' ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      refine .cons ?_ (ih (fun w h => hw w (by simp [h])) (by simpa using hl))
      obtain ⟨p, p1, p2, p3⟩ := hw w (by simp)
      have a : LR X n (T + 1) (ρ + 1) t w 0 :=
        ⟨p, p1, p2, p3.trans (by rw [Nat.mul_add]; omega), lane_long t (p3.trans (by rw [Nat.mul_add]; omega))⟩
      have b := h.shift 1
      rw [mul_one] at b
      exact (a.add b).congr (by ring)

/-- Weights of a row and a polynomial in `r`. -/
theorem dotP_sound {W : List PK} {A D r : ℝ} (hA : A = D * r) (q : Poly) {m : ℕ} {p : ℝ}
    (hW : List.Forall₂ (LR X n T ρ t) W (wts A D m p)) (hq : q.length ≤ m + 1) :
    LR X n T ρ t (dotP X q W) (p * D ^ m * ev q r) := by
  induction q generalizing m p W with
  | nil => exact LR.nil.congr (by simp)
  | cons c q ih =>
    cases m with
    | zero =>
      have : q = [] := by simpa using hq
      subst this
      cases hW with
      | cons h h' => cases h'; exact ((h.smul c).add LR.nil).congr (by simp; ring)
    | succ m =>
      cases hW with
      | cons h h' => exact ((h.smul c).add (ih h' (by simpa using hq))).congr (by rw [ev_cons, hA]; ring)

end

end T21.Two
