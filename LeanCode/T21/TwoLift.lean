import T21.TwoFour
import T21.TwoPackSound

/-! Soundness of the polynomials over a carrier in `TwoFour.lean`, for a relation between the elements of the carrier and
real functions. -/
noncomputable section
namespace T21.Two

variable {α ι : Type}

/-- `R a F` says that `a` represents the function `F`; `ρ` is the variable of the basic polynomials. -/
structure Sem (o : Ops α) (R : α → (ι → ℝ) → Prop) (ρ : ι → ℝ) : Prop where
  add : ∀ {a b F G}, R a F → R b G → R (o.add a b) fun i => F i + G i
  mul : ∀ {a b F G}, R a F → R b G → R (o.mul a b) fun i => F i * G i
  smul : ∀ (c : ℤ) {a F}, R a F → R (o.smul c a) fun i => c * F i
  of : ∀ p, R (o.of p) fun i => ev p (ρ i)
  congr : ∀ {a F G}, R a F → (∀ i, F i = G i) → R a G

theorem sem_pk (X : ℤ) : Sem (pk X) (Rel X) id where
  add := Rel.add
  mul := Rel.mul
  smul c _ _ h := Rel.smul c h
  of := Rel.of X
  congr := Rel.congr

/-- The relation for polynomials over the carrier. -/
def RL (R : α → (ι → ℝ) → Prop) : List α → (ι × ℝ → ℝ) → Prop
  | [], G => ∀ i, G i = 0
  | a :: l, G => ∃ F G', R a F ∧ RL R l G' ∧ ∀ i x, G (i, x) = F i + x * G' (i, x)

variable {o : Ops α} {R : α → (ι → ℝ) → Prop} {ρ : ι → ℝ}

theorem RL.congr {l : List α} {F G : ι × ℝ → ℝ} (h : RL R l F) (e : ∀ i, F i = G i) : RL R l G := by
  cases l with
  | nil => exact fun i => (e i).symm.trans (h i)
  | cons a l =>
    obtain ⟨F1, G1, h1, h2, h3⟩ := h
    exact ⟨F1, G1, h1, h2, fun i x => (e _).symm.trans (h3 i x)⟩

theorem RL.add (h : Sem o R ρ) {p q : List α} {F G : ι × ℝ → ℝ} (hp : RL R p F) (hq : RL R q G) :
    RL R (addF o p q) fun i => F i + G i := by
  induction p generalizing q F G with
  | nil => exact hq.congr fun i => by rw [hp i, zero_add]
  | cons a p ih =>
    cases q with
    | nil => exact RL.congr (l := a :: p) hp fun i => by rw [hq i, add_zero]
    | cons b q =>
      obtain ⟨F1, G1, h1, h2, h3⟩ := hp
      obtain ⟨F2, G2, k1, k2, k3⟩ := hq
      exact ⟨_, _, h.add h1 k1, ih h2 k2, fun i x => by simp only [h3, k3]; ring⟩

theorem RL.map {f : α → α} {φ : (ι → ℝ)} (hf : ∀ {a F}, R a F → R (f a) fun i => φ i * F i) {p : List α} {F : ι × ℝ → ℝ}
    (hp : RL R p F) : RL R (p.map f) fun i => φ i.1 * F i := by
  induction p generalizing F with
  | nil => exact fun i => by simp [hp i]
  | cons a p ih =>
    obtain ⟨F1, G1, h1, h2, h3⟩ := hp
    exact ⟨_, _, hf h1, ih h2, fun i x => by simp only [h3]; ring⟩

theorem RL.shift (h : Sem o R ρ) {p : List α} {F : ι × ℝ → ℝ} (hp : RL R p F) :
    RL R (o.of [] :: p) fun i => i.2 * F i :=
  ⟨_, _, h.of [], hp, fun i x => by simp⟩

theorem RL.mul (h : Sem o R ρ) {p q : List α} {F G : ι × ℝ → ℝ} (hp : RL R p F) (hq : RL R q G) :
    RL R (mulL o p q) fun i => F i * G i := by
  induction p generalizing F with
  | nil => exact fun i => by simp [hp i]
  | cons a p ih =>
    obtain ⟨F1, G1, h1, h2, h3⟩ := hp
    exact ((hq.map (φ := F1) fun k => h.mul h1 k).add h ((ih h2).shift h)).congr fun ⟨i, x⟩ => by
      simp only [h3]; ring

theorem sem_up (h : Sem o R ρ) : Sem (up o) (RL R) fun i => ρ i.1 where
  add := RL.add h
  mul := RL.mul h
  smul c _ _ hp := hp.map (φ := fun _ => (c : ℝ)) fun k => h.smul c k
  of p := ⟨_, fun _ => 0, h.of p, fun _ => rfl, fun i x => by simp⟩
  congr := RL.congr

theorem RL.const {a : α} {F : ι → ℝ} (h : R a F) : RL R [a] fun i => F i.1 :=
  ⟨_, fun _ => 0, h, fun _ => rfl, fun i x => by simp⟩

theorem RL.weights (h : Sem o R ρ) {c : α} {F : ι → ℝ} (hc : R c F) (w : Poly) :
    RL R (w.map fun k => o.smul k c) fun i => ev w i.2 * F i.1 := by
  induction w with
  | nil => exact fun i => by simp
  | cons k w ih => exact ⟨_, _, h.smul k hc, ih, fun i x => by simp only [ev_cons]; ring⟩

theorem bern_snd (l : List α) (x : ℝ) : ev (bern o l).2 x = (1 + x) ^ l.length := by
  induction l with
  | nil => simp [bern]
  | cons c l ih => simp only [bern, ev_mul, ih, ev_cons, ev_nil, List.length_cons]; push_cast; ring

theorem bern_fst (h : Sem o R ρ) {l : List α} {G : ι × ℝ → ℝ} (hl : RL R l G) :
    ∃ G', RL R (bern o l).1 G' ∧ ∀ i x, 0 ≤ x → (1 + x) * G' (i, x) = (1 + x) ^ l.length * G (i, x / (1 + x)) := by
  induction l generalizing G with
  | nil => exact ⟨fun _ => 0, fun _ => rfl, fun i x _ => by simp [hl (i, x / (1 + x))]⟩
  | cons c l ih =>
    obtain ⟨F1, G1, h1, h2, h3⟩ := hl
    obtain ⟨G2, k1, k2⟩ := ih h2
    refine ⟨_, (RL.weights h h1 (bern o l).2).add h (k1.shift h), fun i x x0 => ?_⟩
    have e : (1 + x) * (x * G2 (i, x)) = x * ((1 + x) ^ l.length * G1 (i, x / (1 + x))) := by rw [← k2 i x x0]; ring
    have p : 1 + x ≠ 0 := by linarith
    simp only [bern_snd, h3, List.length_cons]
    rw [mul_add, e]
    generalize G1 (i, x / (1 + x)) = g
    field_simp
    ring

theorem pos_list {I : ι → Prop} {l : List α} {G : ι × ℝ → ℝ} (hl : RL R l G)
    (p : ∀ a ∈ l, ∀ F, R a F → ∀ i, I i → 0 < F i) (i : ι) (hi : I i) (x : ℝ) (x0 : 0 ≤ x) : 0 ≤ G (i, x) ∧ (l ≠ [] → 0 < G (i, x)) := by
  induction l generalizing G with
  | nil => exact ⟨(hl _).ge, fun h => absurd rfl h⟩
  | cons a l ih =>
    obtain ⟨F1, G1, h1, h2, h3⟩ := hl
    have a1 := p a (by simp) F1 h1 i hi
    have a2 := (ih h2 fun b hb => p b (by simp [hb])).1
    have : 0 < G (i, x) := by rw [h3]; positivity
    exact ⟨this.le, fun _ => this⟩

theorem pos_bern (h : Sem o R ρ) {I : ι → Prop} {l : List α} {G : ι × ℝ → ℝ} (hl : RL R l G) (ne : (bern o l).1 ≠ [])
    (p : ∀ a ∈ (bern o l).1, ∀ F, R a F → ∀ i, I i → 0 < F i) (i : ι) (hi : I i) (x : ℝ) (x0 : 0 ≤ x) (x1 : x < 1) :
    0 < G (i, x) := by
  obtain ⟨G', k1, k2⟩ := bern_fst h hl
  have y0 : 0 ≤ x / (1 - x) := div_nonneg x0 (by linarith)
  have a := (pos_list k1 p i hi _ y0).2 ne
  have b := k2 i _ y0
  have z : 1 - x ≠ 0 := by linarith
  have e : x / (1 - x) / (1 + x / (1 - x)) = x := by field_simp; ring
  rw [e] at b
  have c : 0 < (1 + x / (1 - x)) ^ l.length * G (i, x) := by rw [← b]; positivity
  exact pos_of_mul_pos_right c (by positivity)

theorem posGrid_sound {X H : ℤ} (hX : X = 2 * H) {n : ℕ} {d c : ℤ} (hd : 0 < d) {cuts : List ℤ} {l : List (List PK)}
    (h : posGrid X H n d c cuts l = true) {G : (ℝ × ℝ) × ℝ → ℝ} (hl : RL (RL (Rel X)) l G) {r x y : ℝ}
    (h0 : (c : ℝ) ≤ d * r) (h1 : d * r ≤ last c cuts) (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1) :
    0 < G ((r, y), x) := by
  have s1 := sem_pk X
  have s2 := sem_up s1
  have row : ∀ q, posRow X H n d c cuts q = true → ∀ F, RL (Rel X) q F → ∀ i : ℝ × ℝ,
      (((c : ℝ) ≤ d * i.1 ∧ d * i.1 ≤ last c cuts) ∧ 0 ≤ i.2 ∧ i.2 < 1) → 0 < F i := by
    intro q hq F hF ⟨s, z⟩ ⟨hs, z0, z1⟩
    unfold posRow at hq
    split at hq
    · exact absurd hq (by simp)
    · rename_i e
      refine pos_bern s1 (I := fun s => (c : ℝ) ≤ d * s ∧ d * s ≤ last c cuts) hF (by rw [e]; simp) (fun a ha F' hF' i hi => ?_) s hs z z0 z1
      rw [e] at ha
      exact hF'.posOn hX hd (List.all_eq_true.mp hq a ha) hi.1 hi.2
  unfold posGrid at h
  split at h
  · exact absurd h (by simp)
  · rename_i e
    refine pos_bern s2 (I := fun i : ℝ × ℝ => ((c : ℝ) ≤ d * i.1 ∧ d * i.1 ≤ last c cuts) ∧ 0 ≤ i.2 ∧ i.2 < 1) hl
      (by rw [e]; simp) (fun a ha F' hF' i hi => ?_) (r, y) ⟨⟨h0, h1⟩, y0, y1⟩ x x0 x1
    rw [e] at ha
    exact row a (List.all_eq_true.mp h a ha) F' hF' i hi

end T21.Two
