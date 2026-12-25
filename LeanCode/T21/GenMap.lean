import T21.GenTopo

/-! # Partial triangulations: the map part of a state

A state of the search is a partial third-vertex map `τ` on the labels `1..n` (`0` means unknown) and its boundary, the
list `Bd` of the uncovered darts whose reverse is covered. `Map T V Bd φ` says that the state is a part of the
triangulation `T` under the labelling `φ`. -/

noncomputable section
open Finset
open scoped Classical
namespace T21.Gen
open Hull27 Hull27.Atlas

/-! ## Cyclic lists -/

/-- The pairs of neighbours in `a :: l ++ [z]`. -/
def steps : ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | a, [], z => [(a, z)]
  | a, b :: l, z => (a, b) :: steps b l z
def ring : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => steps a l a

theorem steps_append (l m : List ℕ) (a c z : ℕ) : steps a (l ++ c :: m) z = steps a l c ++ steps c m z := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [steps, ih]
theorem steps_fst (l : List ℕ) (a z : ℕ) : (steps a l z).map Prod.fst = a :: l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [steps, ih]
theorem steps_snd (l : List ℕ) (a z : ℕ) : (steps a l z).map Prod.snd = l ++ [z] := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [steps, ih]
theorem ring_fst (H : List ℕ) : (ring H).map Prod.fst = H := by cases H <;> simp [ring, steps_fst]
theorem ring_snd {H : List ℕ} {p : ℕ × ℕ} (h : p ∈ ring H) : p.2 ∈ H := by
  cases H with
  | nil => simp [ring] at h
  | cons a l =>
    have := List.mem_map_of_mem (f := Prod.snd) h
    simp only [ring, steps_snd, List.mem_append, List.mem_singleton] at this
    simpa [or_comm] using this
theorem ring_fst_mem {H : List ℕ} {p : ℕ × ℕ} (h : p ∈ ring H) : p.1 ∈ H := by
  rw [← ring_fst H]; exact List.mem_map_of_mem h
theorem ring_rot (l m : List ℕ) : (ring (l ++ m)).Perm (ring (m ++ l)) := by
  cases l with
  | nil => simp
  | cons a l =>
    cases m with
    | nil => simp
    | cons c m =>
      simp only [List.cons_append, ring, steps_append]
      exact List.perm_append_comm
/-- In a list without repetition every entry has one successor. -/
theorem steps_unique {l : List ℕ} {a z x y y' : ℕ} (nd : (a :: l).Nodup) (h : (x, y) ∈ steps a l z)
    (h' : (x, y') ∈ steps a l z) : y = y' := by
  have := List.inj_on_of_nodup_map (f := Prod.fst) (by rw [steps_fst]; exact nd) h h' rfl
  exact congrArg Prod.snd this

/-! ## The map -/

structure View where
  n : ℕ
  τ : ℕ → ℕ → ℕ
  lab : ℕ → ℕ
  kn : ℕ → ℕ
  rm : ℕ → ℕ
  q : ℕ → ℕ
  mark : ℕ → ℕ
  occ : ℕ → ℕ

def View.id (V : View) (x : ℕ) : Prop := 1 ≤ x ∧ x ≤ V.n

structure Map (T : Atlas) (V : View) (Bd : List (ℕ × ℕ)) (φ : ℕ → Label) : Prop where
  inj : ∀ x y, V.id x → V.id y → φ x = φ y → x = y
  dom : ∀ x y, V.τ x y ≠ 0 → V.id x ∧ V.id y ∧ V.id (V.τ x y)
  edge : ∀ x y, V.τ x y ≠ 0 → T.edge (φ x) (φ y) ∧ T.turn (φ x) (φ y) = φ (V.τ x y)
  rot : ∀ x y, V.τ x y ≠ 0 → V.τ y (V.τ x y) = x
  join : ∀ q : ℕ → ℕ → ℝ, (∀ x y, V.τ x y ≠ 0 → q x y = q y (V.τ x y)) →
    (∀ x y, V.τ x y ≠ 0 → V.τ y x ≠ 0 → q x y = q y x) →
    ∀ x y x' y', V.τ x y ≠ 0 → V.τ x' y' ≠ 0 → q x y = q x' y'
  nodup : Bd.Nodup
  bd : ∀ x y, (x, y) ∈ Bd ↔ V.τ x y = 0 ∧ V.τ y x ≠ 0

variable {T : Atlas} {V : View} {Bd Bd' : List (ℕ × ℕ)} {φ : ℕ → Label} {a b c x y : ℕ} {H : List ℕ}

/-- The covered darts in the triangulation. -/
def Kd (V : View) (φ : ℕ → Label) (u v : Label) : Prop := ∃ x y, V.τ x y ≠ 0 ∧ φ x = u ∧ φ y = v

theorem Map.perm (R : Map T V Bd φ) (p : Bd.Perm Bd') : Map T V Bd' φ :=
  { R with nodup := p.nodup_iff.mp R.nodup, bd := fun x y => p.mem_iff.symm.trans (R.bd x y) }

theorem Map.kd (R : Map T V Bd φ) (hx : V.id x) (hy : V.id y) : Kd V φ (φ x) (φ y) ↔ V.τ x y ≠ 0 := by
  refine ⟨fun ⟨x', y', h, e, f⟩ => ?_, fun h => ⟨x, y, h, rfl, rfl⟩⟩
  obtain ⟨i, j, _⟩ := R.dom _ _ h
  rw [← R.inj _ _ i hx e, ← R.inj _ _ j hy f]; exact h

theorem Map.cov (R : Map T V Bd φ) : Cov T (Kd V φ) where
  edge := by rintro _ _ ⟨x, y, h, rfl, rfl⟩; exact (R.edge _ _ h).1
  turn := by
    rintro _ _ ⟨x, y, h, rfl, rfl⟩
    refine ⟨y, V.τ x y, ?_, rfl, (R.edge _ _ h).2.symm⟩
    rw [R.rot _ _ h]
    exact Nat.one_le_iff_ne_zero.mp (R.dom _ _ h).1.1
  join := by
    rintro q h1 h2 _ _ _ _ ⟨x, y, h, rfl, rfl⟩ ⟨x', y', h', rfl, rfl⟩
    refine R.join (fun x y => q (φ x) (φ y)) (fun x y h => ?_) (fun x y h h' => h2 _ _ ⟨x, y, h, rfl, rfl⟩ ⟨y, x, h', rfl, rfl⟩)
      x y x' y' h h'
    show q _ _ = _
    rw [h1 _ _ ⟨x, y, h, rfl, rfl⟩, (R.edge _ _ h).2]

/-- The route of a hole. -/
def route (φ : ℕ → Label) (H : List ℕ) : Route := (ring H).map fun p => (φ p.1, φ p.2)

theorem flux_steps (φ : ℕ → Label) (l : List ℕ) (a z : ℕ) (i : Label) :
    flux ((steps a l z).map fun p => (φ p.1, φ p.2)) i = hit (φ a) i - hit (φ z) i := by
  induction l generalizing a with
  | nil => simp [steps, flux]
  | cons b l ih =>
    have := ih b
    simp only [flux, steps, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; ring
theorem flux_route (φ : ℕ → Label) (H : List ℕ) (i : Label) : flux (route φ H) i = 0 := by
  cases H with
  | nil => simp [route, ring, flux]
  | cons a l => rw [route, ring, flux_steps, sub_self]

theorem Map.bd_id (R : Map T V Bd φ) (h : (x, y) ∈ Bd) : V.id x ∧ V.id y := by
  obtain ⟨i, j, _⟩ := R.dom _ _ ((R.bd _ _).mp h).2; exact ⟨j, i⟩

theorem Map.route_ok (R : Map T V Bd φ) (ht : T.Sphere) (hH : ∀ p ∈ ring H, p ∈ Bd) :
    ∀ e ∈ route φ H, T.edge e.1 e.2 ∧ ¬Kd V φ e.1 e.2 ∧ Kd V φ e.2 e.1 := by
  intro e he
  obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp he
  have hb := hH _ h
  obtain ⟨i, j⟩ := R.bd_id hb
  obtain ⟨h0, h1⟩ := (R.bd _ _).mp hb
  exact ⟨ht.rev (R.edge _ _ h1).1, fun k => (R.kd i j).mp k h0, (R.kd j i).mpr h1⟩

theorem Map.mem_route (R : Map T V Bd φ) (hH : ∀ p ∈ ring H, p ∈ Bd) (hx : V.id x) (hy : V.id y)
    (h : (φ x, φ y) ∈ route φ H) : (x, y) ∈ ring H := by
  obtain ⟨⟨x', y'⟩, h', e⟩ := List.mem_map.mp h
  obtain ⟨i, j⟩ := R.bd_id (hH _ h')
  rw [← R.inj _ _ i hx (congrArg Prod.fst e), ← R.inj _ _ j hy (congrArg Prod.snd e)]; exact h'

/-- The third vertex at a dart of a hole: if it is an old label, it lies on the hole, and known edges are neighbours. -/
theorem Map.third (R : Map T V Bd φ) (ht : T.Sphere) (pure : T.Pure) (hH : ∀ p ∈ ring H, p ∈ Bd) (hab : (a, b) ∈ ring H)
    (hc : V.id c) (cov : ∃ y, V.τ c y ≠ 0) (e : T.turn (φ a) (φ b) = φ c) :
    c ∈ H ∧ (V.τ c b ≠ 0 → (b, c) ∈ ring H) ∧ (V.τ a c ≠ 0 → (c, a) ∈ ring H) := by
  have ok := R.route_ok ht hH
  have fl := flux_route φ H
  have mem : (φ a, φ b) ∈ route φ H := List.mem_map_of_mem (f := fun p : ℕ × ℕ => (φ p.1, φ p.2)) hab
  obtain ⟨ia, ib⟩ := R.bd_id (hH _ hab)
  obtain ⟨y, hy⟩ := cov
  have side := same_side ht pure R.cov ok fl mem
  rw [e] at side
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, h⟩ := same_hole ht pure R.cov ok fl mem ⟨φ y, by rw [e]; exact ⟨c, y, hy, rfl, rfl⟩⟩
    obtain ⟨⟨u, v⟩, h', rfl⟩ := List.mem_map.mp hf
    obtain ⟨iu, iv⟩ := R.bd_id (hH _ h')
    rw [e] at h
    rcases h with h | h
    · rw [← R.inj _ _ iu hc h]; exact ring_fst_mem h'
    · rw [← R.inj _ _ iv hc h]; exact ring_snd h'
  · exact R.mem_route hH ib hc (side.1 ⟨c, b, h, rfl, rfl⟩)
  · exact R.mem_route hH hc ia (side.2 ⟨a, c, h, rfl, rfl⟩)

/-! ## One more face -/

def tri (τ : ℕ → ℕ → ℕ) (a b c : ℕ) : ℕ → ℕ → ℕ := fun x y =>
  if x = a ∧ y = b then c else if x = b ∧ y = c then a else if x = c ∧ y = a then b else τ x y

/-- The two other darts of the face at an uncovered dart are uncovered. -/
theorem Map.free (R : Map T V Bd φ) (pure : T.Pure) (ha : V.id a) (hb : V.id b) (hc : V.id c) (h0 : V.τ a b = 0)
    (eab : T.edge (φ a) (φ b)) (e : T.turn (φ a) (φ b) = φ c) : V.τ b c = 0 ∧ V.τ c a = 0 := by
  obtain ⟨z, q⟩ := pure _ _ eab
  have hz : φ c = z := e.symm.trans q.a.next
  rw [← hz] at q
  have h2 : V.τ c a = 0 := by
    by_contra h
    have : V.τ c a = b := R.inj _ _ (R.dom _ _ h).2.2 hb ((R.edge _ _ h).2.symm.trans q.c.next)
    have r := R.rot _ _ h
    rw [this] at r
    exact Nat.one_le_iff_ne_zero.mp hc.1 (r.symm.trans h0)
  refine ⟨?_, h2⟩
  by_contra h
  have : V.τ b c = a := R.inj _ _ (R.dom _ _ h).2.2 ha ((R.edge _ _ h).2.symm.trans q.b.next)
  have r := R.rot _ _ h
  rw [this] at r
  exact Nat.one_le_iff_ne_zero.mp hb.1 (r.symm.trans h2)

theorem Map.add (R : Map T V Bd φ) (pure : T.Pure) (hc : V.id c) (hab : (a, b) ∈ Bd) (eab : T.edge (φ a) (φ b))
    (e : T.turn (φ a) (φ b) = φ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (nd : Bd'.Nodup)
    (h : ∀ p, p ∈ Bd' ↔ (p ∈ Bd ∧ p ≠ (a, b) ∧ p ≠ (b, c) ∧ p ≠ (c, a)) ∨ (p = (c, b) ∧ (b, c) ∉ Bd) ∨
      (p = (a, c) ∧ (c, a) ∉ Bd)) : Map T { V with τ := tri V.τ a b c } Bd' φ := by
  obtain ⟨ha, hb⟩ := R.bd_id hab
  obtain ⟨h0, h1⟩ := (R.bd _ _).mp hab
  obtain ⟨h2, h3⟩ := R.free pure ha hb hc h0 eab e
  obtain ⟨z, q⟩ := pure _ _ eab
  have hz : φ c = z := e.symm.trans q.a.next
  rw [← hz] at q
  have a0 := Nat.one_le_iff_ne_zero.mp ha.1
  have b0 := Nat.one_le_iff_ne_zero.mp hb.1
  have c0 := Nat.one_le_iff_ne_zero.mp hc.1
  have old : ∀ x y, V.τ x y ≠ 0 → tri V.τ a b c x y = V.τ x y := fun x y k => by
    unfold tri
    rw [if_neg, if_neg, if_neg]
    · rintro ⟨rfl, rfl⟩; exact k h3
    · rintro ⟨rfl, rfl⟩; exact k h2
    · rintro ⟨rfl, rfl⟩; exact k h0
  have t1 : tri V.τ a b c a b = c := by simp [tri]
  have t2 : tri V.τ a b c b c = a := by simp [tri, ab.symm]
  have t3 : tri V.τ a b c c a = b := by simp [tri, ac.symm, bc.symm]
  have cases : ∀ x y, tri V.τ a b c x y ≠ 0 → (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) ∨ V.τ x y ≠ 0 := by
    intro x y h
    unfold tri at h
    split_ifs at h <;> tauto
  refine ⟨R.inj, ?_, ?_, ?_, ?_, nd, ?_⟩
  · intro x y h
    show V.id x ∧ V.id y ∧ V.id (tri V.τ a b c x y)
    rcases cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · rw [t1]; exact ⟨ha, hb, hc⟩
    · rw [t2]; exact ⟨hb, hc, ha⟩
    · rw [t3]; exact ⟨hc, ha, hb⟩
    · rw [old _ _ h']; exact R.dom _ _ h'
  · intro x y h
    show T.edge _ _ ∧ T.turn _ _ = φ (tri V.τ a b c x y)
    rcases cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · rw [t1]; exact ⟨q.a.edge, q.a.next⟩
    · rw [t2]; exact ⟨q.b.edge, q.b.next⟩
    · rw [t3]; exact ⟨q.c.edge, q.c.next⟩
    · rw [old _ _ h']; exact R.edge _ _ h'
  · intro x y h
    show tri V.τ a b c y (tri V.τ a b c x y) = x
    rcases cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · rw [t1, t2]
    · rw [t2, t3]
    · rw [t3, t1]
    · rw [old _ _ h']
      have r := R.rot _ _ h'
      rw [old _ _ (by rw [r]; exact Nat.one_le_iff_ne_zero.mp (R.dom _ _ h').1.1), r]
  · intro q q1 q2
    have nz : ∀ x y, V.τ x y ≠ 0 → tri V.τ a b c x y ≠ 0 := fun x y h => by rw [old _ _ h]; exact h
    have con := R.join q (fun x y h => by have := q1 x y (nz _ _ h); rwa [show ({ V with τ := tri V.τ a b c } : View).τ x y = _ from old _ _ h] at this)
      (fun x y h h' => q2 x y (nz _ _ h) (nz _ _ h'))
    have s1 : q a b = q b c := by have := q1 a b (by show tri _ _ _ _ _ _ ≠ 0; rw [t1]; exact c0); rwa [show ({ V with τ := tri V.τ a b c } : View).τ a b = _ from t1] at this
    have s2 : q b c = q c a := by have := q1 b c (by show tri _ _ _ _ _ _ ≠ 0; rw [t2]; exact a0); rwa [show ({ V with τ := tri V.τ a b c } : View).τ b c = _ from t2] at this
    have s3 : q a b = q b a := q2 a b (by show tri _ _ _ _ _ _ ≠ 0; rw [t1]; exact c0) (nz _ _ h1)
    have all : ∀ x y, tri V.τ a b c x y ≠ 0 → q x y = q b a := by
      intro x y h
      rcases cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
      · exact s3
      · exact s1.symm.trans s3
      · exact (s1.trans s2).symm.trans s3
      · exact con _ _ _ _ h' h1
    exact fun x y x' y' h h' => (all _ _ h).trans (all _ _ h').symm
  · intro x y
    show _ ↔ tri V.τ a b c x y = 0 ∧ tri V.τ a b c y x ≠ 0
    have m1 : (b, c) ∈ Bd ↔ V.τ c b ≠ 0 := by rw [R.bd]; exact and_iff_right h2
    have m2 : (c, a) ∈ Bd ↔ V.τ a c ≠ 0 := by rw [R.bd]; exact and_iff_right h3
    rw [h, m1, m2, R.bd]
    simp only [ne_eq, Prod.mk.injEq, not_not]
    constructor
    · rintro (⟨⟨p, r⟩, n1, n2, n3⟩ | ⟨⟨rfl, rfl⟩, p⟩ | ⟨⟨rfl, rfl⟩, p⟩)
      · refine ⟨?_, by rw [old _ _ r]; exact r⟩
        unfold tri; rw [if_neg n1, if_neg n2, if_neg n3, p]
      · refine ⟨?_, by rw [t2]; exact a0⟩
        unfold tri; rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), p]
      · refine ⟨?_, by rw [t3]; exact b0⟩
        unfold tri; rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), p]
    · rintro ⟨p, r⟩
      have p0 : V.τ x y = 0 := by by_contra k; rw [old _ _ k] at p; exact k p
      have n1 : ¬(x = a ∧ y = b) := by rintro ⟨rfl, rfl⟩; rw [t1] at p; exact c0 p
      have n2 : ¬(x = b ∧ y = c) := by rintro ⟨rfl, rfl⟩; rw [t2] at p; exact a0 p
      have n3 : ¬(x = c ∧ y = a) := by rintro ⟨rfl, rfl⟩; rw [t3] at p; exact b0 p
      rcases cases y x r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
      · exact absurd p0 h1
      · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, p0⟩)
      · exact Or.inr (Or.inr ⟨⟨rfl, rfl⟩, p0⟩)
      · exact Or.inl ⟨⟨p0, h'⟩, n1, n2, n3⟩

end T21.Gen
