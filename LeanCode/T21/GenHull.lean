import T21.GenJoin

/-! # The hull of a minimizer is one of the rows of a list, from the classes

`x` vertices of degree 4 and `y` of degree 7; `12 + y - 2 x` vertices have degree 5 and `9 + x - 2 y` degree 6. -/
noncomputable section
namespace T21.Gen
open Finset T21.Hull27 CaseGeometry T21.Cls

/-- All degrees of the hull are at most 7. -/
def SDeg : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ v, (A.atlas.nbr v).card ≤ 7

/-- The hull is one of the rows of the list. -/
def AllRows (FL : List ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∃ r ∈ FL, IsRow A r

/-- The hull `F` is impossible for a minimizer with all degrees at most 8. -/
def NoHull (F : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 8) → ¬ (Fit A.atlas F ∨ Fit (flip A.atlas) F)

/-- The hull is one of the first `nH` hulls of the list, or its mirror image. -/
def Among (HH nH a b : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b →
  ∃ k < nH, Fit A.atlas (hullAt HH k) ∨ Fit (flip A.atlas) (hullAt HH k)

/-- **A searched class**: the hulls that are left -/
theorem search_among (h07 : Known) {HH nH n5 n6 a b B : ℕ} {n K : ℕ → ℕ} {C : CD} {O : List ℕ} {t : Tr} {D : List Gen.Cls}
    (left : Left HH nH D ⟨B, t⟩ [a, n5, n6, b]) (S : Slack C O n K a b B t) (e1 : n5 = n 1) (e2 : n6 = n 2)
    (val : ∀ E ∈ D, ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b → Valid A.atlas E) :
    Among HH nH a b := fun Y hY A h7 ha hb => by
  subst e1 e2
  exact left _ _ (S.input h07 hY A h7 ha hb) fun E hE => val E hE Y hY A h7 ha hb

/-- **A class that is listed without a table** -/
theorem free_among (h07 : Known) {HH nH n5 n6 a b : ℕ} (h : Hulls HH nH free [a, n5, n6, b])
    (e5 : n5 + 2 * a = 12 + b) (e6 : n6 + 2 * b = 9 + a) : Among HH nH a b := fun _ hY A h7 ha hb =>
  h _ _ (free_input h07 hY A h7 ha hb e5 e6)

/-- Every hull that is left is a row or impossible. -/
theorem Among.done (h07 : Known) {FL : List ℕ} {HH nH a b : ℕ} (h : Among HH nH a b)
    (each : ∀ k < nH, (∃ r ∈ FL, ∃ l, rowChk (hullAt HH k) r l = true) ∨ NoHull (hullAt HH k)) : Done FL fun x y => x = a ∧ y = b := by
  rintro Y hY A h7 ⟨ha, hb⟩
  obtain ⟨k, hk, fit⟩ := h Y hY A h7 ha hb
  obtain ⟨reg, pure, -⟩ := facts h07 hY A h7
  rcases each k hk with ⟨r, hr, l, c⟩ | no
  · exact ⟨r, hr, isRow_of reg pure fit c⟩
  · exact absurd fit (no Y hY A (fun v => (h7 v).trans (by norm_num)))

/-- Every pair `x, y` that satisfies the counting equations belongs to one of the predicates of the list. -/
theorem hull_of (h07 : Known) (deg : SDeg) {FL : List ℕ} {L : List (ℕ → ℕ → Prop)} (all : ∀ P ∈ L, Done FL P)
    (cover : ∀ x y, 2 * x ≤ 12 + y → 2 * y ≤ 9 + x → ∃ P ∈ L, P x y) : AllRows FL := by
  intro Y hY A
  have h7 := deg Y hY A
  obtain ⟨-, -, -, -, e1, e2⟩ := facts h07 hY A h7
  obtain ⟨P, m, p⟩ := cover (Cls.cn A.atlas 0) (Cls.cn A.atlas 3) (by omega) (by omega)
  exact all P m Y hY A h7 p

/-- One entry of a plan: the class with `a` vertices of degree 4 and `b` of degree 7, or (`up`) all classes with at least these numbers. -/
structure Reg where
  a : ℕ
  b : ℕ
  up : Bool
def Reg.P (r : Reg) (x y : ℕ) : Prop := if r.up then r.a ≤ x ∧ r.b ≤ y else x = r.a ∧ y = r.b
def Reg.has (r : Reg) (x y : ℕ) : Bool := bif r.up then Nat.ble r.a x && Nat.ble r.b y else Nat.beq x r.a && Nat.beq y r.b
theorem Reg.has_ok {r : Reg} {x y : ℕ} (h : r.has x y = true) : r.P x y := by
  obtain ⟨a, b, up⟩ := r
  cases up
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
/-- the entries contain all pairs that satisfy the counting equations -/
def planOK (L : List Reg) : Bool := (List.range 14).all fun x => (List.range 15).all fun y =>
  !(Nat.ble (2 * x) (12 + y) && Nat.ble (2 * y) (9 + x)) || L.any fun r => r.has x y

/-- **The plan of classes and regions** -/
theorem plan (h07 : Known) (deg : SDeg) {FL : List ℕ} {L : List Reg} (ok : planOK L = true) (all : ∀ r ∈ L, Done FL r.P) : AllRows FL := by
  refine hull_of h07 deg (L := L.map Reg.P) (fun P hP => ?_) fun x y h1 h2 => ?_
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hP; exact all r hr
  · have k := List.all_eq_true.mp (List.all_eq_true.mp ok x (List.mem_range.mpr (by omega))) y (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true] at k
    rcases k with k | k
    · rw [Bool.not_eq_true', Bool.and_eq_false_iff] at k
      rcases k with k | k
      · exact absurd (Nat.ble_eq.mpr h1) (by rw [k]; decide)
      · exact absurd (Nat.ble_eq.mpr h2) (by rw [k]; decide)
    · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp k
      exact ⟨r.P, List.mem_map_of_mem hr, r.has_ok h⟩
end T21.Gen
#print axioms T21.Gen.plan
#print axioms T21.Gen.search_among
#print axioms T21.Gen.free_among
#print axioms T21.Gen.Among.done
