import T21.GenHull
import T21.GenJoin
import T21.EightDeg

/-! # Every hull class is searched or excluded by a certificate

The numbers `n4 .. n8` of vertices of each hull degree decide the class. This file has the plan only: the lists of the classes that are searched and of the regions
that certificates exclude, a kernel check that together they are everything, and the theorem that then every hull of a minimizer is a row of the list `FL`.
The certificates (`Certs`) and the searches are hypotheses here, so a gap of the plan shows at once and no data file is needed. -/
namespace T21
open T21.Gen T21.Cls CaseGeometry

/-- the rectangle `a ≤ n4 ≤ b`, `c ≤ n7 ≤ d` -/
def Rect7 (r : ℕ × ℕ × ℕ × ℕ) (x y : ℕ) : Prop := (r.1 ≤ x ∧ x ≤ r.2.1) ∧ (r.2.2.1 ≤ y ∧ y ≤ r.2.2.2)

/-- classes `(n4, n7)` with all degrees at most 7 that are searched completely -/
def srch7 : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2)]

/-- regions with all degrees at most 7 that class certificates exclude -/
def rects7 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 21, 5, 21), (6, 21, 0, 4), (0, 0, 3, 3), (0, 0, 4, 4), (1, 1, 3, 3), (1, 1, 4, 4), (2, 2, 3, 3), (2, 2, 4, 4), (3, 3, 3, 3), (3, 3, 4, 4),
  (4, 4, 3, 3), (4, 4, 4, 4), (5, 5, 0, 0), (5, 5, 1, 1), (5, 5, 2, 2), (5, 5, 3, 3), (5, 5, 4, 4)]

/-- every `(n4, n7)` with `n5 = 12 - 2 n4 + n7 ≥ 0`, `n6 = 9 + n4 - 2 n7 ≥ 0` is searched or in a region -/
def cover7ok (L : List (ℕ × ℕ × ℕ × ℕ)) (S : List (ℕ × ℕ)) : Bool :=
  (List.range 22).all fun x => (List.range 22).all fun y => Nat.blt (12 + y) (2 * x) || (Nat.blt (9 + x) (2 * y) ||
    (L.any (C8.inR x y) || S.any fun p => Nat.beq p.1 x && Nat.beq p.2 y))

/-- **The certificates that are needed**: degree at least 9, two vertices of degree 8, one vertex of degree 8, and the regions `rects7`. -/
structure Certs : Prop where
  /-- no vertex has degree 9 or more -/
  nine : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Label), (A.atlas.nbr v).card < 9
  /-- not two vertices of degree 8 -/
  two : C8.Shut8 fun _ _ z => 2 ≤ z
  /-- not one vertex of degree 8 -/
  one : C8.Shut8 fun _ _ z => z = 1
  /-- the regions with all degrees at most 7 -/
  low : ∀ r ∈ rects7, Shut (Rect7 r)

theorem Certs.sdeg (C : Certs) : SDeg :=
  C8.sdeg (L := []) ⟨C.nine, C.two, C8.shut_mono (fun _ _ _ h => h.1) C.one, fun _ hp => absurd hp List.not_mem_nil⟩

/-- **Nothing is forgotten**: if the certificates hold and in every searched class the hulls of minimizers are rows of `FL`, then this holds for every minimizer. -/
theorem cover {FL : List ℕ} (h07 : Known) (C : Certs) (S : ∀ p ∈ srch7, Done FL fun x y => x = p.1 ∧ y = p.2) : AllRows FL := by
  intro Y hY A
  have h7 := C.sdeg Y hY A
  obtain ⟨-, -, -, -, e1, e2⟩ := facts h07 hY A h7
  have ok : cover7ok rects7 srch7 = true := by decide +kernel
  have c := List.all_eq_true.mp (List.all_eq_true.mp ok (Cls.cn A.atlas 0) (List.mem_range.mpr (by omega))) (Cls.cn A.atlas 3) (List.mem_range.mpr (by omega))
  have lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.ble_eq.mp h
  have be {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at c
  rcases c with c | c | c | c
  · have := lt c; omega
  · have := lt c; omega
  · obtain ⟨r, hr, c⟩ := List.any_eq_true.mp c
    unfold C8.inR at c
    simp only [Bool.and_eq_true] at c
    exact absurd ⟨⟨be c.1, be c.2.1⟩, ⟨be c.2.2.1, be c.2.2.2⟩⟩ (C.low r hr Y hY A h7)
  · obtain ⟨p, hp, c⟩ := List.any_eq_true.mp c
    rw [Bool.and_eq_true] at c
    exact S p hp Y hY A h7 ⟨(Nat.eq_of_beq_eq_true c.1).symm, (Nat.eq_of_beq_eq_true c.2).symm⟩
end T21
#print axioms T21.cover
