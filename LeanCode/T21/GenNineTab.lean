import T21.GenNineUse

/-! # Searched classes: the hulls that are left are hulls of a list `HL`, or rows -/

noncomputable section
namespace T21.Gen
open Finset T21.Hull27 CaseGeometry T21.Cls

/-- the individual tests: the hulls `0, ..., nL - 1` of `HL` are impossible -/
def Priced (HL nL : ℕ) : Prop := ∀ k < nL, NoHull (hullAt HL k)

/-- the hulls `0, ..., m - 1` of `HH` are the hulls `off, ...` of `HL` -/
def eqL (HL HH off m : ℕ) : Bool := (List.range m).all fun k => Nat.beq (hullAt HH k) (hullAt HL (Nat.add off k))

/-- a searched class: the first `m` hulls that are left are in `HL`, the others are rows -/
theorem Among.finish (h07 : Known) {HL nL : ℕ} (pr : Priced HL nL) {FL : List ℕ} {HH nH a b off m : ℕ} (h : Among HH nH a b) (e : eqL HL HH off m = true)
    (le : off + m ≤ nL) (rows : ∀ k, m ≤ k → k < nH → ∃ r ∈ FL, ∃ l, rowChk (hullAt HH k) r l = true) : Done FL fun x y => x = a ∧ y = b :=
  h.done h07 fun k hk => by
    rcases Nat.lt_or_ge k m with l | l
    · right
      have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp e k (List.mem_range.mpr l))
      rw [this]; exact pr (off + k) (by omega)
    · exact .inl (rows k l hk)

end T21.Gen
#print axioms T21.Gen.Among.finish
