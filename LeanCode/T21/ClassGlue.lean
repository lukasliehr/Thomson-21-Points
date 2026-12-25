import T21.GenHull
import T21.GenBlk
import T21.GenEightUse

/-! # A searched class from its parts

`G`: the set of the hulls (as bits) that are excluded by a test for many hulls; several tests are joined by `NoSet.or`. `L`: the hulls that are left, each with its
number, its row in the final list `FL` and the labels. The kernel checks that nothing is missing with one operation on numbers. -/
noncomputable section
namespace T21.Gen
open T21.Hull27 T21.Hull27.Atlas CaseGeometry

/-- all hulls of the list with a bit in `G` are impossible -/
def NoSet (HH nH G : ℕ) : Prop := ∀ k < nH, G.testBit k = true → NoHull (hullAt HH k)
theorem NoSet.or {HH nH G G' : ℕ} (h : NoSet HH nH G) (h' : NoSet HH nH G') : NoSet HH nH (G ||| G') := fun k hk b => by
  rw [Nat.testBit_lor, Bool.or_eq_true] at b
  exact b.elim (h k hk) (h' k hk)
theorem NoSet.one {HH nH k : ℕ} (h : NoHull (hullAt HH k)) : NoSet HH nH (2 ^ k) := fun i _ b => by
  rw [Nat.testBit_two_pow] at b
  obtain rfl := of_decide_eq_true b
  exact h
theorem NoSet.zero {HH nH : ℕ} : NoSet HH nH 0 := fun k _ b => by rw [Nat.zero_testBit] at b; cases b

/-- the set of the numbers of a list -/
def bits : List ℕ → ℕ
  | [] => 0
  | k :: l => Nat.lor (Nat.pow 2 k) (bits l)
theorem mem_bits {k : ℕ} : ∀ {l : List ℕ}, (bits l).testBit k = true → k ∈ l
  | [], h => by rw [show bits [] = 0 from rfl, Nat.zero_testBit] at h; cases h
  | a :: l, h => by
    have h : (2 ^ a ||| bits l).testBit k = true := h
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact (of_decide_eq_true h) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_bits h)
/-- every number below `n` is in `G` or in the list -/
def allIn (n G : ℕ) (l : List ℕ) : Bool := Nat.beq (Nat.mod (Nat.lor G (bits l)) (Nat.pow 2 n)) (Nat.pow 2 n - 1)
theorem allIn_get {n G k : ℕ} {l : List ℕ} (h : allIn n G l = true) (hk : k < n) : G.testBit k = true ∨ k ∈ l := by
  have e : (G ||| bits l) % 2 ^ n = 2 ^ n - 1 := Nat.eq_of_beq_eq_true h
  have t : ((G ||| bits l) % 2 ^ n).testBit k = true := by rw [e, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_lor, Bool.or_eq_true] at t
  exact t.2.imp id mem_bits

/-- the hull `e.1` of the list is the row `e.2.1` of `FL`, with the labels `e.2.2` -/
def leftChk (FL : List ℕ) (HH : ℕ) (e : ℕ × ℕ × List ℕ) : Bool := FL.any (Nat.beq e.2.1) && rowChk (hullAt HH e.1) e.2.1 e.2.2

theorem NoSet.list {HH nH : ℕ} {l : List ℕ} (h : ∀ k ∈ l, NoHull (hullAt HH k)) : NoSet HH nH (bits l) := fun k _ b => h k (mem_bits b)

/-! ### Lists in blocks of 256 hulls -/
/-- the hull is a row of `FL` or impossible -/
def RowOr (FL : List ℕ) (F : ℕ) : Prop := (∃ r ∈ FL, ∃ m, rowChk F r m = true) ∨ NoHull F

theorem blkDone {FL : List ℕ} {HB c G : ℕ} (no : NoSet HB c G) {L : List (ℕ × ℕ × List ℕ)} (cov : allIn c G (L.map Prod.fst) = true)
    (left : ∀ e ∈ L, leftChk FL HB e = true) : ∀ i < c, RowOr FL (hullAt HB i) := fun k hk => by
  rcases allIn_get cov hk with g | g
  · exact .inr (no k hk g)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp g
    obtain ⟨c, d⟩ := (Bool.and_eq_true _ _).mp (left e he)
    obtain ⟨r, hr, q⟩ := List.any_eq_true.mp c
    obtain q := Nat.eq_of_beq_eq_true q
    exact .inl ⟨r, hr, e.2.2, q ▸ d⟩
theorem blkNone {HB c G : ℕ} (no : NoSet HB c G) (cov : allIn c G [] = true) : ∀ i < c, NoHull (hullAt HB i) := fun k hk =>
  (allIn_get cov hk).elim (no k hk) fun g => absurd g List.not_mem_nil

/-- **A searched class with all degrees at most 7, list in blocks.** -/
theorem Among.finishB (h07 : Known) {FL : List ℕ} {T : Tr} {nH a b m : ℕ} (h : Among (listB T nH) nH a b) (H : Blks (RowOr FL) T nH m) (hm : nH ≤ 256 * m) :
    Done FL fun x y => x = a ∧ y = b := h.done h07 (H.all hm)
/-- **A searched class with one vertex of degree 8, list in blocks.** -/
theorem Among8.finishB {T : Tr} {nH a b m : ℕ} (h : Among8 (listB T nH) nH a b) (H : Blks NoHull T nH m) (hm : nH ≤ 256 * m) :
    C8.Shut8 fun x y z => z = 1 ∧ (x, y) = (a, b) := h.shut (H.all hm)

theorem Done.mono {FL FL' : List ℕ} {P : ℕ → ℕ → Prop} (h : Done FL P) (s : FL ⊆ FL') : Done FL' P := fun Y hY A h7 p => by
  obtain ⟨r, hr, i⟩ := h Y hY A h7 p
  exact ⟨r, s hr, i⟩
end T21.Gen
#print axioms T21.Gen.Among.finishB
#print axioms T21.Gen.Among8.finishB
