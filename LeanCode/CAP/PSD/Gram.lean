module

public import CAP.PSD.Kernel

/-!
# E2 for a matrix of the form `K BᵀB - γ I` (`Init` only)

**Statement.** Let `B` be an integer matrix of order `n`. The upper triangle that the checker of E2 reads from the
number `rows` (with the parameters `P`) is that of the symmetric matrix `G = K BᵀB - γ I`, with the diagonal
halved as that checker stores it. Together with `CAP.PSD.check` this yields `γ ‖v‖² ≤ K ‖B v‖²` for every real
vector `v`: a lower bound for the least singular value of `B`.

**Data.** The columns of `B` as packed numbers with `n` slots of the width `wc`: slot `r` of column `j` is
`B r j + β`, a natural number below `2 ^ m`.

**The test.** A scalar product of two vectors of natural numbers is one slot of one product: slot `n - 1` of
`x * rev y` for the packed numbers `x` and `y`, where `rev y` has the slots of `y` in the reverse order
(`CAP.slot_mul_packSum`). With `τ_j` the sum of the slots of column `j` and `D_ij` the scalar product of the
columns `i` and `j` with their offsets,

  `∑ r, B r i * B r j = D_ij + n β² - β (τ_i + τ_j)`,

and the test compares `K` times this number, minus `γ` on the diagonal, with the stored entry. It needs one
product of two packed numbers for every pair of columns, and it runs through the columns as a list, so that no
column is looked up by its index. The reverses and the sums are computed once, before the first comparison
(`withTriples`).

The functions are bit-exact with `certgen/psd.py` (`gram_b`), which was written first.
-/

@[expose] public section

namespace CAP.PSD

/-- `F v`, with the value of `v` as a numeral. -/
noncomputable def frcP {α : Type} (v : Nat) (F : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (F 0) (fun m _ => F m) (Nat.add v 1)

/-- The packed number with the first `n` slots of `x` in the reverse order. -/
noncomputable def revP (w x : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun r ih => Nat.add (Nat.shiftLeft ih w) (slot w x r))

/-- The scalar product of the vectors of `x` and of `y`, from `x` and the reverse of `y`. -/
def dotP (w n x yrev : Nat) : Nat := slot w (Nat.mul x yrev) (Nat.sub n 1)

/-- The number `c` has `n` slots, all below `2 ^ m`. -/
def colOk (w n m c : Nat) : Bool :=
  Nat.blt c (Nat.shiftLeft 1 (Nat.mul w n)) &&
    Nat.beq (Nat.land c (Nat.mul (Nat.sub (Nat.shiftLeft 1 w) (Nat.shiftLeft 1 m)) (ones w n))) 0

noncomputable def colsOk (w n m : Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ ih => colOk w n m c && ih)

/-- The function `k` at the list of the triples (column, its reverse, the sum of its slots), with the reverses
and the sums as numerals. -/
noncomputable def withTriples {α : Type} (w n : Nat) : List Nat → (List (Nat × Nat × Nat) → α) → α :=
  List.rec (motive := fun _ => (List (Nat × Nat × Nat) → α) → α) (fun k => k [])
    (fun c _ ih k => ih (fun l => frcP (revP w c n) (fun r => frcP (dotP w n c (ones w n))
      (fun t => k ((c, r, t) :: l)))))

noncomputable def lenL : List Nat → Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih)

/-- The test of an entry above the diagonal: `e` is the stored slot, `x` and `y` are the triples of the two
columns, `nb2 = n β²` and `half` is the offset of the stored entries. -/
def offT (w n K β nb2 half : Nat) (x y : Nat × Nat × Nat) (e : Nat) : Bool :=
  Nat.beq (Nat.add e (Nat.mul K (Nat.mul β (Nat.add x.2.2 y.2.2))))
    (Nat.add half (Nat.mul K (Nat.add (dotP w n x.1 y.2.1) nb2)))

/-- The test of an entry of the diagonal, which is stored halved. -/
def diagT (w n K β nb2 half γ : Nat) (x : Nat × Nat × Nat) (e : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.mul 2 e) (Nat.mul K (Nat.mul β (Nat.add x.2.2 x.2.2)))) γ)
    (Nat.add (Nat.mul 2 half) (Nat.mul K (Nat.add (dotP w n x.1 x.2.1) nb2)))

/-- The tests of the entries of a row behind the diagonal: the slots of `rows` from `off` on. -/
noncomputable def rowT (wr rows : Nat) (t : Nat × Nat × Nat → Nat → Bool) :
    List (Nat × Nat × Nat) → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun y _ ih off => t y (slot wr rows off) && ih (Nat.succ off))

/-- The tests of the rows of the triangle for the columns of a list with `m` entries, whose first row begins at
the slot `off`. -/
noncomputable def gramGo (wr rows : Nat) (dg : Nat × Nat × Nat → Nat → Bool)
    (og : Nat × Nat × Nat → Nat × Nat × Nat → Nat → Bool) : List (Nat × Nat × Nat) → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun x rest ih m off => dg x (slot wr rows off) && rowT wr rows (og x) rest (Nat.succ off)
      && ih (Nat.pred m) (Nat.add off m))

/-- **The test**: the upper triangle in `rows` is that of `K BᵀB - γ I` for the matrix `B` of the columns
`cols`. -/
noncomputable def gramB (P : Params) (wc m K β γ : Nat) (cols : List Nat) (rows : Nat) : Bool :=
  Nat.beq (lenL cols) P.n && Nat.ble 1 P.n && Nat.ble 1 P.a && Nat.blt P.n (Nat.shiftLeft 1 P.nb) &&
    Nat.ble (Nat.add (Nat.mul 2 m) P.nb) wc && colsOk wc P.n m cols &&
    withTriples wc P.n cols (fun l =>
      gramGo P.w rows (diagT wc P.n K β (Nat.mul P.n (Nat.mul β β)) (Nat.shiftLeft 1 (Nat.sub P.a 1)) γ)
        (offT wc P.n K β (Nat.mul P.n (Nat.mul β β)) (Nat.shiftLeft 1 (Nat.sub P.a 1))) l P.n 0)

end CAP.PSD
