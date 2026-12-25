module

public import T21.CellCovK

/-! The boxes of a cover and the leaves that were checked: the kernel test (`Init` only). Meaning: `T21/BallLeaves.lean`. -/

@[expose] public section
namespace T21.Start
open CAP T21.Ref.Cell T21.Ref.Cell.K

/-- The three lanes of the gauge rows of a box contain those of the start. -/
noncomputable def gauK (lo hi : Nat) (p : BoxPair) : Bool :=
  and (and (Nat.ble (slot 48 p.1 3) (slot 48 lo 3)) (and (Nat.ble (slot 48 p.1 4) (slot 48 lo 4)) (Nat.ble (slot 48 p.1 5) (slot 48 lo 5))))
    (and (Nat.ble (slot 48 hi 3) (slot 48 p.2 3)) (and (Nat.ble (slot 48 hi 4) (slot 48 p.2 4)) (Nat.ble (slot 48 hi 5) (slot 48 p.2 5))))
/-- The three lanes of the soft rows: the root box of the cover contains that of the start. -/
noncomputable def rootK (lo hi lo' hi' : Nat) : Bool :=
  and (and (Nat.ble (slot 48 lo' 0) (slot 48 lo 0)) (and (Nat.ble (slot 48 lo' 1) (slot 48 lo 1)) (Nat.ble (slot 48 lo' 2) (slot 48 lo 2))))
    (and (Nat.ble (slot 48 hi 0) (slot 48 hi' 0)) (and (Nat.ble (slot 48 hi 1) (slot 48 hi' 1)) (Nat.ble (slot 48 hi 2) (slot 48 hi' 2))))
/-- Every box belongs to a leaf of the list, in any order. -/
noncomputable def linkK (lo hi : Nat) (ps : List BoxPair) (Ls : List Lf) : Bool :=
  ps.all fun p => and (gauK lo hi p) (Ls.any fun L => and (Nat.beq L.lo p.1) (Nat.beq L.hi p.2))
end T21.Start
