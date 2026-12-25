module
public import T21.CellWireZK
public import T21.CellWireTK
public import T21.CellWireW1K
public import T21.CellWireW2K
public import T21.CellWireV1K
public import T21.CellWireV2K
public import T21.CellWireV3K
public import T21.CellWireV4K
public import T21.CellWireV5K
public import T21.CellWireV6K
@[expose] public section
namespace T21.Ref.Cell.Target.Data
noncomputable def goal : Nat → Nat → Nat → Bool
  | 0 => wireZ
  | 1 => wireT
  | 2 => wireW1
  | 3 => wireW2
  | 4 => wireV1
  | 5 => wireV2
  | 6 => wireV3
  | 7 => wireV4
  | 8 => wireV5
  | 9 => wireV6
  | _ => fun _ _ => false
end T21.Ref.Cell.Target.Data
