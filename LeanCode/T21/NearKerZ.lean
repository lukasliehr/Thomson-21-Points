import T21.NearKer

/-! # Kernel test: an impossible hull, if some edges are known to be long -/
namespace T21.Near.K
open T21.Face.K T21.One.K T21.Cov.K

/-- The start intervals follow from the table; the edges with a bit in `z` are long. -/
def stTz (R : RW) (z : Nat) (K : TB) (s : Nat) : Bool :=
  allN (fun k => (fun e => ((Nat.blt e.y e.z && Nat.blt e.z 21) && (Nat.ble (loS (sta s k)) 60 && Nat.ble (hiS (sta s k)) 60)) &&
    (ivK (sta s k) (lw K e.z e.y) (up K e.z e.y) ||
      (Nat.testBit z k && (Nat.ble 20 (hiS (sta s k)) && ivK (Nat.add (loS (sta s k)) 3840) (lw K e.z e.y) (up K e.z e.y))))) (List.getD R.es k e00)) 57
def clKz (R : RW) (L : List NP) (z : Nat) (K : TB) (c : Cl) : Bool :=
  (Nat.beq c.f.i 0 && Nat.beq c.f.b 0) && (stTz R z K c.st && ntK L K c.f c.T c.st)
end T21.Near.K
