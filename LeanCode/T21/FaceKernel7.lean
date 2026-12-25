module

public import T21.FaceRaw
public import T21.FaceTabF

/-! # The nodes that no face of the hull comes near: at these nodes the raw table of the faces with one long side holds a large
number instead of a proved angle. The meaning is proved in `T21/FaceLive.lean`. -/

@[expose] public section
namespace T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- `x` agrees with `a`, and `x1` with `t1`, at the nodes that are used. -/
def liveOK (T : Nat) (L : List Nd) (x a x1 t1 : Nat) : Bool :=
  allL (fun j b => allL (fun k c => (fun i => Nat.ble ((16384 -' b.l) +' (16384 -' c.l)) T || (Nat.beq (lane x i) (lane a i) && Nat.beq (lane x1 i) (lane t1 i)))
    (40 *' j +' k)) 0 L) 0 L
/-- `A / 8192` is the smallest square of the long side near the node; `156640000 / 10^8 = 4 (1 - cap%^2)`. -/
def thrOK (A T : Nat) : Bool := Nat.blt T A && (Nat.ble (100000000 *' A) (156640000 *' 8192) &&
  Nat.blt ((T *' T) *' (156640000 *' 8192 -' 100000000 *' A)) ((156640000 *' 8192) *' ((A -' T) *' (A -' T))))
end T21.Face.K
