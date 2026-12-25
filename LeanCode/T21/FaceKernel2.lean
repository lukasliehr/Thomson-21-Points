module

public import T21.FaceKernel

/-! # Checkers for the functions of one variable, the quotients and the certificates -/

@[expose] public section
namespace T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-! ### The quotient `(r2² + r3² - r1²) / (r2 r3)` at a node, unit `2^-20`; `h = s + 2^32 sh` holds the roots of the products -/
def quoCore (s sh X Y Z Yh Zh wb wc T : Nat) : Bool :=
  (fun N co => Nat.ble 1 sh && (Nat.ble (sh *' sh) ((Yh *' Zh) *' 1073741824) &&
      (cond (Nat.ble X (Y +' Z))
        (Nat.ble 1 s && (Nat.ble (s *' s) N && Nat.ble (T +' ((Nat.div (((Y +' Z) -' X) *' 34359738368) s +' 1) +' co)) 4194304))
        (Nat.ble N ((s +' 1) *' (s +' 1)) && Nat.ble (T +' co) (4194304 +' Nat.div ((X -' (Y +' Z)) *' 34359738368) (s +' 1))))))
    ((Y *' Z) *' 1073741824)
    ((Nat.div (((Yh +' 3 *' (X -' Zh)) *' (wb *' wb)) *' 1073741824) ((Yh *' Yh) *' sh) +' 1) +'
      (Nat.div (((Zh +' 3 *' (X -' Yh)) *' (wc *' wc)) *' 1073741824) ((Zh *' Zh) *' sh) +' 1))
def quoOK (x : Nat) (b c : Nd) (T h : Nat) : Bool :=
  quoCore (Nat.mod h 4294967296) (h >>' 32) (16384 -' x) (16384 -' b.x) (16384 -' c.x) (16384 -' b.h) (16384 -' c.h) b.w c.w T
def quoSlab (n : Nat) (x : Nat) (L2 L3 : List Nd) (T R : Nat) : Bool :=
  allL (fun j b => allL (fun k c => (fun i => quoOK x b c (lane T i) (lane R i)) (n *' j +' k)) 0 L3) 0 L2
end T21.Face.K
