module

public import T21.OneKer

/-! # Kernel tests for a piece: series of the pairs and the constant of the harmonic part

Row `i` of the series is one number with fields of 32 bits: field `8 j + l` (`j < i`) is `2^31` plus the coefficient of `P_l` for the pair
`i, j` (unit `2^-26`). For each degree 1 to 7 there is a list of vectors with 21 lanes of 64 bits, entries `2^27` plus the number, unit
`2^-27`. `n / 2^26` with `mu = 3 n` is the multiplier of the Gram distance, `t` holds the products `2^14 (1 + τ)` in fields of 32 bits.
The meaning is proved in `T21/OneE0.lean`. -/

@[expose] public section
namespace T21.One.K
open T21.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allN f n
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n +' f n
def fld (h l : Nat) : Nat := Nat.mod (h >>' (32 *' l)) 4294967296
def lst (g : Nat → Nat) : List Nat := [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7]
/-- positive and negative parts of the coefficients of the pair `i, j`, from row `i` -/
def la (r j : Nat) : List Nat := lst fun l => fld r (8 *' j +' l) -' 2147483648
def lb (r j : Nat) : List Nat := lst fun l => 2147483648 -' fld r (8 *' j +' l)

/-- `∑_k r_k(i) r_k` and `∑_k r_k` -/
def cmb (i : Nat) : List Nat → Nat
  | [] => 0
  | r :: R => lane r i *' r +' cmb i R
def csm : List Nat → Nat
  | [] => 0
  | r :: R => r +' csm R
/-- One entry: `C` is `cmb i R`, `s`, `s'` are the lanes `i`, `j` of `csm R`, `q = |R| 2^54`; `f` is the field; `A`, `B` the terms of `mu`. -/
def entOK (C q s s' f A B : Nat) : Bool :=
  (fun X Y => Nat.ble X (Y +' 134217728) && Nat.ble Y (X +' 134217728))
    (C +' (q +' (576460752303423488 +' A))) (134217728 *' (s +' s') +' (268435456 *' f +' B))
/-- Terms of `mu` in degree 1 and 2. -/
def muA (n l : Nat) : Nat := bif Nat.beq l 1 then 1610612736 *' n else bif Nat.beq l 2 then 536870912 *' n else 0
def muB (n l t : Nat) : Nat := bif Nat.beq l 1 then 98304 *' n *' t else 0
/-- Degree `l`: the vectors `R` give the matrix of the coefficients, `tr` bounds the trace. -/
noncomputable def degOK (n : Nat) (h t : List Nat) (l : Nat) (R : List Nat) (tr : Nat) : Bool :=
  Nat.ble (List.length R) 21 && (List.all R (fun r => Nat.blt r (Nat.pow 2 1344) && allN (fun i => Nat.ble (lane r i) 268435456) 21) &&
  force (csm R) fun S => force (18014398509481984 *' List.length R) fun q =>
    Nat.ble (sumN (fun i => lane (cmb i R) i +' q) 21) (tr +' 268435456 *' sumN (fun i => lane S i) 21) &&
    allN (fun i => force (cmb i R) fun C => force (lane S i) fun s => force (List.getD h i 0) fun r => force (List.getD t i 0) fun u =>
      allN (fun j => entOK (lane C j) q s (lane S j) (fld r (8 *' j +' l)) (muA n l) (muB n l (fld u j))) i) 21)
/-- All degrees; `trs` are the traces. -/
noncomputable def degs (n : Nat) (h t : List Nat) : Nat → List (List Nat) → List Nat → Bool
  | l, R :: Rs, tr :: trs => degOK n h t l R tr && degs n h t (Nat.succ l) Rs trs
  | _, [], [] => true
  | _, _, _ => false
/-- The constant: `e / 2^54 - 2^16`. -/
def conOK (n : Nat) (h t trs : List Nat) (e : Nat) : Bool :=
  Nat.ble (e +' (2 *' sumN (fun i => sumN (fun j => (fun u => 576460752303423488 +' n *' (268435456 +' 3 *' ((u *' u +' 268435456) -' 32768 *' u))) (fld (List.getD t i 0) j)) i) 21 +'
      (sum trs +' 394600120320)))
    (2 *' sumN (fun i => sumN (fun j => 268435456 *' fld (List.getD h i 0) (8 *' j)) i) 21 +' 1180591620717411303424)
end T21.One.K
