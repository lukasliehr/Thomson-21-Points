module
public import T21.CellStepK
@[expose] public section
namespace T21.Ref.Cell.K
open CAP
inductive CovTree where
 | tip (i : Nat)
 | cut (a : Fin 3) (m : Nat) (left right : CovTree)

abbrev BoxPair := Nat × Nat
abbrev Ends := Fin 3 → Nat
def lanes (p : Nat) : Ends := fun i => slot 48 p i.val
def upd (x : Ends) (a : Fin 3) (m : Nat) : Ends := fun i => if i = a then m else x i
def subBox (lo hi : Ends) (l : BoxPair) : Bool :=
 let test := fun i => Nat.ble (lanes l.1 i) (lo i) && Nat.ble (hi i) (lanes l.2 i)
 test 0 && test 1 && test 2
noncomputable def covAux (L : List BoxPair) : CovTree → Ends → Ends → Bool
 | .tip i, lo, hi => match L[i]? with
     | some l => subBox lo hi l
     | none => false
 | .cut a m u v, lo, hi => frcN m fun m =>
     covAux L u lo (upd hi a m) && covAux L v (upd lo a m) hi
noncomputable def covK (lo hi : Nat) (L : List BoxPair) (t : CovTree) : Bool :=
 covAux L t (lanes lo) (lanes hi)
end T21.Ref.Cell.K

@[expose] public section
namespace T21.Ref.Cell.K
open CAP
/-- A cover that shares the Lf constants with the step modules. -/
inductive CovData where
 | tip (l : BoxPair)
 | cut (a : Fin 3) (m : Nat) (left right : CovData)
def CovData.leaves : CovData → List BoxPair
 | .tip l => [l]
 | .cut _ _ u v => u.leaves ++ v.leaves
noncomputable def covDataK : CovData → Ends → Ends → Bool
 | .tip l, lo, hi => subBox lo hi l
 | .cut a m u v, lo, hi => frcN m fun m =>
   covDataK u lo (upd hi a m) && covDataK v (upd lo a m) hi
end T21.Ref.Cell.K
