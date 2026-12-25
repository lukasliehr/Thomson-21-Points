module

public import T21.EndNum
public import T21.RefData
public import T21.RefTabK

/-! Kernel checks (`Init` only): the table of the certificate `End` is the critical configuration, rounded; the intervals of its chords. -/

@[expose] public section
namespace T21.Ref.Lift.End
open CAP T21.Ref.Cert T21.Ref.Lift
set_option Elab.async false

/-- `|2 ^ 34 u + 2 ^ 36 - n| < 1` for the number `u` in the ball. -/
noncomputable def nearQ (u : Ball) (n : Nat) : Bool :=
  and (gtQ pr bi (ops.add u (ops.nat 4)) (Nat.sub n 1) 17179869184)
    (and (ltQ pr bi (ops.add u (ops.nat 4)) (Nat.add n 1) 17179869184) (Nat.ble 1 n))
/-- The coordinate `m` of the point `i`. -/
noncomputable def coorOk (i m : Nat) : Bool :=
  frcB (ops.mul (bz ops envNear 0 0 i m).v (brad ops envNear 0 0 i).v) fun x => frcN (slot 37 xt (Nat.add (Nat.mul 3 i) m)) fun n => nearQ x n

theorem coor0 : allN (fun i => coorOk i 0) 21 = true := by decide +kernel
theorem coor1 : allN (fun i => coorOk i 1) 21 = true := by decide +kernel
theorem coor2 : allN (fun i => coorOk i 2) 21 = true := by decide +kernel
theorem cho : allN (fun j => allN (fun i => chordOk tab i j) j) 21 = true := by decide +kernel
theorem lt : allN (fun j => allN (fun i => Nat.blt (cls tab i j) 69) j) 21 = true := by decide +kernel
end T21.Ref.Lift.End
