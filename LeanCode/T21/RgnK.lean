module

public import T21.CellRegSK
public import T21.ClassLamLK

/-! # The classes of a region in the lists of tested classes (`Init` only)

The test of a class reads only the bits of `a`, `b` from 88 on, so the lists store these; many pairs of different regions share one class. -/

@[expose] public section
namespace T21.Ref.Lam

noncomputable def allR (V : TV) (L : List Cl) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and (clsK V x.c x.s1 x.s2 x.E x.t (Nat.shiftLeft x.a 88) (Nat.shiftLeft x.b 88)) ih) L
noncomputable def lstK (M : List (List Cl)) (c s1 s2 E t a b : Nat) : Bool :=
  CAP.frcN (Nat.shiftRight a 88) fun a => CAP.frcN (Nat.shiftRight b 88) fun b => anyK M c s1 s2 E t a b
end T21.Ref.Lam
