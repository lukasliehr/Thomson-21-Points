module
public import T21.CellRegFastK
@[expose] public section
namespace T21.Ref.Cell.K.Block126
open CAP T21.Pd
def mr (m i : Nat) := Nat.land (Nat.shiftRight m (36 * (63 * i - i * (i - 1) / 2))) (mask (36 * (63 - i)))
def br (b i : Nat) := slot 10332 b i
def wr (w i : Nat) := slot 2752 w i
def top (v i j : Nat) := sh (slot 36 v (j-i)) 31
def cross (i j : Nat) := if Nat.beq i j then 2^66-2^60 else 2^66
def bot (r j : Nat) := sh (slot 43 r j) 24
noncomputable def audit (m w b : Nat) : Bool :=
  al (fun i => frcN (br b i) fun r => frcN (mr m i) fun v =>
    al (fun j => (!Nat.ble i j || Nat.beq (slot 82 r j) (top v i j)) &&
      Nat.beq (slot 82 r (63+j)) (cross i j)) 63) 63 &&
  al (fun i => frcN (br b (63+i)) fun r => frcN (wr w i) fun u =>
    al (fun j => !Nat.ble i j || (Nat.beq (slot 82 r (63+j)) (bot u j) &&
      Nat.beq (slot 43 u j) (slot 43 w (64*j+i)))) 63) 63
noncomputable def first24 (m w : Nat) : Bool :=
  Fast.symmetric w && Fast.block24 m w (fun b => audit m w b && pd (par 126) b)
end T21.Ref.Cell.K.Block126
