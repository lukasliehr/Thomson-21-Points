module

public meta import Lean.Elab.Command
public meta import T21.GenText

/-! # Compressed data of the searches with four sums

`packedW "…"`: the format of `packed` (`T21/GenText.lean`) with these records:

* `N` as in `packed`;
* `S` as in `packed`, but the second number has 16 bytes (four sums of 32 bits);
* `C`, name, 4 bytes `n`, `n` bytes: a column, at most 4096 entries of 16 bits; it is not declared;
* `R`, name, 1 byte `k`, `k` names of columns: the number `name`, a row of a table: entry `i` of column `j` is at bit `128 i + 32 j`. -/

public meta section

open Lean Elab Command

namespace T21.TextW
open T21.Text

/-- `m k`: groups of `16 · 2 ^ k` ones, one group every `128 · 2 ^ k` bits -/
def masks : Array Nat := Id.run do
  let mut a := #[]
  for k in [0:12] do
    let mut x := 2 ^ (16 * 2 ^ k) - 1
    for i in [k:12] do x := x ||| x <<< (128 * 2 ^ i)
    a := a.push x
  return a
/-- the entry of 16 bits number `i` moves to bit `128 i` -/
def spread (m : Array Nat) (x : Nat) : Nat := Id.run do
  let mut x := x
  for i in [0:12] do
    let k := 11 - i
    x := (x ||| x <<< (112 * 2 ^ k)) &&& m[k]!
  return x

partial def records (b : ByteArray) (m : Array Nat) (cols : Std.HashMap String Nat) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  match (b.get! p).toNat with
  | 78 =>
    let n := num b q (q + 4)
    declare natE nm (mkRawNatLit (num b (q + 4) (q + 4 + n)))
    records b m cols (q + 4 + n)
  | 83 =>
    let n := num b q (q + 2)
    let r := q + 2 + n
    declare natE ("w" ++ nm) (mkRawNatLit (num b (q + 2) r))
    declare natE ("b" ++ nm) (mkRawNatLit (num b r (r + 16)))
    let mut hs := #[]
    let mut r := r + 17
    for _ in [0:(b.get! (r - 1)).toNat] do
      let k := (b.get! r).toNat
      hs := hs.push (num b (r + 1) (r + 1 + k))
      r := r + 1 + k
    declare (mkApp (mkConst ``List [0]) natE) ("h" ++ nm) (natsE hs)
    records b m cols r
  | 67 =>
    let n := num b q (q + 4)
    records b m (cols.insert nm (spread m (num b (q + 4) (q + 4 + n)))) (q + 4 + n)
  | 82 =>
    let mut v := 0
    let mut r := q + 1
    for j in [0:(b.get! q).toNat] do
      let l := (b.get! r).toNat
      v := v ||| (cols.getD (String.fromUTF8! (b.extract (r + 1) (r + 1 + l))) 0) <<< (32 * j)
      r := r + 1 + l
    declare natE nm (mkRawNatLit v)
    records b m cols r
  | _ => throwError "packedW: unknown record at byte {p}"

syntax (name := packedWCmd) "packedW " str : command

@[command_elab packedWCmd] def elabPackedW : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  records (inflate s.toUTF8 {} ByteArray.empty) masks {} 0

end T21.TextW
