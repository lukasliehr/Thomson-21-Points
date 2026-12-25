module

public meta import Lean.Elab.Term

/-!
# Very long hexadecimal numerals

`hexb% "1f"` is the natural number `0x1f`. The digits are cut into blocks of at most 1024, each block is read by
`Lean.Syntax.decodeNatLitVal?`, which is compiled code of Lean itself, and two halves are combined by one shift.
So the reader is fast (some 10 million digits in seconds) also when this file is only interpreted, as it is by an ordinary `lake build`.
The elaborator only produces a `Nat` literal: it is not trusted, the kernel checks every theorem about the literal.
-/

public meta section

open Lean Elab Term

namespace T21.HexBig

/-- Only the digits 0-9, a-f, A-F (the reader of Lean also accepts `_`). -/
def okDigits (s : String) : Bool := !s.contains '_'

/-- The number with the digits `b[lo], …, b[hi - 1]`, most significant digit first; `none` if a byte is not a digit. -/
partial def val (b : ByteArray) (lo hi : Nat) : Option Nat :=
  if hi - lo ≤ 1024 then
    match String.fromUTF8? (b.extract lo hi) with
    | some s => if okDigits s then Syntax.decodeNatLitVal? ("0x" ++ s) else none
    | none => none
  else
    let mid := (lo + hi) / 2
    match val b lo mid, val b mid hi with
    | some x, some y => some ((x <<< (4 * (hi - mid))) ||| y)
    | _, _ => none

/-- `hexb% "1f"` is the natural number `0x1f`. -/
syntax (name := hexBig) "hexb% " str : term

@[term_elab hexBig] def elabHexBig : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let b := s.toUTF8
  if b.size == 0 then throwError "hexb%: empty numeral"
  let some n := val b 0 b.size | throwError "hexb%: not a hexadecimal numeral"
  return mkRawNatLit n

end T21.HexBig
