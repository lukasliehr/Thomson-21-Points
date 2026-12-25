module

public meta import Lean.Elab.Command

/-! # Compressed data of the searches

`packed "…"` declares the data of a file. Every character of the string has six bits (`A..Z a..z 0..9 + /`),
lowest bits first; the bits are a raw deflate stream (RFC 1951)
and the unpacked bytes are records:

* `N`, name, 4 bytes `n`, `n` bytes: the number `name`;
* `S`, name, 2 bytes `n`, `n` bytes, 4 bytes, 1 byte `m`, `m` times (1 byte `l`, `l` bytes): a pending state, the numbers `w‹name›`, `b‹name›` and the list `h‹name›`;
* `U`, name, 2 bytes `p`, 2 bytes `e`, `e` states (2 bytes, 2 bytes), 4 bytes `f`, 4 bytes `t`, `t` tokens, `f` finished states: a unit, the list of numbers `s‹name›` with `p` tokens
  each, and the list `E‹name›` of its ends, first the states, then the finished states.

Names are 1 byte `l` and `l` characters; numbers have their lowest byte first. A token of 13 bits is stored as one byte `x` for `8 x + 1`, `x < 32`; 32 for the token 8187;
33 for the next finished state; 34 for the next state that ends elsewhere; `64 + 16 i + p` for `8 i + 256 p`, `i < 4`, `p < 16`; 35 and two bytes for another token;
`128 + v` and the byte `u` for `2 + 8 v + 256 u`. A finished state is one of: 0 and 21 bytes (labels, `T21/GenPackV.lean`); 1, a byte, 2 bytes and 21 bytes (hull of the list); 2, a byte
and 21 bytes (table).

This program only writes numerals. It is not trusted: the kernel checks every theorem about them, and they can be printed with `#print`. -/

public meta section

open Lean Elab Command

namespace T21.Text

/-- the six bits of a base64 character -/
def six (c : UInt8) : UInt64 :=
  if 97 ≤ c then (c - 71).toUInt64 else if 65 ≤ c then (c - 65).toUInt64 else if 48 ≤ c then (c + 4).toUInt64 else if c == 43 then 62 else 63

/-- Table of a code with the given lengths: the entry at the next `m` bits is `16 s + l` for the symbol `s` with length `l`. -/
def table (len : Array Nat) : Array UInt64 × UInt64 := Id.run do
  let m := len.foldl max 1
  let mut T : Array UInt64 := Array.replicate (2 ^ m) 0
  let mut c := 0
  for l in [1:m+1] do
    for s in [0:len.size] do
      if len[s]! == l then
        let mut r := 0
        let mut x := c
        for _ in [0:l] do
          r := 2 * r + x % 2
          x := x / 2
        let v : UInt64 := (16 * s + l).toUInt64
        for i in [0:2 ^ (m - l)] do
          T := T.set! (r + i * 2 ^ l) v
        c := c + 1
    c := 2 * c
  return (T, (2 ^ m - 1).toUInt64)

def lenB : Array UInt64 := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lenX : Array UInt64 := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def disB : Array UInt64 := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
def disX : Array UInt64 := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]
def order : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

/-- the bits that are read next, their number, and the place in the string -/
structure Bits where
  b : UInt64 := 0
  n : UInt64 := 0
  p : Nat := 0

partial def Bits.fill (s : ByteArray) (B : Bits) : Bits :=
  if B.n ≤ 54 then
    if B.p < s.size then Bits.fill s ⟨B.b ||| (six (s.get! B.p)) <<< B.n, B.n + 6, B.p + 1⟩ else ⟨B.b, B.n + 6, B.p⟩
  else B
@[inline] def Bits.drop (B : Bits) (k : UInt64) : Bits := ⟨B.b >>> k, B.n - k, B.p⟩
@[inline] def low (b k : UInt64) : UInt64 := b &&& ((1 <<< k) - 1)

partial def copy (out : ByteArray) (d : Nat) : Nat → ByteArray
  | 0 => out
  | k + 1 => copy (out.push (out.get! (out.size - d))) d k

/-- the symbols of one block -/
partial def block (s : ByteArray) (T : Array UInt64) (mT : UInt64) (D : Array UInt64) (mD : UInt64) (B : Bits) (out : ByteArray) : Bits × ByteArray :=
  let B := B.fill s
  let e := T[(B.b &&& mT).toNat]!
  let B := B.drop (e &&& 15)
  let y := e >>> 4
  if y < 256 then block s T mT D mD B (out.push y.toUInt8)
  else if y == 256 then (B, out)
  else
    let i := (y - 257).toNat
    let x := lenX[i]!
    let l := lenB[i]! + low B.b x
    let B := (B.drop x).fill s
    let e := D[(B.b &&& mD).toNat]!
    let B := B.drop (e &&& 15)
    let j := (e >>> 4).toNat
    let x := disX[j]!
    let d := disB[j]! + low B.b x
    block s T mT D mD (B.drop x) (copy out d.toNat l.toNat)

/-- the code lengths of a dynamic block -/
partial def lens (s : ByteArray) (T : Array UInt64) (mT : UInt64) (n : Nat) (B : Bits) (L : Array Nat) : Bits × Array Nat :=
  if L.size ≥ n then (B, L) else
    let B := B.fill s
    let e := T[(B.b &&& mT).toNat]!
    let B := B.drop (e &&& 15)
    let y := e >>> 4
    if y < 16 then lens s T mT n B (L.push y.toNat)
    else if y == 16 then lens s T mT n (B.drop 2) (L ++ Array.replicate (3 + (low B.b 2).toNat) L.back!)
    else if y == 17 then lens s T mT n (B.drop 3) (L ++ Array.replicate (3 + (low B.b 3).toNat) 0)
    else lens s T mT n (B.drop 7) (L ++ Array.replicate (11 + (low B.b 7).toNat) 0)

partial def stored (s : ByteArray) (k : Nat) (B : Bits) (out : ByteArray) : Bits × ByteArray :=
  if k == 0 then (B, out) else
    let B := B.fill s
    stored s (k - 1) (B.drop 8) (out.push (low B.b 8).toUInt8)

/-- all blocks; `t`: number of bits read so far modulo 8 is only needed for stored blocks, which start at a byte -/
partial def inflate (s : ByteArray) (B : Bits) (out : ByteArray) : ByteArray :=
  let B := B.fill s
  let last := low B.b 1
  let ty := low (B.b >>> 1) 2
  let B := B.drop 3
  let (B, out) :=
    if ty == 0 then
      let r := (6 * B.p - B.n.toNat) % 8
      let B := (B.drop (if r == 0 then 0 else (8 - r).toUInt64)).fill s
      let k := (low B.b 16).toNat
      stored s k (B.drop 32) out
    else if ty == 1 then
      let (T, m) := table (Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++ Array.replicate 8 8)
      let (D, n) := table (Array.replicate 30 5)
      block s T m D n B out
    else
      let a := 257 + (low B.b 5).toNat
      let b := 1 + (low (B.b >>> 5) 5).toNat
      let c := 4 + (low (B.b >>> 10) 4).toNat
      let (B, L) := Id.run do
        let mut B := B.drop 14
        let mut L : Array Nat := Array.replicate 19 0
        for i in [0:c] do
          B := B.fill s
          L := L.set! order[i]! (low B.b 3).toNat
          B := B.drop 3
        return (B, L)
      let (T, m) := table L
      let (B, L) := lens s T m (a + b) B #[]
      let (T, m) := table (L.extract 0 a)
      let (D, n) := table (L.extract a (a + b))
      block s T m D n B out
  if last == 1 then out else inflate s B out

/-! ## Records -/

/-- the number with the bytes `lo, …, hi - 1`, lowest first -/
partial def num (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 8 then Id.run do
    let mut v : UInt64 := 0
    for i in [lo:hi] do v := v ||| (b.get! i).toUInt64 <<< (8 * (i - lo)).toUInt64
    return v.toNat
  else
    let m := (lo + hi) / 2
    num b lo m ||| num b m hi <<< (8 * (m - lo))

def natE : Expr := mkConst ``Nat
def listE (ty : Expr) (l : Array Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) ty a r) (mkApp (mkConst ``List.nil [0]) ty)
def natsE (l : Array Nat) : Expr := listE natE (l.map mkRawNatLit)

def declare (ty : Expr) (x : String) (v : Expr) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ Name.mkSimple x
  liftCoreM <| addDecl <| .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

/-- the tokens; `f`, `e`: numbers of the next finished state and of the next state that ends elsewhere -/
partial def tokens (b : ByteArray) (per : Nat) (k p f e i : Nat) (acc : Nat) (out : Array Nat) : Nat × Array Nat :=
  if k == 0 then (p, if i == 0 then out else out.push acc) else
    let x := (b.get! p).toNat
    let (t, p, f, e) :=
      if x < 32 then (8 * x + 1, p + 1, f, e)
      else if 128 ≤ x then (2 + 8 * (x - 128) + 256 * (b.get! (p + 1)).toNat, p + 2, f, e)
      else if 64 ≤ x then (8 * ((x - 64) / 16) + 256 * (x % 16), p + 1, f, e)
      else if x == 32 then (8187, p + 1, f, e)
      else if x == 33 then (3 + 8 * f, p + 1, f + 1, e)
      else if x == 34 then (3 + 8 * e, p + 1, f, e + 1)
      else (num b (p + 1) (p + 3), p + 3, f, e)
    let acc := acc ||| t <<< (13 * i)
    if i + 1 == per then tokens b per (k - 1) p f e 0 0 (out.push acc) else tokens b per (k - 1) p f e (i + 1) acc out

def endN : Name := `T21.Gen.End
def finE (l : Array Nat) : Expr := mkApp (mkConst (endN ++ `fin)) (natsE l)

/-- a finished state at the byte `p`; `j` is its number -/
def finished (b : ByteArray) (p j : Nat) : Nat × Expr := Id.run do
  let g (i : Nat) : Nat := (b.get! i).toNat
  match g p with
  | 0 =>
    let mut z := j
    for x in [1:22] do z := z ||| g (p + x) <<< (24 * x)
    return (p + 22, finE #[1, 0, z])
  | 1 =>
    let mut P := 0
    let mut Q := 0
    for x in [1:22] do
      P := P ||| (8 * g (p + 3 + x)) <<< (8 * x)
      Q := Q ||| (8 * x) <<< (8 * g (p + 3 + x))
    return (p + 25, finE #[1, 1, g (p + 1), P, Q, num b (p + 2) (p + 4)])
  | _ =>
    let mut u := 0
    for x in [1:22] do u := u ||| g (p + 1 + x) <<< (5 * (x - 1))
    return (p + 23, finE #[0, g (p + 1), u])

partial def records (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  let ns ← getCurrNamespace
  match (b.get! p).toNat with
  | 78 =>
    let n := num b q (q + 4)
    declare natE nm (mkRawNatLit (num b (q + 4) (q + 4 + n)))
    records b (q + 4 + n)
  | 83 =>
    let n := num b q (q + 2)
    let r := q + 2 + n
    declare natE ("w" ++ nm) (mkRawNatLit (num b (q + 2) r))
    declare natE ("b" ++ nm) (mkRawNatLit (num b r (r + 4)))
    let mut hs := #[]
    let mut r := r + 5
    for _ in [0:(b.get! (r - 1)).toNat] do
      let k := (b.get! r).toNat
      hs := hs.push (num b (r + 1) (r + 1 + k))
      r := r + 1 + k
    declare (mkApp (mkConst ``List [0]) natE) ("h" ++ nm) (natsE hs)
    records b r
  | 85 =>
    let per := num b q (q + 2)
    let e := num b (q + 2) (q + 4)
    let mut E := #[]
    let mut r := q + 4
    for _ in [0:e] do
      let m := s!"{num b r (r + 2)}_{num b (r + 2) (r + 4)}"
      let c (x : String) := mkConst (ns ++ Name.mkSimple (x ++ m))
      E := E.push (mkApp3 (mkConst (endN ++ `st)) (c "w") (c "b") (c "h"))
      r := r + 4
    let f := num b r (r + 4)
    let t := num b (r + 4) (r + 8)
    let (r', S) := tokens b per t (r + 8) e 0 0 0 #[]
    r := r'
    for j in [0:f] do
      let (r', x) := finished b r j
      E := E.push x
      r := r'
    declare (mkApp (mkConst ``List [0]) natE) ("s" ++ nm) (natsE S)
    declare (mkApp (mkConst ``List [0]) (mkConst endN)) ("E" ++ nm) (listE (mkConst endN) E)
    records b r
  | _ => throwError "packed: unknown record at byte {p}"

syntax (name := packedCmd) "packed " str : command

@[command_elab packedCmd] def elabPacked : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  records (inflate s.toUTF8 {} ByteArray.empty) 0

end T21.Text
