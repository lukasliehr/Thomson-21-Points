module

public meta import Lean.Elab.Command
public meta import T21.GenText
public meta import T21.GenSim

/-! # Compressed units of the searches, without hulls

`packedU C IX "…"` in a file with units of the class `C`: the format of `packed` (`T21/GenText.lean`), but a finished state `0` has only 21 bytes with the
labels of its vertices. The program `T21/GenSim.lean` makes all steps of the unit; so it has the state, and it computes the hull `F` and the data `D` (positions
of the types of the faces in the table `IX`) of the test with nine labels. The result is the list of ends with full numbers, `[1, 0, F, D]`.
This program only writes numerals. It is not trusted: the kernel makes all steps of the theorem again. -/

public meta section
open Lean Elab Command
namespace T21.TextU

open T21.Text

/-- the tokens; `f`, `e`: numbers of the next finished state and of the next state that ends elsewhere -/
partial def tokens (b : ByteArray) (per : Nat) (k p f e i : Nat) (acc : Nat) (out one : Array Nat) : Nat × Array Nat × Array Nat :=
  if k == 0 then (p, if i == 0 then out else out.push acc, one) else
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
    if i + 1 == per then tokens b per (k - 1) p f e 0 0 (out.push acc) (one.push t) else tokens b per (k - 1) p f e (i + 1) acc out (one.push t)

/-- the table with the name `n`; `m`: the parts that are known -/
partial def tree (env : Environment) (e : Expr) (m : Std.HashMap Name Sim.Tr) : Except String (Sim.Tr × Std.HashMap Name Sim.Tr) :=
  match e.getAppFnArgs with
  | (`T21.Gen.Tr.row, #[x]) => match natOf env x with
    | some s => .ok (.row s, m)
    | none => .error s!"packed: not a number: {x}"
  | (`T21.Gen.Tr.node, #[x, y]) => do
    let (x, m) ← tree env x m
    let (y, m) ← tree env y m
    return (.node x y, m)
  | (n, #[]) => match m[n]? with
    | some t => .ok (t, m)
    | none => match env.find? n with
      | some (.defnInfo d) => do
        let (t, m) ← tree env d.value m
        return (t, m.insert n t)
      | _ => .error s!"packed: no table {n}"
  | _ => .error s!"packed: not a table: {e}"
where
  natOf (env : Environment) (x : Expr) : Option Nat :=
    match x.consumeMData with
    | .lit (.natVal n) => some n
    | .const n _ => match env.find? n with
      | some (.defnInfo d) => natOf env d.value
      | _ => none
    | x => match x.getAppFnArgs with
      | (``OfNat.ofNat, #[_, y, _]) => natOf env y
      | _ => none

/-- the class with the name `n` -/
def cls (env : Environment) (n : Name) : Except String Sim.Cls := do
  let some (.defnInfo d) := env.find? n | throw s!"packed: no class {n}"
  match d.value.getAppFnArgs with
  | (`T21.Gen.Cls.mk, #[B, t]) =>
    let some B := tree.natOf env B | throw "packed: budget"
    return ⟨B, (← tree env t {}).1⟩
  | (m, #[]) => cls1 env m
  | _ => throw "packed: class"
where cls1 (env : Environment) (n : Name) : Except String Sim.Cls := do
  let some (.defnInfo d) := env.find? n | throw s!"packed: no class {n}"
  let (`T21.Gen.Cls.mk, #[B, t]) := d.value.getAppFnArgs | throw "packed: class"
  let some B := tree.natOf env B | throw "packed: budget"
  return ⟨B, (← tree env t {}).1⟩

/-- a finished state at the byte `p`; `w` is the state -/
def finished (IX : Sim.Tr) (b : ByteArray) (p w : Nat) : Nat × Expr := Id.run do
  let g (i : Nat) : Nat := (b.get! i).toNat
  match g p with
  | 0 =>
    let (F, D) := Sim.hull IX w (#[0] ++ (Array.range 21).map fun x => g (p + 1 + x))
    return (p + 22, finE #[1, 0, F, D])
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

/-- values that were written by `declare` -/
def nat : Expr → Nat
  | .lit (.natVal n) => n
  | _ => 0
partial def nats (e : Expr) : List Nat :=
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => nat a :: nats l
  | _ => []

/-- `run`: all steps of a unit (tokens, first state); the result has the numbers and the states at the ends of the stream -/
partial def records (run : Array Nat → Nat → Nat → List Nat → Bool × Array (Nat × Nat)) (IX : Sim.Tr) (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  let ns ← getCurrNamespace
  match (b.get! p).toNat with
  | 78 =>
    let n := num b q (q + 4)
    declare natE nm (mkRawNatLit (num b (q + 4) (q + 4 + n)))
    records run IX b (q + 4 + n)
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
    records run IX b r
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
    let (r', S, one) := tokens b per t (r + 8) e 0 0 0 #[] #[]
    r := r'
    let some A := (← get).env.find? (ns ++ Name.mkSimple ("w" ++ nm)) | throwError "packed: no state {nm}"
    let some B := (← get).env.find? (ns ++ Name.mkSimple ("b" ++ nm)) | throwError "packed: no state {nm}"
    let some H := (← get).env.find? (ns ++ Name.mkSimple ("h" ++ nm)) | throwError "packed: no state {nm}"
    let (ok, W) := run one (nat A.value!) (nat B.value!) (nats H.value!)
    unless ok do throwError "packed: the unit {nm} does not end"
    let W := W.filter fun x => e ≤ x.1 && x.1 != 1023
    unless W.size == f do throwError "packed: the unit {nm} has {W.size} finished states"
    for j in [0:f] do
      let (r', x) := finished IX b r W[j]!.2
      E := E.push x
      r := r'
    declare (mkApp (mkConst ``List [0]) natE) ("s" ++ nm) (natsE S)
    declare (mkApp (mkConst ``List [0]) (mkConst endN)) ("E" ++ nm) (listE (mkConst endN) E)
    records run IX b r
  | _ => throwError "packed: unknown record at byte {p}"

/-- the constants of `packedU` -/
def tables (c i : Syntax) : CommandElabM (Sim.Cls × Sim.Tr) := do
  let env := (← get).env
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let i ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  match cls env c, tree env (mkConst i) {} with
  | .ok C, .ok (T, _) => return (C, T)
  | .error s, _ => throwError s
  | _, .error s => throwError s

syntax (name := packedUCmd) "packedU " ident ident str : command

@[command_elab packedUCmd] def elabPackedU : CommandElab := fun stx => do
  let some s := stx[3].isStrLit? | throwUnsupportedSyntax
  let (C, IX) ← tables stx[1] stx[2]
  records (fun toks w b hs => Sim.run C toks 0 (.cons w b hs .nil) #[]) IX (inflate s.toUTF8 {} ByteArray.empty) 0

end T21.TextU
