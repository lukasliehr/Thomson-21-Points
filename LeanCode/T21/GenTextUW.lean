module

public meta import Lean.Elab.Command
public meta import T21.GenTextU

/-! # Compressed units of the searches with four sums

`packedUW W IX "…"` in a file with units of the class `W : T21.GenW.Cls`: as `packedU` (`T21/GenTextU.lean`); the bank is that of `T21/GenWKernel.lean`, all
other steps are the same. This program only writes numerals and is not trusted. -/

public meta section
open Lean Elab Command
namespace T21.TextUW
open T21.Text T21.Text.Sim

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255

structure ClsW where
  c : Nat
  t0 : Sim.Tr
  t1 : Sim.Tr
  t2 : Sim.Tr

def M4 : Nat := 0x0000ffff0000ffff0000ffff0000ffff
def H4 : Nat := 0x80000000800000008000000080000000
def ent4 (T : Sim.Tr) (L l i : Nat) : Nat :=
  Nat.land (T.get (Nat.land (l >>' 3) 3 +' sts L +' 16 *' Nat.div i 25000) >>' (16 *' Nat.mod i 25000)) M4
def val4 (T : Sim.Tr) (L R l u : Nat) : Nat := wrd L R (ent4 T L l) (l / 8 - 25) u 0
def bank4 (T : Sim.Tr) (c v u w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  if by(w, 6144 +' v) != 0 || by(w, v) == 0 then .cons w b hs r else
    let s := b +' val4 T (Nat.land w Sim.low) (Nat.land (w >>' (32 *' v)) Sim.low) by(w, v) u
    if Nat.land (s +' c) H4 == 0 then .cons (w +' 1 <<' (6144 +' v)) s hs r else r
def bankT (C : ClsW) (v u w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  if v == 8 then bank4 C.t0 C.c v u w b hs r else if by(w, 256 +' v) == 0 then bank4 C.t2 C.c v u w b hs r else bank4 C.t1 C.c v u w b hs r

partial def run (C : ClsW) (toks : Array Nat) (i : Nat) (A : Ag) (out : Array (Nat × Nat)) : Bool × Array (Nat × Nat) :=
  match A with
  | .nil => (i == toks.size, out)
  | .cons w b hs r =>
    if h : i < toks.size then
      let S := toks[i]
      if Nat.land S 7 ≤ 1 then run C toks (i + 1) (step1 S w b hs r) out
      else if Nat.land S 7 == 2 then run C toks (i + 1) (bankT C (Nat.land S 248) (Nat.land (S >>' 5) 248) w b hs r) out
      else run C toks (i + 1) r (out.push (S >>' 3, w))
    else (false, out)

/-- a number, or the value of a constant -/
partial def natOf (env : Environment) (x : Expr) : Option Nat :=
  match x.consumeMData with
  | .lit (.natVal n) => some n
  | .const n _ => match env.find? n with
    | some (.defnInfo d) => natOf env d.value
    | _ => none
  | x => match x.getAppFnArgs with
    | (``OfNat.ofNat, #[_, y, _]) => natOf env y
    | _ => none

/-- the class with the name `n` -/
def clsW (env : Environment) (n : Name) : Except String ClsW := do
  let some (.defnInfo d) := env.find? n | throw s!"packedUW: no class {n}"
  let (`T21.GenW.Cls.mk, #[c, a, b, e]) := d.value.getAppFnArgs | throw "packedUW: class"
  let some c := natOf env c | throw "packedUW: budget"
  let (a, m) ← TextU.tree env a {}
  let (b, m) ← TextU.tree env b m
  let (e, _) ← TextU.tree env e m
  return ⟨c, a, b, e⟩

syntax (name := packedUWCmd) "packedUW " ident ident str : command

@[command_elab packedUWCmd] def elabPackedUW : CommandElab := fun stx => do
  let some s := stx[3].isStrLit? | throwUnsupportedSyntax
  let env := (← get).env
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let i ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  match clsW env c, TextU.tree env (mkConst i) {} with
  | .ok C, .ok (IX, _) => TextU.records (fun toks w b hs => run C toks 0 (.cons w b hs .nil) #[]) IX (inflate s.toUTF8 {} ByteArray.empty) 0
  | .error s, _ => throwError s
  | _, .error s => throwError s

end T21.TextUW
