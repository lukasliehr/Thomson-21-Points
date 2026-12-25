module

public meta import Lean.Elab.SyntheticMVars

/-!
# E14, a checker without its loops

A loop over a list that is the same in every run, a projection of a constant and a recursion over a literal cost the kernel more than the arithmetic of the checker.
`unroll% [f, g, …] t` is the term `t` after the unfolding of the constants `f, g, …`, of projections, and of recursors on constructors and literals; the operations on
numbers stay. The result is the program without its loops. It is defined once, and `rfl` proves that it is `t`.

The elaborator is not part of the trusted base: the kernel checks the equality.
-/

public meta section

open Lean Elab Term Meta

namespace CAP.Transport

/-- The term after the unfolding of the constants in `S`, inside and out. -/
partial def unrollM (S : NameSet) (e : Expr) : MonadCacheT ExprStructEq Expr MetaM Expr :=
  checkCache { val := e : ExprStructEq } fun _ => do
    match e with
    | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => return e
    | .mdata _ b => unrollM S b
    | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← unrollM S b)
    | .forallE .. => return e
    | _ =>
      let e' ← withCanUnfoldPred (fun _ info => return S.contains info.name || (← isProjectionFn info.name)) (whnf e)
      match e' with
      | .app .. => return mkAppN e'.getAppFn (← e'.getAppArgs.mapM (unrollM S))
      | .lam .. => unrollM S e'
      | _ => return e'

/-- `unroll% [f, g, …] t`: the term `t` with the constants `f, g, …` unfolded. -/
syntax (name := unrollStx) "unroll% " "[" ident,* "]" term : term

@[term_elab unrollStx] def elabUnroll : TermElab := fun stx ty? => do
  let ns ← stx[2].getSepArgs.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let t ← instantiateMVars (← elabTermAndSynthesize stx[4] ty?)
  (unrollM (ns.foldl (·.insert ·) {}) t).run

end CAP.Transport
