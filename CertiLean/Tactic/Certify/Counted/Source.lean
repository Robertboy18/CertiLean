/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Attempt
public import CertiLean.EndToEnd.Closing.Arguments
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.Route.ReachedSource

/-! # Counted calls on the original source module without an argument layout -/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open CertiLean.EndToEnd

/-- Recover the original closed-call model from a reached claim. -/
private def originalSource? (env : Environment) (original : Name) :
    Option (Array Expr × Expr × Bool) := do
  let old ← env.find? original
  guard (old.type.isAppOfArity ``CountedReachedRuns 9)
  let x := old.type.getAppArgs
  let (``Runtime.Primitives.closeCalls, #[p, base]) := x[3]!.getAppFnArgs | none
  if base.isConstOf ``Source.Model.prims then return (x, p, false)
  guard (base.isAppOfArity ``Runtime.Primitives.withNatCalls 1 &&
    base.appArg!.isConstOf ``Source.Model.prims)
  return (x, p, true)

/-- Request a counted retry for the typed assumption. The shaped route
already requests one when the claim has a layout premise. -/
def reachedSource? (env : Environment) (original : Name) : Option (Array Expr × Expr × Bool) := do
  let result ← originalSource? env original
  guard (result.1[8]!.getLambdaBody.isAppOf ``Simulation.Concrete.Heap.ArgumentsRepresent)
  return result

/-- Look for a shaped source claim that remains conditional after placement. -/
def hasReachedShape (env : Environment) (original : Name) : Bool :=
  (originalSource? env original).any fun (x, _, _) =>
    x[8]!.getLambdaBody.isAppOf ``Simulation.Concrete.Heap.ParametersShaped

/-- A second certificate may have more callees than the first. Check that
its unrestricted counted run covers the original entries, Clight function,
source declaration and body. Use the counted program and header identifiers
together. A dispatcher certificate can have a different header. A counted claim at the tables of standard
externs gives the source claim for every relation of answers too. -/
def countedSource? (original counted name : Name) : TermElabM (Option (KernelCost × Array Name)) := do
  let env ← getEnv
  unless env.contains counted do return none
  Answers.scopeOf counted do
  let some (x, p, nat) := originalSource? env original | return none
  let pre := x[8]!.getLambdaBody
  let shaped := pre.isAppOf ``Simulation.Concrete.Heap.ParametersShaped
  unless shaped || pre.isAppOf ``Simulation.Concrete.Heap.ArgumentsRepresent do return none
  let countedE ← Answers.constE counted
  let countedType ← inferType countedE
  unless countedType.isAppOfArity ``CountedReachedRuns 9 do
    noteOtherForm name (toString counted) countedType [``CountedStaticReachedRuns]
    return none
  let y := countedType.getAppArgs
  let other : TermElabM (Option (KernelCost × Array Name)) := do
    noteOtherForm name s!"the source program of {counted}" y[3]!
    return none
  let (``Runtime.Primitives.closeCalls, #[q, route]) := y[3]!.getAppFnArgs | other
  let (``Source.Model.routePrims, #[tables, small]) := route.getAppFnArgs | other
  unless small.isConstOf ``Bool.false && (!nat || Answers.tablesOn tables) &&
      y[8]!.getLambdaBody.isConstOf ``True do return none
  attemptOr (keep := Option.isSome) (do
    let sub := mkApp3 (mkConst ``Submodule.subset) p q (← mkEqRefl p)
    -- For a shaped entry require the very same program and identifiers.
    -- An assumed entry can have a separate dispatcher certificate.
    let target := if shaped then #[x[0]!, y[1]!, x[2]!] else y.extract 0 3
    let body ← if x[4]!.isAppOf ``id then
        pure <| mkAppN (mkConst ``CountedReachedRuns.keepAll)
          (target ++ #[y[3]!] ++ y.extract 5 8 ++ #[countedE, ← mkEqRefl (mkConst ``Bool.true)])
      else pure countedE
    let value := mkAppN (mkConst ``CountedReachedRuns.submodule)
      (target ++ #[p, q, toExpr nat, tables] ++ x.extract 4 8 ++ #[body, sub,
        ← mkEqRefl (mkConst ``Bool.true), ← mkEqRefl (mkConst ``Bool.false)])
    let type := mkAppN (mkConst ``CountedReachedRuns) (target ++ x.extract 3 8 ++ #[y[8]!])
    let cost ← Answers.addTheorem name type value
      "Every terminating typed call in the original source module runs in the counted runtime \
        from reached heaps, without a representation premise on the arguments."
    let .ok axioms ← (auditedAxioms [name]).run | return none
    return some (cost, axioms))
    fun error => do
      claimFails name error
      return none

end CertiLean.Tactic.Certify
