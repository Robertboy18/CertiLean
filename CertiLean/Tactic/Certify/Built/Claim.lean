/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Built.Statics
import CertiLean.Tactic.Certify.Built.Writes
import CertiLean.Tactic.Certify.Static.Initial

namespace CertiLean.Tactic.Certify.CountedRoute
open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Use the plan's checked pointer table for a graph over static objects. With no
static objects, the empty initial world supplies the starting heap. -/
private def onGraph (input : Expr) (start? : Option StaticInitial.Applied)
    (mapProof? : Option Expr) (claim proof : Expr) : MetaM Expr := do
  if let some start := start? then
    let some mapProof := mapProof? | throwError "missing program code map"
    let coded ← mkAppM ``StaticPlan.Named.codesAt #[start.named, mapProof]
    let rule := ``BuiltRuns.staticGraphs
    let args := [(`coded, coded), (`runs, proof)] ++ start.arguments
    return ← mkAppOptM rule ((← StaticInitial.argumentNames rule).map (List.lookup · args))
  let found := mkApp (mkConst ``Closing.Input.emptyInitialWorld) input
  let (rule, warm) ← if claim.isAppOfArity ``BuiltRuns 9 then
      pure (``BuiltRuns.graphRuns, claim.getArg! 2)
    else if claim.isAppOfArity ``RouteWarmModuleCallRefinesAt 13 then
      pure (``RouteWarmModuleCallRefinesAt.graphRuns, claim.getArg! 5)
    else throwError "expected a held heap or warm caller claim"
  let empty ← if warm.isAppOfArity ``Closing.TablesWarm 5 then
      pure (mkApp3 (mkConst ``Closing.emptyTables) (warm.getArg! 0) (warm.getArg! 1)
        (warm.getArg! 4))
    else
      forallBoundedTelescope (← inferType warm) (some 3) fun xs _ =>
        mkLambdaFVars (xs.extract 1 3) (mkConst ``True.intro)
  mkAppM rule #[proof, empty, found]

/-- Construct the caller heap for every source graph. For modules that resolve
code pointers, use the program's map and quantify over the remaining pointers.
The hypothesis on calls of incoming closures stays in the telescope. -/
def addGraph (hooks : Module.Hooks) (ns : Name) (input : Expr)
    (statics : Array (Name × String)) : TermElabM Unit := do
  let start? ← if statics.isEmpty then pure none else
    some <$> StaticInitial.applied ns input statics
  -- Byte writers need the full route configuration, including the storage tie.
  let built ← if (← getEnv).contains (ns ++ `refines_built) then
      pure (mkAppN (mkConst (ns ++ `refines_built)) (start?.map (·.binders) |>.getD #[]))
    else
      let runs := mkConst (ns ++ `refines)
      match (← inferType runs).getAppFn.constName? with
      | some ``HeaderRouteModuleCallRefines =>
        mkAppM ``RouteModuleCallRefinesOver.warm #[runs]
      | some ``HeaderRouteClosuresModuleCallRefines =>
        mkAppM ``RouteClosuresModuleCallRefines.forGraphs #[runs]
      | some ``HeaderRouteBuiltModuleCallRefines => pure runs
      | _ => throwError "expected a counted module claim"
  let value ← forallBoundedTelescope (← inferType built) (some 1) fun codes tail => do
    let other := codes[0]!
    let required? := match tail with
      | .forallE _ domain _ _ =>
        if domain.isAppOfArity ``CodePointers 3 then
          some (domain.getArg! 0, domain.getArg! 1)
        else none
      | _ => none
    let mapping? := required? <|> start?.map fun start =>
      (mkApp (mkConst ``Closing.Input.program) input, start.context)
    let (run, mapProof?) := match mapping? with
      | some (program, context) =>
        let pointed := mkApp3 (mkConst ``codePointers_codePointerMap) program context other
        let map := mkApp3 (mkConst ``codePointerMap) program context other
        (if required?.isSome then mkApp2 built map pointed else mkApp built map, some pointed)
      | none => (mkApp built other, none)
    forallTelescope (← inferType run) fun rest claim => do
      let proof ← onGraph input start? mapProof? claim (mkAppN run rest)
      mkLambdaFVars (codes ++ rest) (← instantiateMVars proof)
  discard <| hooks.addTheorem (ns ++ `refines_graph) (← inferType value) value
    "Every source graph over the initialized program has a corresponding target heap from \
      which the certified calls run, including shared arrays, strings and big numbers."

end CertiLean.Tactic.Certify.CountedRoute
