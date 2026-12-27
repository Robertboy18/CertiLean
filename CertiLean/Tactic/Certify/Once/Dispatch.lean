/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Runtime.OnceDispatcher
public import CertiLean.Tactic.Certify.Call.Route

/-!
# Determinism of a closed graph with a once read

The compiler includes the fallback for an uninitialized slot even in code
called after initialization. Check that edge alongside every other edge.
The dispatcher proof establishes why that fallback cannot step.
-/

public meta section

namespace CertiLean.Tactic.Certify.Calls
open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header

/-- Check all functions and externals reachable from `identifier`. The cold
name is taken from the actual header for the slot type. -/
def onceDeterministic? (eval : Evaluation) (program fn names : Expr)
    (identifier : Clight.Ident) (fallback : String) : MetaM (Option Expr) := do
  let definitions := dispatcherDefinitions eval
  let functions := reachedFunctions definitions identifier
  let coldId := LP64ClightContext.sourceIdentifier fallback
  let some (.function (.external cold _ _ _)) := definitions.lookup coldId | return none
  -- Classify the cold edge separately. The kernel still checks all edges
  -- against the unmodified program and the entire allowed list.
  let bigs ← calledBignums (definitions.filter (·.1 != coldId)) functions
  let functionsE := toExpr functions
  let coldE : Expr := quote cold
  let bigsE : Expr := quote bigs
  let ef := mkConst ``Clight.ExternalFunction
  let allowed := mkApp3 (mkConst ``List.cons [0]) ef coldE
    (← mkAppM ``HAppend.hAppend #[mkConst ``dispatcherExternals, bigsE])
  let tt := mkConst ``Bool.true
  let coldType ← mkEq (mkApp (mkConst ``onceFallback) coldE) tt
  let bigType ← mkEq (mkApp3 (mkConst ``List.all [0]) ef bigsE (mkConst ``bignumExternal)) tt
  let #[closed, external, isCold, big, member, lookup] ←
      closedChecks program functionsE allowed functions identifier fn
        #[(coldType, ← mkDecideProof coldType), (bigType, ← mkDecideProof bigType)]
    | return none
  let deterministic := mkAppN (mkConst ``fallbackDeterministic)
    #[program, functionsE, coldE, bigsE, names, closed, external, isCold, big,
      toExpr identifier, member, fn, lookup]
  return some deterministic

end CertiLean.Tactic.Certify.Calls
