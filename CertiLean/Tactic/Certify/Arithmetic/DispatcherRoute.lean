/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Runtime.OnceDispatcher
import CertiLean.Tactic.Certify.CallRoute

namespace CertiLean.Tactic.Certify.Scale
open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header

/-- Recover the arithmetic slice and internal unbox membership from the same
input as the wrapper. Check the entire reachable graph, including the untaken
cold and large-integer branches, before using dispatcher determinism. -/
def dispatcherProofs? (context : Module.Context) (input program fn : Expr)
    (kind : IntArithClight.Kind) : MetaM (Option (Expr × Expr × Expr)) := do
  let j :: _ := context.members | return none
  let eval := context.evaluation
  let some root := eval.definitions[j]? | return none
  let identifier := LP64ClightContext.sourceIdentifier root.definition.name
  let names ← Calls.namesNodup input
  let some node ← Calls.intArithNode? eval input names true kind | return none
  let slice ← if kind.builds then mkAppM ``IntArithRun.Slice.toSliceCore #[node.slice]
    else pure node.slice
  let unboxId := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  let some (_, unbox) ← Calls.dispatcherMember? eval input unboxId | return none
  let definitions := Calls.dispatcherDefinitions eval
  let functions := Calls.reachedFunctions definitions identifier
  let coldId := LP64ClightContext.sourceIdentifier OnceHeaderClight.onceColdName
  let some (.function (.external cold _ _ _)) := definitions.lookup coldId | return none
  -- Classify the cold edge separately. The kernel still checks all edges
  -- against the unmodified program and the entire allowed list.
  let bigs ← Calls.calledBignums (definitions.filter (·.1 != coldId)) functions
  let functionsE := toExpr functions
  let coldE : Expr := Calls.quote cold
  let bigsE : Expr := Calls.quote bigs
  let ef := mkConst ``Clight.ExternalFunction
  let allowed := mkApp3 (mkConst ``List.cons [0]) ef coldE
    (← mkAppM ``HAppend.hAppend #[mkConst ``dispatcherExternals, bigsE])
  let tt := mkConst ``Bool.true
  let coldType ← mkEq (mkApp (mkConst ``coldExternal) coldE) tt
  let bigType ← mkEq (mkApp3 (mkConst ``List.all [0]) ef bigsE (mkConst ``bignumExternal)) tt
  let #[closed, external, isCold, big, member, lookup] ←
      Calls.closedChecks program functionsE allowed functions identifier fn
        #[(coldType, ← mkDecideProof coldType), (bigType, ← mkDecideProof bigType)]
    | return none
  let deterministic := mkAppN (mkConst ``warmDeterministic)
    #[program, functionsE, coldE, bigsE, names, closed, external, isCold, big,
      toExpr identifier, member, fn, lookup]
  return some (slice, unbox, deterministic)

end CertiLean.Tactic.Certify.Scale
