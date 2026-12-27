/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Runtime.OnceDispatcher
public import CertiLean.Tactic.Certify.Call.Route

/-!
# The dispatcher premises of the `Int` scaling route

`Scale.dispatcherProofs?` builds three premises of `Scale.total` from the call graph of the root of
a module whose lowered file defines the `Int` function of `lean.h` of the kind `kind` (for the
route, `lean_int_mul`, `lean_int_div` or `lean_int_ediv`; `Scale.Op.header`):

* the header slice of that function (`IntArithRun.SliceCore`, from `Calls.intArithNode?` under the
  inline-closure header, through `IntArithRun.Slice.toSliceCore` for a kind that builds);
* the membership of the inline-closure `lean_unbox` in the program (`Calls.dispatcherMember?`);
* determinism of the root's Clight system at `EndToEnd.dispatcher` from every call at the stop
  continuation (`EndToEnd.warmDeterministic`), from the closed checks (`Calls.closedChecks`) over
  the functions that the root reaches (`Calls.reachedFunctions`), untaken branches included, at the
  externals `lean_obj_once_cold` (`EndToEnd.coldExternal`), `EndToEnd.dispatcherExternals` and the
  big-number functions that the functions call (`Calls.calledBignums`).

It returns `none` when a lookup fails, and throws an error (in `Calls.calledBignums`) when a
reached function calls another external. The closed checks are the components of one auxiliary
lemma (`Calls.sharedChecks`), which the kernel checks, by evaluation, when the lemma is added.
-/

public meta section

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
