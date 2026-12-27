/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Once.Dispatch

/-!
# The dispatcher premises of the `Int` scaling route

`Scale.dispatcherProofs?` builds three premises of `Scale.total` from the call graph of the root of
a module whose lowered file defines the `Int` function of `lean.h` of the kind `kind` (for the
route, `lean_int_mul`, `lean_int_div` or `lean_int_ediv`; `Scale.Op.header`):

* the header slice of that function (`IntArithRun.SliceCore`, from `Calls.intArithNode?` under the
  inline-closure header, through `IntArithRun.Slice.toSliceCore` for a kind that builds);
* the membership of the inline-closure `lean_unbox` in the program (`Calls.dispatcherMember?`);
* determinism of the root's Clight system at `EndToEnd.dispatcher` from every call at the stop
  continuation (`EndToEnd.fallbackDeterministic`), from the closed checks (`Calls.closedChecks`) over
  the functions that the root reaches (`Calls.reachedFunctions`), untaken branches included, at the
  externals `lean_obj_once_cold` (`EndToEnd.onceFallback`), `EndToEnd.dispatcherExternals` and the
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
  let some deterministic ← Calls.onceDeterministic? eval program fn names identifier
    OnceHeaderClight.onceColdName | return none
  return some (slice, unbox, deterministic)

end CertiLean.Tactic.Certify.Scale
