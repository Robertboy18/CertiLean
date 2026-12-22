/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Arguments
import CertiLean.EndToEnd.Closing.ArrayArguments
import CertiLean.Tactic.Certify.ArrayHeader
import CertiLean.Tactic.Certify.Decision
import CertiLean.Tactic.Certify.Heartbeats

/-!
# The reported claim under an assumption on the arguments

A claim at reached memories (`EndToEnd.CountedReachedRuns`, `EndToEnd.CountedStaticReachedRuns`)
takes a premise `pre` on the arguments at the entry. Three of its forms say that the arguments are
values of the types of their parameters: `ParametersOfTypes table types` (values of the types of a
type table), `ParametersRepresent types` (values of a constructor of the layouts of a type) and
`Runtime.SourceReps types` (natural numbers, integers and scalars). Each is the assumption
`ArgumentsRepresent` at argument types that it fixes (`ArgumentsRepresent.ofTypes_iff`,
`ArgumentsRepresent.represent_iff`, `ArgumentsRepresent.sourceReps_iff`), so the claim holds under
the assumption in place of the premise, and the claim under the assumption gives the claim under
the premise again. The same holds of the typed claims of the shaped route with no reached form
(`TypedModuleCallRefines` under `ParametersRepresent`, `TableTypedModuleCallRefines` under
`ParametersOfTypes`), whose claim under the assumption is `ArgumentsModuleCallRefines`.

The claims of the array route (`arrayHeads`) take their premise on the heap of the caller: its
array, string and forced thunk objects, and with count steps its counts, are those of memory. Their
claim under the assumption is `EndToEnd.ArgumentsArrayRuns`, by
`EndToEnd.ArrayModuleCallRefinesAt.assumed` or `EndToEnd.CountedArrayModuleCallRefinesAt.assumed`:
the run from the objects that the arguments reach, when each of them is the C object of `lean.h` in
memory (the assumption `EndToEnd.ArgumentObjectsRepresented`). It does not give the claim under the
ties again, which speaks of every object of the caller. When the function takes strings, arrays or
thunks (`takesArrays`), certify states it even beside a claim at the memories that emitted closure
placements and constructor objects reach, since these hold none of them (`source`).

`add? name selected` adds that claim as `name`, from the claim `selected` that the report reads,
named after it (`f.certified.typed_reached_assumed` from `f.certified.typed_reached`,
`f.certified.refines_reached_assumed` from `f.certified.refines_reached`), by
`EndToEnd.CountedReachedRuns.ofTypes_assumed`, `EndToEnd.CountedReachedRuns.represent_assumed`,
`EndToEnd.CountedReachedRuns.sourceReps_assumed`,
`EndToEnd.CountedStaticReachedRuns.sourceReps_assumed`, `TypedModuleCallRefines.assumed` or
`TableTypedModuleCallRefines.assumed` (`f.certified.typed_assumed` from `f.certified.typed`). The
claim `selected` stays as it is.

Such a claim is optional work, which a verdict does once it is complete and audited (`audited`):
the claim gets its own audit, and when it fails, the environment and the messages are restored and
the verdict stands without it. Only an interrupt propagates.
-/

namespace CertiLean.Tactic.Certify.Assumed

open Lean Meta Elab Term

register_option certified.assumedHeartbeats : Nat := {
  defValue := 0
  descr := "a limit, in thousands of heartbeats, of each claim under the assumption on the \
    arguments that a verdict adds once it is complete and audited, counted from the start of the \
    claim (within what is left of the limit under certified.sharedHeartbeats), the kernel's checks \
    included. A claim past the limit is not added, but it can go past what was left by its own \
    work up to the check that stops it; 0: the limit of the decision alone"
}

/-- `audited claims`, optional work once a verdict is complete and audited: `claims` adds the
claims that it names, and their audit (`auditedAxioms`) follows, both under a limit of
`certified.assumedHeartbeats` thousand heartbeats of their own when it is set
(`withFreshHeartbeats`, `capHeartbeats`), toward which the kernel's checks count
(`certified.checkHeartbeats`); the value of `claims` and the axioms of the claims. The limit is
checked again once they end: this detects an excess that no check inside them met, and does not
bound it, so the claims can go past what was left by their own work up to the check that stops
them. Every error of either but an interrupt, a rejection of the audit and a resource limit
included, restores the environment and the messages (`attemptOr`) and is the reason (on one line),
so the verdict stands without the claims. -/
def audited {α : Type} (claims : TermElabM (List Name × α)) :
    TermElabM (Except String (α × Array Name)) := do
  let limit := certified.assumedHeartbeats.get (← getOptions)
  let step : TermElabM (Except String (α × Array Name)) := do
    let (names, value) ← claims
    let axioms ← (auditedAxioms names).run
    unless limit == 0 do Core.checkMaxHeartbeats "assumed"
    return match axioms with
      | .ok axioms => .ok (value, axioms)
      | .error rejection => .error s!"{rejection.phase}: {rejection.reason}"
  attemptOr (keep := (· matches .ok _))
    (if limit == 0 then step
      else withOptions (certified.checkHeartbeats.set · true) <| withFreshHeartbeats <|
        withTheReader Core.Context (capHeartbeats (limit * 1000)) step)
    fun error => return .error ((← error.toMessageData.toString).replace "\n" " ")

/-- The heads of the claims of the array route whose premises are the ties, and with count steps
the counts, of the caller's heap, each with whether it counts. -/
def arrayHeads : List (Name × Bool) :=
  [(``EndToEnd.ArrayCallRefines, false), (``EndToEnd.ArrayModuleCallRefines, false),
    (``EndToEnd.HeaderArrayCallRefines, false), (``EndToEnd.HeaderArrayModuleCallRefines, false),
    (``EndToEnd.CountedArrayCallRefines, true), (``EndToEnd.CountedArrayModuleCallRefines, true),
    (``EndToEnd.HeaderCountedArrayCallRefines, true),
    (``EndToEnd.HeaderCountedArrayModuleCallRefines, true)]

/-- Whether the claim `type` of the array route counts; `none` for every other claim
(`arrayHeads`). -/
def arrayHead? (type : Expr) : Option Bool :=
  type.consumeMData.getAppFn.constName?.bind (List.lookup · arrayHeads)

/-- The corollary that states the claim `type` under the assumption `ArgumentsRepresent` in place
of its premise on the arguments, or under `ArgumentObjectsRepresented` in place of its premise on
the heap of the caller for a claim of the array route, read off the head of `type` and the form of
the premise (the argument at 8 of `CountedReachedRuns`, at 9 of `CountedStaticReachedRuns`): `fun
arguments state => ParametersOfTypes ..`, `fun arguments state => ParametersRepresent ..` or
`Runtime.SourceReps types`; the typed claims `TypedModuleCallRefines` and
`TableTypedModuleCallRefines`, whose premises are `ParametersRepresent` and `ParametersOfTypes`; the
claims of the array route (`arrayHeads`); `none` for every other claim. -/
def corollary? (type : Expr) : Option Name :=
  let type := type.consumeMData
  let premise (pre : Expr) : Option Name :=
    match pre.consumeMData with
    | .lam _ _ (.lam _ _ body _) _ =>
        let body := body.consumeMData
        if body.isAppOfArity ``Simulation.Concrete.Heap.ParametersOfTypes 5 then
          some ``EndToEnd.CountedReachedRuns.ofTypes_assumed
        else if body.isAppOfArity ``Simulation.Concrete.Heap.ParametersRepresent 4 then
          some ``EndToEnd.CountedReachedRuns.represent_assumed
        else none
    | pre =>
        if pre.isAppOfArity ``Runtime.SourceReps 1 then
          some ``EndToEnd.CountedReachedRuns.sourceReps_assumed
        else none
  if type.isAppOfArity ``EndToEnd.CountedReachedRuns 9 then premise (type.getArg! 8)
  else if type.isAppOfArity ``EndToEnd.CountedStaticReachedRuns 10 &&
      (type.getArg! 9).consumeMData.isAppOfArity ``Runtime.SourceReps 1 then
    some ``EndToEnd.CountedStaticReachedRuns.sourceReps_assumed
  else if type.isAppOfArity ``CompCert.V318.Concrete.Runtime.TypedModuleCallRefines 9 then
    some ``CompCert.V318.Concrete.Runtime.TypedModuleCallRefines.assumed
  else if type.isAppOfArity ``CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines 10 then
    some ``CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines.assumed
  else (arrayHead? type).map fun counted =>
    if counted then ``EndToEnd.CountedArrayModuleCallRefinesAt.assumed
    else ``EndToEnd.ArrayModuleCallRefinesAt.assumed

/-- The proof `proof` of a claim of the array route in the reading `ObjectReading.constant`, in
which an array without a count may lie in read-only memory and a string may have any `m_cs_sz`. The
theorems of the route hold in both readings and take the reading as an instance argument; the
certificates that they are applied to do not mention it. So a closing theorem whose statement is at
`ObjectReading.strict` is unfolded until the theorem that takes the reading is the head, and the
instance is replaced there. The kernel checks the result as every other claim. -/
partial def atConstantArrays (proof : Expr) : MetaM Expr :=
  lambdaTelescope proof.consumeMData fun ghosts body => do
    let body := body.consumeMData
    if body.getAppArgs.any (·.isConstOf ``ObjectReading.strict) then
      return ← mkLambdaFVars ghosts <| mkAppN body.getAppFn <| body.getAppArgs.map fun argument =>
        if argument.isConstOf ``ObjectReading.strict then mkConst ``ObjectReading.constant
        else argument
    let .const name levels := body.getAppFn
      | throwError "no theorem of the array route is the head of{indentExpr body}"
    let some info := (← getEnv).find? name | throwError "unknown constant {name}"
    unless info.hasValue (allowOpaque := true) do
      throwError "{name}, the head of a claim of the array route, has no proof"
    let value := info.instantiateValueLevelParams! levels (allowOpaque := true)
    mkLambdaFVars ghosts (← atConstantArrays (value.beta body.getAppArgs))

/-- The claims of `f` that `add?` states under the assumption, relative to `f.certified`, each as
`m_assumed` for the claim `m` (`certificateSuffixes` reserves those names). -/
def sources : List Name := [`refines, `typed, `refines_reached, `typed_reached]

/-- Adds the theorem `name`, the claim `selected` under the assumption that `corollary?` states in
place of its premise, `ArgumentsRepresent` on the arguments or `ArgumentObjectsRepresented` on the
objects that they reach, and audits it (`audited`): the name, the
kernel's cost and the axioms. `none` when `selected` has no such premise. The claim is optional, so
every error but an interrupt leaves the environment and the messages unchanged and is the reason
why the claim is not added: the corollary does not elaborate, `name` is a constant already (a name
collision, which `certificateSuffixes` reserves), the kernel or the audit rejects the corollary, or
a resource limit stops it (on one line). -/
def add? (name selected : Name) :
    TermElabM (Except String (Option (Name × KernelCost × Array Name))) := do
  let env ← getEnv
  let some info := env.find? selected | return .ok none
  let some corollary := corollary? info.type | return .ok none
  let result ← audited do
    if env.contains name then
      throwError "{name} exists already; certify adds it as the claim {selected} under the \
        assumption on the arguments"
    let array := (arrayHead? info.type).isSome
    let proof ← if array then atConstantArrays (mkConst selected) else pure (mkConst selected)
    let value ← mkAppM corollary #[proof]
    let cost ← addTheorem name (← instantiateMVars (← inferType value)) value <|
      if array then
        s!"The run of `{selected}` from the objects that the arguments reach, by `{corollary}`, \
          under the assumption that each of them is the C object of `lean.h` in memory \
          (`EndToEnd.ArgumentObjectsRepresented`, a stated assumption) in place of the premise on \
          the heap of the caller. An array without a count may lie in read-only memory here and \
          a string may have any `m_cs_sz` (`ObjectReading.constant`). In `{selected}`, which \
          speaks of every object of the caller, arrays are writable and `m_cs_sz` is 0."
      else s!"The claim `{selected}` under the assumption that the arguments represent Lean values \
        of the parameter types (`Simulation.Concrete.Heap.ArgumentsRepresent`, a stated \
        assumption) in place of its premise on the arguments, by `{corollary}`: the premise is the \
        assumption at the argument types of this statement, so this claim gives `{selected}` again."
    return ([name], cost)
  return result.map fun (cost, axioms) => some (name, cost, axioms)

/-- Whether a value of the type `type` can hold a string, an array or a thunk: the type unfolds to
one of them, or a field of one of its constructors has such a type, through at most `fuel`
nested inductive types. `seen` holds the types above this one, each with its arguments: a type
inside itself adds nothing, but `Option String` inside `Option (Option String)` is another type. The
answer `false` is not a proof that no value holds one: a string below more than `fuel` types is
missed, and so is one in a function value or under a type variable. The report then reads the claim
at the memories that emitted closure placements and constructor objects reach. Proofs and types hold
none. -/
partial def holdsArray (fuel : Nat) (seen : List Expr) (type : Expr) : MetaM Bool := do
  let type ← instantiateMVars (← whnf type)
  let .const name levels := type.getAppFn | return false
  if name == ``String || name == ``Array || name == ``Thunk then return true
  if fuel == 0 || seen.contains type || (← isProp type) then return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  info.ctors.anyM fun ctor => do
    let fields ← instantiateForall (← inferType (.const ctor levels))
      (type.getAppArgs.extract 0 info.numParams)
    forallTelescopeReducing fields fun fields _ => fields.anyM fun field => do
      let inner ← inferType field
      if (← isProp inner) || (← isTypeFormerType inner) then return false
      holdsArray (fuel - 1) (type :: seen) inner

/-- Whether the function `function` takes a string, an array or a thunk, itself or in a field of an
argument (`holdsArray`). The memories that emitted closure placements and constructor objects reach
(`EndToEnd.ClosureEntryReached`) hold no such object, so for this function the claim of the array
route at those memories says nothing of a call with one, and certify states the claim under the
assumption beside it. `false` when the type cannot be read. -/
def takesArrays (function : Name) : MetaM Bool := do
  let some info := (← getEnv).find? function | return false
  let holds : MetaM Bool :=
    forallTelescopeReducing info.type fun parameters _ => parameters.anyM fun parameter => do
      let type ← inferType parameter
      if (← isProp type) || (← isTypeFormerType type) then return false
      holdsArray 6 [] type
  attemptOr holds fun _ => return false

/-- The claim of `function` that `add?` states under the assumption, for the principal claim
`principal`: `principal_reached` when the environment has it, otherwise `principal`; but
`principal` when it is a claim of the array route (`arrayHead?`) and the function takes strings,
arrays or thunks (`takesArrays`). The report reads that claim (`claimTheorem`). -/
def source (function principal : Name) : MetaM Name := do
  let env ← getEnv
  let reached := principal.appendAfter "_reached"
  unless env.contains reached do return principal
  let some info := env.find? principal | return reached
  if (arrayHead? info.type).isSome && (← takesArrays function) then return principal
  return reached

end CertiLean.Tactic.Certify.Assumed
