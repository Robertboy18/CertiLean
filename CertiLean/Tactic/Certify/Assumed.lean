/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Arguments
import CertiLean.Tactic.Closing.ArrayArguments
import CertiLean.Tactic.Certify.Array.Header
import CertiLean.Tactic.Certify.Decision
import CertiLean.Tactic.Certify.DropsInitialClaim
import CertiLean.Base.Heartbeats.Basic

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
ties again, which speaks of every object of the caller.

A claim at reached memories says nothing of a call with an array, a string, a thunk, a task or a
mutable reference of the caller, since the steps to these memories place closures and constructor
objects only. For a function that takes one, or for which certify cannot tell (`takesArrays`), the
claim that the report reads is therefore the principal one, at any memory, on every route, and the
assumption is stated of that claim (`source`); the reached claim is listed beside it.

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

/-- For one CLI verdict, remember the shared prefix of the checked program.
Replaying from here keeps large body proofs out of the second kernel check.
No snapshot survives the verdict or gets exported to another module. -/
private initialize checkpoint : EnvExtension (Option (Name × Environment)) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Record the environment before adding the argument corollary of the selected entry. -/
def mark (ns : Name) : CoreM Unit := do
  let env ← getEnv
  if let some (target, _) := checkpoint.getState env then
    if ns == target then modifyEnv (checkpoint.setState · (some (ns, env)))

/-- Pass the last shared prefix to the strengthening step, or the starting
environment when the claim was imported from a separate attempt. -/
def withPrefix {α β : Type} (ns : Name) (generate : TermElabM α)
    (finish : Environment → α → TermElabM β) : TermElabM β := do
  let start ← getEnv
  modifyEnv (checkpoint.setState · (some (ns, start)))
  try
    let result ← generate
    let base := ((checkpoint.getState (← getEnv)).map Prod.snd).getD start
    finish base result
  finally
    modifyEnv (checkpoint.setState · (checkpoint.getState start))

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
    mark name.getPrefix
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

/-- The types of the objects that no step to a reached memory makes (`EndToEnd.ReachedFrom`,
`EndToEnd.CompleteFrom`: they place closures and constructor objects and store into reserved
blocks): strings, arrays, thunks, tasks and mutable references. A scalar array is a structure over
an `Array`. At an initial world with statics the only such objects are the strings that the program
itself has as statics. -/
def unreachedTypes : List Name := [``String, ``Array, ``Thunk, ``Task, ``ST.Ref]

/-- The types of the numbers that are heap objects outside the range of a boxed scalar. -/
def numberTypes : List Name := [``Nat, ``Int]

/-- Whether an argument or a field of the type `type` does not exist at runtime: a proof, a type, or
the token of the state of `ST` and `IO`, as the compiler has it (`toLCNFType`). -/
def isErasedType (type : Expr) : MetaM Bool := do
  if (← isProp type) || (← isTypeFormerType type) then return true
  return (← whnf type) matches .proj ``Subtype 0 (.app (.const ``ST.Internal.Void.nonemptyType _) _)

/-- What the values of some types can hold of some kinds of objects (`takes`). -/
inductive Holds where
  /-- None of them. -/
  | nothing
  /-- None that the types show. A value of a type variable or a function value is among the values,
  and its type does not say what it holds. -/
  | hidden
  /-- One of them, or the search cannot tell. -/
  | something
  deriving BEq, Repr, Inhabited

/-- The state of the search `holds`. -/
structure Search where
  /-- The inductive types visited so far, each at its parameters. -/
  visited : Std.HashSet Expr := {}
  /-- Whether the search met a type variable or a function type. -/
  hidden : Bool := false

/-- The number of inductive types that `holds` visits before it gives up. -/
def visitLimit : Nat := 256

/-- Whether the type `type` shows that a value of it can hold a value of one of the types `kinds`:
the type unfolds to one of them, or a field of one of its constructors has such a type, at any depth.
A family such as `BVExpr w` is one type at all its indices, and each type is visited once. An index
that is a type is searched as a field, since a constructor can have a field of it.

What a value of a type variable or a function value holds is not in its type: the search passes over
it and notes it (`Search.hidden`). The answer is `true` when the search cannot tell: at an opaque
type, at a type that depends on a value and does not reduce, and after `visitLimit` types. So `false`
means that no value of the type holds one, but for what is noted.

Only a graph with layouts for opaque objects can treat an unknown payload as
hidden. Keep that choice fixed through recursion, outside the visited set. -/
private def visit (opaqueGraphs : Bool) (kinds : List Name)
    (descend : Expr → StateT Search MetaM Bool) (type : Expr) : StateT Search MetaM Bool := do
  let type ← instantiateMVars type
  if ← isErasedType type then return false
  let type ← whnf type
  match type.getAppFn with
  | .forallE .. | .fvar _ =>
      modify ({ · with hidden := true })
      return false
  | .proj ``Subtype 0 package =>
      -- A projection from a packaged type can hide any payload. Only the
      -- extended graph supplies layouts for tasks, promises and externals.
      unless opaqueGraphs do return true
      let some ref := package.getAppFn.constName? | return true
      let some (.opaqueInfo info) := (← getEnv).find? ref | return true
      unless info.type.getForallBody.isConstOf ``NonemptyType &&
          info.type.getForallArity == package.getAppNumArgs do return true
      for arg in package.getAppArgs do
        unless ← isType arg do return true
        if ← descend arg then return true
      modify ({ · with hidden := true })
      return false
  | .const name levels =>
      if kinds.contains name then return true
      -- Unboxed parameters occupy no heap block, even when their Lean constructors have fields.
      if DropsInitialClaim.scalarTypes.contains name then return false
      if name == ``Quot then return ← descend type.getAppArgs[0]!
      let some (.inductInfo info) := (← getEnv).find? name | return true
      let arguments := type.getAppArgs
      let parameters := arguments.extract 0 info.numParams
      for index in arguments.extract info.numParams do
        if ← isType index then
          if ← descend index then return true
        else if ← isTypeFormer index then return true
      let visited := mkAppN type.getAppFn parameters
      if (← get).visited.contains visited then return false
      if visitLimit ≤ (← get).visited.size then return true
      modify fun search => { search with visited := search.visited.insert visited }
      info.ctors.anyM fun ctor => do
        let fields ← instantiateForall (← inferType (.const ctor levels)) parameters
        forallTelescopeReducing fields fun fields _ =>
          fields.anyM fun field => do descend (← inferType field)
  | _ => return true

/-- The ordinary search treats every opaque package as unresolved. -/
partial def holds (kinds : List Name) (type : Expr) : StateT Search MetaM Bool :=
  visit false kinds (holds kinds) type

/-- Extended graphs place opaque objects. Check the visible types of
the fields and package indices for tasks, including at nested types. -/
partial def graphTask (type : Expr) : StateT Search MetaM Bool :=
  visit true [``Task] graphTask type

/-- What the arguments of the function `function` can hold of the types `kinds`, each itself or in a
field (`holds`). Types are unfolded as the compiler does, irreducible ones too. The answer is
`something` when the type of the function cannot be read or a limit stops the search, so that no
claim is reported as one about such arguments for want of an answer.
Only for extended graphs, a packaged type with opaque contents is hidden,
since all the opaque runtime kinds can occur in these graphs. -/
private def searchArguments (check : Expr → StateT Search MetaM Bool)
    (function : Name) : MetaM Holds := do
  let some info := (← getEnv).find? function | return .something
  let found : MetaM Holds := withTransparency .all do
    let (shown, search) ← (forallTelescopeReducing info.type fun parameters _ =>
      parameters.anyM fun parameter => do check (← inferType parameter) :
        StateT Search MetaM Bool).run {}
    return if shown then .something else if search.hidden then .hidden else .nothing
  attemptOr found fun _ => return .something

/-- Search all argument types for any of the specified object kinds. -/
def takes (kinds : List Name) (function : Name) : MetaM Holds :=
  searchArguments (holds kinds) function

/-- Search the arguments of an extended heap graph for visible tasks. -/
def graphTasks (function : Name) : MetaM Holds :=
  searchArguments graphTask function

/-- Whether the function `function` takes a string, an array, a thunk, a task or a mutable
reference, itself or in a field of an argument, or the search cannot tell (`takes unreachedTypes`):
the claims at reached memories then say nothing of a call with one. What a value of a type variable
or a function value holds is not counted here; the report states it as a domain of the claim. -/
def takesArrays (function : Name) : MetaM Bool :=
  return (← takes unreachedTypes function) == .something

/-- The claim of `function` that the report reads (`claimTheorem`), before `add?` states it under
the assumption, for the principal claim `principal`: `principal_reached` when the environment has it
and the function takes no string, array, thunk, task or mutable reference (`takesArrays`), otherwise
`principal`. The rule is the same for the claims of every route. -/
def source (function principal : Name) : MetaM Name := do
  let reached := principal.appendAfter "_reached"
  if (← getEnv).contains reached && !(← takesArrays function) then return reached
  return principal

end CertiLean.Tactic.Certify.Assumed
