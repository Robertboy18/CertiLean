/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Source.Claim.ForeignTable

public import CertiLean.Base.Heartbeats.Basic
public import CertiLean.EndToEnd.Closing.Arguments
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Array.Header
public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.DropsInitialClaim
public import CertiLean.Tactic.Closing.ArrayArguments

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

public meta section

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
  let claim := Answers.opened info.type
  let some corollary := corollary? claim | return .ok none
  let result ← audited <| Answers.scopeOf selected do
    if env.contains name then
      throwError "{name} exists already; certify adds it as the claim {selected} under the \
        assumption on the arguments"
    let array := (arrayHead? claim).isSome
    let selectedE ← Answers.constE selected
    let proof ← if array then atConstantArrays selectedE else pure selectedE
    let value ← mkAppM corollary #[proof]
    mark (name.modifyBase Name.getPrefix)
    let cost ← Answers.addTheorem name (← instantiateMVars (← inferType value)) value <|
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
  /-- None that the types show, but the values have a part whose type does not say what it holds
  (`Search.hidden`). -/
  | hidden
  /-- One of them, or the search cannot tell. -/
  | something
  deriving BEq, Repr, Inhabited

/-- The state of the search `holds`. -/
structure Search where
  /-- The inductive types visited so far, each at its parameters, and the families of types that
  `cases` visited, each as a function of the variable that it depends on. -/
  visited : Std.HashSet Expr := {}
  /-- Whether the search met a part whose type does not say what it holds: a value of a type
  variable, a function value, or a field whose type is itself a field of a value, as
  `content : box.carrier`. The type can then stand in an index (`Boxed ⟨Task Unit⟩`), where the
  search does not see it. An opaque object of an extended graph is such a part too. -/
  hidden : Bool := false

/-- The number of types that `holds` visits before it gives up. -/
def visitLimit : Nat := 256

/-- Run `search` on the parts of the type `type` when the search has not visited it: a type seen
before has no other part. The answer is `true`, it cannot tell, after `visitLimit` types. -/
private def visitOnce (type : Expr) (search : StateT Search MetaM Bool) :
    StateT Search MetaM Bool := do
  if (← get).visited.contains type then return false
  if visitLimit ≤ (← get).visited.size then return true
  modify fun found => { found with visited := found.visited.insert type }
  search

/-- The free variable whose value the reduction of `e` needs next: the recursor or the projection at
the head of `e`, once the definitions there are unfolded, stops at it. -/
private partial def stuckAt? (e : Expr) : MetaM (Option FVarId) := do
  let e ← whnfCore e
  match e.getAppFn with
  | .fvar free => return some free
  | .proj _ _ value => stuckAt? value
  | .const name _ =>
      if let some (.recInfo info) := (← getEnv).find? name then
        let some major := e.getAppArgs[info.getMajorIdx]? | return none
        if ← isProof major then return none
        return ← stuckAt? major
      let some unfolded ← delta? e | return none
      stuckAt? unfolded
  | _ => return none

/-- The search `descend` in a type `type` that does not reduce, since it is computed from a free
variable of an inductive type, as `Std.Do.ExceptConds shape` is from `shape`: the search in the type
at every constructor of the variable at which the reduction stops (`stuckAt?`). The type at all
values of the variable is one type (`visitOnce`), so a recursive definition is searched once. The
answer is `true`, it cannot tell, when the reduction stops at no variable, or at one of an indexed
family. -/
private def cases (descend : Expr → StateT Search MetaM Bool) (type : Expr) :
    StateT Search MetaM Bool := do
  let some free ← stuckAt? type | return true
  let domain ← whnf (← inferType (.fvar free))
  let .const name levels := domain.getAppFn | return true
  let some (.inductInfo info) := (← getEnv).find? name | return true
  unless info.numIndices == 0 do return true
  visitOnce (← mkLambdaFVars #[.fvar free] type) do
    info.ctors.anyM fun ctor => do
      let head := mkAppN (.const ctor levels) domain.getAppArgs
      forallTelescopeReducing (← inferType head) fun fields _ =>
        descend (type.replaceFVarId free (mkAppN head fields))

/-- Whether the type `type` shows that a value of it can hold a value of one of the types `kinds`:
the type unfolds to one of them, or a field of one of its constructors has such a type, at any depth.
A family such as `BVExpr w` is one type at all its indices, and each type is visited once. An index
that is a type is searched as a field, since a constructor can have a field of it.

The search passes over a part whose type does not say what it holds and notes it (`Search.hidden`).
A type that is computed from a value is searched at every constructor of the value (`cases`). A type
among the fields of that constructor is a type variable there, so a part of this type is noted,
also when the value is an index of the family. The answer is `true` when the search cannot tell: at
an opaque type, at any other type that does not reduce, and after `visitLimit` types. So `false`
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
      -- The foreign table gives each handle type the external layout.
      -- Extended graphs place its class, data and count (single-threaded or atomic).
      if opaqueGraphs && type.isConst &&
          (CertiLean.Source.Model.Foreign.handleTypes.lookup name).isSome then
        modify ({ · with hidden := true })
        return false
      if name == ``Quot then return ← descend type.getAppArgs[0]!
      let some (.inductInfo info) := (← getEnv).find? name | cases descend type
      let arguments := type.getAppArgs
      let parameters := arguments.extract 0 info.numParams
      for index in arguments.extract info.numParams do
        if ← isType index then
          if ← descend index then return true
        else if ← isTypeFormer index then return true
      visitOnce (mkAppN type.getAppFn parameters) do
        info.ctors.anyM fun ctor => do
          let fields ← instantiateForall (← inferType (.const ctor levels)) parameters
          forallTelescopeReducing fields fun fields _ =>
            fields.anyM fun field => do descend (← inferType field)
  | _ => cases descend type

/-- The ordinary search treats every opaque package as unresolved. -/
partial def holds (kinds : List Name) (type : Expr) : StateT Search MetaM Bool :=
  visit false kinds (holds kinds) type

/-- An extended graph can hold an object of every kind, tasks and opaque objects too. So the answer is
`true` only when the search cannot tell what the type holds. It searches the types of the fields and the
indices of a packaged type, at nested types too. -/
partial def graphUnresolved (type : Expr) : StateT Search MetaM Bool :=
  visit true [] graphUnresolved type

/-- What the arguments of the function `function` can hold of the types `kinds`, each itself or in a
field (`holds`). Types are unfolded as the compiler does, irreducible ones too. The answer is
`something` when the type of the function cannot be read or a limit stops the search, so that no
claim is reported as one about such arguments for want of an answer.
Only for extended graphs, opaque type packages and the external handles of the
foreign table are hidden. These graphs can hold all opaque runtime kinds. -/
private def searchArguments (check : Expr → StateT Search MetaM Bool)
    (function : Name) : MetaM Holds := do
  let some info := (← getEnv).find? function | return .something
  let found : MetaM Holds := withTransparency .all do
    let (shown, search) ← (forallTelescopeReducing info.type fun parameters _ =>
      parameters.anyM fun parameter => do check (← inferType parameter) :
        StateT Search MetaM Bool).run {}
    return if shown then .something else if search.hidden then .hidden else .nothing
  -- No record: `something` is the answer on the safe side.
  attemptOr found fun _ => return .something

/-- Search all argument types for any of the specified object kinds. -/
def takes (kinds : List Name) (function : Name) : MetaM Holds :=
  searchArguments (holds kinds) function

/-- Whether the types of the arguments of `function` show what they hold (`graphUnresolved`): `something`
when the search cannot tell. Otherwise an extended graph can hold the arguments. -/
def unresolved (function : Name) : MetaM Holds :=
  searchArguments graphUnresolved function

/-- Whether the function `function` takes a string, an array, a thunk, a task or a mutable
reference, itself or in a field of an argument, or the search cannot tell (`takes unreachedTypes`):
the claims at reached memories then say nothing of a call with one. What a hidden part holds
(`Holds.hidden`) is not counted here; the report states it as a domain of the claim. -/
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
