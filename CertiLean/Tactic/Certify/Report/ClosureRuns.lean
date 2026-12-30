/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Dropped
public import CertiLean.EndToEnd.Body.Search
public import CertiLean.EndToEnd.Closing.Closure.Everywhere
public import CertiLean.EndToEnd.Closing.FilledClosures
public import CertiLean.Tactic.Certify.Address.Codes
public import CertiLean.Tactic.Certify.Address.Initial
public import CertiLean.Tactic.Certify.Built.Cells
public import CertiLean.Tactic.Certify.Route.Closures
public import CertiLean.Tactic.Certify.Route.Direct
public import CertiLean.Tactic.Certify.PersistentRef.Nested
public import CertiLean.Tactic.Certify.Streams.Programs
public import CertiLean.Tactic.Certify.Directory.Codes
public import CertiLean.Tactic.Certify.Debug.Endpoint
public import CertiLean.Tactic.Certify.Sharing.Graphs
public import CertiLean.Tactic.Certify.Debug.PrintReached
public import CertiLean.Tactic.Certify.Report.Template

/-!
# The runs of closures that a claim assumes

The claim of a function whose bodies apply closures has a hypothesis on the functions of these
closures: their calls are runs of C functions of the same program. `closureRuns?` reads that
hypothesis off the statement of the theorem, for every route, and says which functions it covers:
those of the closures that the module gets from elsewhere, first of all from the arguments, and
those that the bodies of the module partially apply themselves. The report has it in the field
`closuresRun`, apart from `premises`, which names it for some routes only (`namedRunPremises`).

This is code of the report: it states no theorem.
-/

public meta section

namespace CertiLeanCertify

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Certify (noteOtherForm stepFails)

/-- The functions whose runs a form of the hypothesis is about. -/
inductive RunsCovered where
  /-- Every function. -/
  | all
  /-- Every function but those of the list that is the argument at this position. -/
  | except (argument : Nat)
  /-- The functions of the list that is the argument at this position. -/
  | only (argument : Nat)
  deriving BEq

/-- The forms of the hypothesis of a claim on the runs of the functions of closures. Every other
definition of the library that names one of them is a certificate of a body, the predicate of a claim
(`closureRunClaims`), or built of these forms and in the list itself. -/
def closureRunForms : List (Name × RunsCovered) := [
  (``CalleesRun, .all),
  (``CalleesRunWith, .all),
  (``CertiLean.EndToEnd.Closing.CalleesRunWithin, .all),
  (``CertiLean.EndToEnd.Closing.CalleeRunWithin, .all),
  (``CountedApplicationsRefine, .all),
  (``CountedApplicationsRefineWith, .all),
  (``ApplicationsKeep, .all),
  (``ClosureNodes, .all),
  -- Stream methods, conversions and partial applications all use the same callback condition.
  (``CheckedTable.File.Callbacks, .all),
  -- The debug wrapper invokes the given continuation in the containing program.
  (``Debug.Callbacks, .all),
  (``Debug.Runs, .all),
  (``Debug.ProgramRuns, .all),
  -- The factory and wrapper calls share a callback map.
  (``Sharing.Runs, .all),
  (``Sharing.ReachedRuns, .all),
  (``Sharing.Methods, .all),
  (``Sharing.ExtendedRuns, .all),
  (``Debug.Print.LinkedAt, .all),
  (``Debug.Print.ProgramRuns, .all),
  (``Debug.Print.MergedRuns, .all),
  (``Debug.Print.ReachedAt, .all),
  (``Debug.Print.ReachedRuns, .all),
  (``Debug.Print.MergedReached, .all),
  (``StdStream.GraphCalls, .all),
  (``StdStream.ProgramRuns, .all),
  (``StdStream.ProgramGraphs, .all),
  (``StdStream.StaticProgramGraphs, .all),
  (``CertiLean.EndToEnd.Closing.ArgumentClosuresRun, .except 6),
  (``CertiLean.EndToEnd.Closing.BuiltClosuresRun, .only 6),
  (``CertiLean.Tactic.Certify.PersistentRef.Scheduled.Callbacks, .except 5),
  (``CertiLean.EndToEnd.RouteForeignClosures, .except 5),
  (``CertiLean.EndToEnd.RouteForeignClosuresAt, .except 5),
  (``CertiLean.EndToEnd.RouteForeignDirect, .except 5)]

/-- The second parameter is the checked file. Its closure switch selects
the branch with a callback requirement. Keep the file visible until the
switch is read, including in the continuation of an initializer. -/
private def guardedRuns : List Name := [
  ``CheckedTable.File.Applications,
  ``CheckedTable.File.ApplicationsAt,
  ``Address.Calls,
  ``Address.Constructed,
  ``Address.GraphRuns,
  ``Address.FromInitial,
  ``Address.afterGraphs,
  ``Address.afterCodes,
  ``DirectoryRead.Calls,
  ``DirectoryRead.Constructed,
  ``DirectoryRead.GraphRuns,
  ``DirectoryRead.afterGraphs,
  ``DirectoryRead.afterCodes]

/-- The predicates of claims that state one of these forms in their definition. -/
def closureRunClaims : List Name := guardedRuns ++ [
  ``CertiLean.EndToEnd.HeaderRouteDirectModuleCallRefines,
  ``CertiLean.EndToEnd.RouteDirectModuleCallRefines,
  ``CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines,
  ``CertiLean.EndToEnd.RouteClosuresModuleCallRefines,
  ``CertiLean.EndToEnd.RouteFunction.Refines,
  ``CertiLean.EndToEnd.RouteFunction.RefinesIn,
  ``StdStream.Runs,
  ``StdStream.GraphRuns,
  ``StdStream.StaticGraphRuns]

/-- The form of the hypothesis that `e` is an application of. -/
def closureRunForm? (e : Expr) : Option (Name × RunsCovered) :=
  closureRunForms.find? fun (form, _) => e.isAppOf form

/-- `type` with each `let` among its leading binders replaced by its value, so that every reader of a
statement goes through the same binders. -/
partial def withoutLets (type : Expr) : Expr :=
  match type.consumeMData with
  | .forallE name domain body info => .forallE name domain (withoutLets body) info
  | .letE _ _ value body _ => withoutLets (body.instantiate1 value)
  | conclusion => conclusion

/-- The leading binders of `type`, each with its name and its type, the outermost first, through every
`let` (`withoutLets`). -/
def leadingBinders (type : Expr) : Array (Name × Expr) := Id.run do
  let mut binders := #[]
  let mut rest := withoutLets type
  while true do
    let .forallE name domain body _ := rest | break
    binders := binders.push (name, domain.consumeMData)
    rest := body
  return binders

/-- The runs of the hypothesis `∀ entry entryHeap, CalleesRun …` (or `CalleesRunWith …`) of a claim whose runtime has the
numbers of the entry memory (`Input.headerClosureContractRuntime`), in the runtime of each entry: only the runtime, and
the further conditions on memory of `CalleesRunWith`, depend on the entry world and the entry heap. -/
def entryRuns? (domain : Expr) : Option Expr := do
  let .forallE _ (.const ``CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation _)
    (.forallE _ (.const ``CertiLean.Runtime.Heap _) body _) _ := domain.consumeMData | none
  let body := body.consumeMData
  guard (body.isAppOfArity ``CalleesRun 5 || body.isAppOfArity ``CalleesRunWith 6)
  guard <| body.getAppArgs.zipIdx.all fun (argument, position) =>
    position == 1 || position == 5 || !argument.hasLooseBVar 0 && !argument.hasLooseBVar 1
  return body

/-- The form of `closureRunForms` that the hypothesis `domain` of a claim is, with its application: `domain` itself, or
one of two quantified forms, `∀ entry entryHeap, CalleesRun …` (`entryRuns?`) and
`∀ below, below ≤ depth → RouteForeignClosuresAt … (calls below) below` for the variable `depth` of the claim, one form
for each nesting depth up to that bound, with nothing else that depends on `below`. No other quantified form is one: at
every runtime, for example, it would ask for more than the report says. -/
def runHypothesis? (domain : Expr) : Option ((Name × RunsCovered) × Expr) :=
  let domain := domain.consumeMData
  match closureRunForm? domain, domain with
  | some form, _ => some (form, domain)
  | none, .forallE _ (.const ``CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation _) _ _ => do
      let body ← entryRuns? domain
      return (← closureRunForm? body, body)
  | none, .forallE _ (.const ``Nat _)
      (.forallE _ (mkApp4 (.const ``LE.le _) _ (.const ``instLENat _) (.bvar 0) (.bvar (_ + 1))) body _) _ => do
      let body := body.consumeMData
      let .app prior (.bvar 1) := body | none
      let calls ← if body.isAppOfArity ``CertiLean.EndToEnd.RouteForeignDirect 10 then do
          -- The bound on calls of returned closures is independent of `below`.
          let .app calls (.bvar (_ + 2)) := prior | none
          pure calls
        else do
          guard (body.isAppOf ``CertiLean.EndToEnd.RouteForeignClosuresAt)
          pure prior
      let .app rest (.app (.bvar (_ + 2)) (.bvar 1)) := calls | none
      guard (!rest.hasLooseBVar 0 && !rest.hasLooseBVar 1)
      return (← closureRunForm? body, body)
  | _, _ => none

/-! The other hypotheses on closure calls, as the older closure routes state them beside a form of
`closureRunForms`. -/

namespace CallCondition

open CertiLean.Runtime (ApplicationsKeepReady)

/-- Every call returns an object. -/
def ReturnsObject (call : SourceCalls) : Prop :=
  ∀ {name : Name} {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}, call name arguments state finalState result → result.IsObject

/-- Every call keeps the local variables. -/
def KeepsLocals (call : SourceCalls) : Prop :=
  ∀ (name : Name) (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value), call name arguments state finalState result →
    ∀ fvarId, finalState.read fvarId = state.read fvarId

/-- The applications of the calls keep every worklist ready. -/
def KeepsReady (call : SourceCalls) : Prop := ApplicationsKeepReady (MatchedApplyClosure call)

/-- The applications of the calls keep every worklist ready, also when big numbers are among their arguments. -/
def KeepsReadyBig (call : SourceCalls) : Prop :=
  CertiLean.Runtime.ApplicationsKeepReadyBig (MatchedApplyClosure call)

/-- The applications of the calls keep the objects that they do not reach. -/
def KeepsUnreached (call : SourceCalls) : Prop := ApplicationsKeepUnreached (MatchedApplyClosure call)

/-- The applications of the calls keep the contents of the objects of the caller. -/
def KeepsFrameShapes (call : SourceCalls) : Prop := ApplicationsKeepFrameShapes (MatchedApplyClosure call)

end CallCondition

/-- The conditions on closure calls, each with the words of the report, which name its whole content. Each has
one argument, the calls. -/
def callConditions : List (Template × String) := [
  (template% CallCondition.ReturnsObject, "they return objects"),
  (template% CallCondition.KeepsLocals, "they keep the local variables of the caller"),
  (template% CallCondition.KeepsReady,
    "they keep the values of the caller ready to be owned (ApplicationsKeepReady)"),
  (template% CallCondition.KeepsReadyBig,
    "they keep the values of the caller ready to be owned, also when big numbers are among their arguments \
      (ApplicationsKeepReadyBig)"),
  (template% CallCondition.KeepsUnreached,
    "they keep the objects that they do not reach (ApplicationsKeepUnreached)"),
  (template% CallCondition.KeepsFrameShapes,
    "they keep the contents of the objects of the caller (ApplicationsKeepFrameShapes)")]

/-- The condition of `callConditions` that the hypothesis `domain` is, in the words of the report, when the
calls are the variable `call` bound outside it, a de Bruijn index at `domain`. No other proposition is one,
not even one that names nothing but the calls. -/
def callCondition? (domain : Expr) (call : Nat) : Option String :=
  callConditions.findSome? fun (template, text) =>
    if template.instance? domain == some #[.bvar call] then some text else none

/-- What the hypothesis `∀ entry entryHeap, CalleesRun …` (`entryRuns?`) says more than its form, in the words of the
report. -/
def everyEntry : String := "they are runs in the runtime of every entry world and entry heap"

/-- The hypotheses on closure calls among the types `binders` of the binders of a statement, by their
positions: for a form of `closureRunForms` (`runHypothesis?`) the text `everyEntry` when it is for every entry
and `none` otherwise, and the text of `callCondition?` for a condition on the calls of such a form. -/
def closureHypotheses (binders : Array Expr) : Array (Nat × Option String) := Id.run do
  -- The variables that a form names as its calls: relations, as `SourceCalls`.
  let mut calls : List Nat := []
  for (domain, position) in binders.zipIdx do
    if (runHypothesis? domain).isSome then
      for call in [0:position] do
        let relation := (binders[call]?).any fun type =>
          type.isConstOf ``SourceCalls || type.isForall && type.getForallBody.isProp
        if relation && domain.hasLooseBVar (position - 1 - call) then calls := call :: calls
  let mut found := #[]
  for (domain, position) in binders.zipIdx do
    if (runHypothesis? domain).isSome then
      found := found.push (position, (entryRuns? domain).map fun _ => everyEntry)
    else if let some text := calls.findSome? fun call =>
        if call < position then callCondition? domain (position - 1 - call) else none then
      found := found.push (position, some text)
  return found

/-- What the statement of a claim assumes about the runs of the functions of closures. -/
structure ClosureRuns where
  /-- The forms of the hypothesis in the statement (`closureRunForms`), each once. -/
  hypotheses : Array Name := #[]
  /-- The other conditions on these calls, in the words of the report (`callCondition?`, `everyEntry`). -/
  conditions : Array String := #[]
  /-- Whether the hypothesis covers the closures that no body of the module builds: those that come
  from the arguments, and those from the results of other functions, from fields and from closed
  terms. -/
  arguments : Bool := false
  /-- The functions that a body of the module partially applies and that the hypothesis covers, so
  the claim does not derive their runs from a certificate; none when the statement names no
  declaration, or one that does not reduce. -/
  built? : Option (Array Name) := some #[]
  deriving BEq, Repr, Inhabited

/-- The types of the parts of a declaration that can hold a `let` of a partial application. -/
def declarationParts : List Name :=
  [``Decl, ``DeclValue, ``Code, ``Cases, ``Alt, ``FunDecl, ``LetDecl, ``LetValue]

/-- Whether a value of type `type` can hold a partial application: it is a part of a declaration
(`declarationParts`), or a list or an array of such parts. -/
partial def holdsPartialApplication (type : Expr) : Bool :=
  let type := type.consumeMData
  if type.isAppOfArity ``List 1 || type.isAppOfArity ``Array 1 then
    holdsPartialApplication type.appArg!
  else type.getAppFn.constName?.any declarationParts.contains

/-- `found` with the functions that `e` partially applies, a value of a type of
`holdsPartialApplication`: the names of its `let` values `LetValue.pap`, read off the head normal
forms of the kernel. It throws when a part does not reduce to a constructor. -/
partial def partiallyApplied (e : Expr) (found : Array Name := #[]) : MetaM (Array Name) := do
  let e ← CertiLean.Tactic.Body.kernelWhnf e
  let some (.ctorInfo info) := e.getAppFn.constName?.bind (← getEnv).find?
    | throwError "no constructor:{indentExpr e}"
  let arguments := e.getAppArgs
  if info.name == ``LetValue.pap then
    let some name ← CertiLean.Tactic.Body.decodeName arguments[info.numParams]!
      | throwError "no name:{indentExpr e}"
    return if found.contains name then found else found.push name
  let mut found := found
  let mut type := info.type
  for argument in arguments do
    let .forallE _ domain body _ := type | break
    if holdsPartialApplication domain then found ← partiallyApplied argument found
    type := body.instantiate1 argument
  return found

/-- The inputs of a certificate that the statement `type` names, directly or inside the definitions
of the certificate that it names (a component `certified` in the name): the constants of type
`Closing.Input`. -/
def certificateInputs (env : Environment) (type : Expr) : Array Name := Id.run do
  let mut pending := type.getUsedConstants
  let mut seen : NameHashSet := {}
  let mut inputs := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name || !name.components.contains `certified then continue
    seen := seen.insert name
    let some (.defnInfo info) := env.find? name | continue
    if info.type.isConstOf ``CertiLean.EndToEnd.Closing.Input then inputs := inputs.push name
    else pending := pending ++ info.type.getUsedConstants ++ info.value.getUsedConstants
  return inputs

/-- The functions that the bodies of the module of a claim partially apply, for the statement `type`
with the conclusion `conclusion`: those of the declarations and lists of declarations among the
arguments of the conclusion, and when it has none, as a claim from argument trees, those of the
declarations of every input that the statement names (`certificateInputs`). None when it names no
declaration at all. -/
def modulePartialApplications (type conclusion : Expr) : MetaM (Option (Array Name)) := do
  let env ← getEnv
  let declarations ← conclusion.consumeMData.getAppArgs.filterM fun argument => do
    let type := (← instantiateMVars (← inferType argument)).consumeMData
    return type.isAppOf ``Decl || type.isAppOfArity ``List 1 && type.appArg!.isAppOf ``Decl
  let inputs := if declarations.isEmpty then certificateInputs env type else #[]
  let declarations := declarations ++ inputs.map fun input =>
    mkApp (mkConst ``CertiLean.EndToEnd.Closing.Input.declaration) (mkConst input)
  if declarations.isEmpty then return none
  let mut found := #[]
  for declaration in declarations do found ← partiallyApplied declaration found
  return some found

/-- The hypotheses in `e` on the runs of the functions of closures: its largest subterms that are
applications of a form of `closureRunForms`. -/
def runHypotheses (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  e.forEachWhere (stopWhenVisited := true) (closureRunForm? · |>.isSome) fun e =>
    found.modify (·.push e)
  found.get

/-- `type` with its conclusion unfolded as long as that is one of the predicates `closureRunClaims`,
so that the hypotheses in their definitions are binders. -/
partial def unfoldedClaim (type : Expr) : MetaM Expr :=
  forallTelescope type fun binders conclusion => do
    if guardedRuns.any conclusion.isAppOf || !closureRunClaims.any conclusion.isAppOf then return type
    let some unfolded ← unfoldDefinition? conclusion
      | throwError "the predicate of the claim does not unfold:{indentExpr conclusion}"
    mkForallFVars binders (← unfoldedClaim unfolded)

/-- The statements about a module that applies closures in the last argument of a claim after
initializers: from every reached memory, at one code map, and over the graphs of a caller. -/
def closureReaders : List Name := [
  ``CertiLean.EndToEnd.AfterCells.closures,
  ``CertiLean.EndToEnd.ReaderAtCodes.applications,
  ``CertiLean.EndToEnd.AfterCells.closureGraphs,
  ``CertiLean.Tactic.Certify.PersistentRef.Scheduled.nestedGraphs,
  ``CertiLean.EndToEnd.AfterCells.closureGraphsAt]

/-- These checked table predicates include the callback hypothesis only
in the branch selected by the actual file. Read that switch before listing
the obligation. Limit the search for partial applications to the reader,
since the initializer declarations are checked separately. -/
private def tableApplications? (conclusion : Expr) : MetaM (Option Expr) := do
  let claim := if conclusion.isAppOfArity ``CertiLean.EndToEnd.EvaluatedOrderedRuns 14 ||
      conclusion.isAppOfArity ``CertiLean.EndToEnd.EvaluatedStaticRuns 13 ||
      conclusion.isAppOfArity ``CertiLean.EndToEnd.BuilderRuns 17 ||
      conclusion.isAppOfArity ``CertiLean.EndToEnd.OrderedBuilderRuns 18 ||
      conclusion.isAppOfArity ``CertiLean.EndToEnd.DecimalBuilderRuns 18 then
      conclusion.appArg!
    else conclusion
  unless guardedRuns.any claim.isAppOf && claim.getAppNumArgs ≥ 2 do return none
  let input := claim.getArg! 0
  let file := claim.getArg! 1
  let need := mkApp2 (mkConst ``CheckedTable.File.need) input file
  let flags := mkApp (mkConst ``RouteConfig.toRouteNeeds) need
  let enabled ← CertiLean.Tactic.Body.kernelWhnf (mkApp (mkConst ``RouteNeeds.closures) flags)
  unless enabled.isConstOf ``Bool.true do return none
  return some (mkApp2 (mkConst ``CheckedTable.File.declarations) input file)

/-- **The runs of closures that the claim of statement `type` assumes**, none when it has no such
hypothesis. The names that the bodies of the module partially apply come from the declarations that
the statement names (`modulePartialApplications`). A claim after initializers says what it assumes
in its last argument, a statement about the module of its function (`closureReaders`), whose
definition is unfolded; its other arguments are about the whole program. -/
def closureRuns? (type : Expr) : MetaM (Option ClosureRuns) := do
  let type := withoutLets type
  forallTelescope (← unfoldedClaim type) fun binders conclusion => do
    -- Every assignment and static-plan variant keeps the same continuation last.
    let after := conclusion.isApp && closureReaders.any conclusion.appArg!.isAppOf ||
      conclusion.isAppOf ``CertiLean.EndToEnd.FilledCellRuns ||
      conclusion.isAppOf ``CertiLean.EndToEnd.EvaluatedCellRuns
    let conclusion := if after then conclusion.appArg! else conclusion
    -- A reader may specialize a storage-aware graph to a read-only heap.
    -- Expose the continuation body in either form before looking for callbacks.
    let stated ← if after then whnf conclusion else pure conclusion
    let mut hypotheses ← runHypotheses stated
    for binder in binders do hypotheses := hypotheses ++ (← runHypotheses (← inferType binder))
    let table ← tableApplications? conclusion
    if hypotheses.isEmpty && table.isNone then return none
    let dropped {α : Type} (error : Exception) : MetaM (Option α) := do
      stepFails (.mkSimple "partial applications of the claim") error
      return none
    -- A reached claim can expose File.Callbacks as a binder, while its
    -- graph wrapper guards the same obligation behind the closure switch.
    -- Use the complete checked file in both forms, including helpers whose
    -- declarations are only reachable through that file.
    let all := table.orElse fun _ =>
      if let #[calls] := hypotheses then
        if calls.isAppOfArity ``CheckedTable.File.Callbacks 7 ||
            calls.isAppOfArity ``CertiLean.Tactic.Certify.PersistentRef.Scheduled.Callbacks 8 then
          some (mkApp2 (mkConst ``CheckedTable.File.declarations) (calls.getArg! 0) (calls.getArg! 1))
        else none
      else none
    let applied? ← try
        match all with
        | some declarations => some <$> partiallyApplied declarations
        | none => modulePartialApplications type conclusion
      catch error => dropped error
    let names? (list : Expr) : MetaM (Option (Array Name)) := do
      try
        let elements ← CertiLean.Tactic.Body.listElements list
        return (← elements.mapM CertiLean.Tactic.Body.decodeName).mapM id
      catch error => dropped error
    let mut runs : ClosureRuns :=
      { hypotheses := if table.isSome then #[``CheckedTable.File.Callbacks] else #[]
        arguments := table.isSome
        built? := if table.isSome then applied? else some #[]
        conditions := ((closureHypotheses ((leadingBinders type).map (·.2))).filterMap (·.2)).toList.eraseDups.toArray }
    for hypothesis in hypotheses do
      let some (form, covered) := closureRunForm? hypothesis | continue
      let covered? ← match covered with
        | .all => pure applied?
        | .except argument =>
            let certified? ← names? (hypothesis.getArg! argument)
            pure do return (← applied?).filter (!(← certified?).contains ·)
        | .only argument => names? (hypothesis.getArg! argument)
      runs := { runs with
        hypotheses := if runs.hypotheses.contains form then runs.hypotheses
          else runs.hypotheses.push form
        arguments := runs.arguments || !(covered matches .only _)
        built? := do
          let built ← runs.built?
          return (← covered?).foldl (fun built name =>
            if built.contains name then built else built.push name) built }
    return some runs

/-- Records a claim, `claim` of the type `type`, whose hypothesis on the runs of closures `closureRuns?` does not
find: its predicate, or the statement about its module in its last argument, names such a hypothesis or claim in its
definition and is neither in `closureRunClaims` nor in `closureReaders` (`noteOtherForm`). -/
def noteUnreadRuns (claim : Name) (type : Expr) : CoreM Unit := do
  let env ← getEnv
  let known := closureRunForms.map (·.1) ++ closureRunClaims ++ closureReaders
  let conclusion := (withoutLets type).getForallBody
  for part in conclusion :: (if conclusion.isApp then [conclusion.appArg!] else []) do
    let some head := part.consumeMData.getAppFn.constName? | continue
    if known.contains head then continue
    if ((env.find? head).bind (·.value?)).any (·.getUsedConstants.any known.contains) then
      noteOtherForm claim "the hypothesis on the runs of closures" part

/-- What a claim of the report assumes about the runs of the functions of closures. -/
structure ClosureRunRow where
  /-- The role of the claim in the report. -/
  role : String
  /-- The theorem. -/
  claim : Name
  /-- Whether it is the claim whose premises the field `premises` gives. -/
  reported : Bool
  /-- What its statement assumes (`closureRuns?`). -/
  runs : ClosureRuns
  deriving Inhabited

/-- The rows of the claims among `claims`, each with its role, whose statements have a hypothesis on
the runs of the functions of closures; `reported?` is the claim whose premises the report gives. A claim that seems to
have one in another form is recorded (`noteUnreadRuns`). -/
def closureRunRows (claims : List (String × Name)) (reported? : Option Name) :
    MetaM (Array ClosureRunRow) := do
  let mut rows := #[]
  for (role, claim) in claims.eraseDups do
    let some info := (← getEnv).find? claim | continue
    let some runs ← closureRuns? info.type | noteUnreadRuns claim info.type; continue
    rows := rows.push { role, claim, reported := reported? == some claim, runs }
  return rows

/-- The last name of a form of the hypothesis. -/
def formText (form : Name) : String := form.componentsRev.head!.toString

/-- The restriction of a hypothesis asking for a runtime without the rules
of `lean_apply_n` (nesting depth 0), where a C function that applies a closure has no run. -/
def closureRunLimit : String :=
  "without the rules of lean_apply_n, so no call is covered whose function applies a closure itself"

/-- Checked table claims quantify over a depth and then over a callback
relation satisfying the call condition at that depth. -/
def ClosureRuns.limit (runs : ClosureRuns) : String :=
  if runs.hypotheses == #[``CertiLean.EndToEnd.RouteForeignDirect] then
    "in the direct application runtime of that nesting depth, with the same return bound"
  else if runs.hypotheses == #[``CertiLean.EndToEnd.RouteForeignClosuresAt] then
    "in the application runtime of that nesting depth, one layer down on each nested call"
  else if runs.hypotheses.any fun name =>
      [``Sharing.Methods, ``Sharing.ExtendedRuns].contains name then
    "in the given base runtime, preserving the resulting string and scalar-array data"
  else if runs.hypotheses.contains ``CertiLean.Tactic.Certify.PersistentRef.Scheduled.Callbacks then
    "at each finite nesting depth, preserving the contents and write permissions required by \
      PersistentRef.Slots at every full persistent reference in the resulting state"
  else if runs.hypotheses.any fun name =>
      [``Debug.Print.LinkedAt, ``Debug.Print.ProgramRuns, ``Debug.Print.MergedRuns,
       ``Debug.Print.ReachedAt, ``Debug.Print.ReachedRuns, ``Debug.Print.MergedReached].contains
       name then
    "for conversions and continuations " ++ closureRunLimit ++
      ". The stderr method uses the chosen finite depth, decreasing at each nested application"
  else if !runs.hypotheses.isEmpty && runs.hypotheses.all fun name =>
      [``CheckedTable.File.Callbacks, ``StdStream.GraphCalls, ``StdStream.ProgramRuns,
        ``StdStream.ProgramGraphs, ``StdStream.StaticProgramGraphs].contains name then
    "at the chosen finite nesting depth, with each lean_apply_n using a smaller depth for its callee"
  else closureRunLimit

/-- The row in the JSON field `closuresRun`: the claim, the forms of its hypothesis, the other
conditions on these calls when there are any, whether that covers closures that the module does not build,
and the functions that the module partially applies itself and that it covers, `null` when they are not
known, and what the hypothesis leaves out (`ClosureRuns.limit`). -/
def ClosureRunRow.json (row : ClosureRunRow) : Json := Json.mkObj <|
  (if row.runs.conditions.isEmpty then [] else [("conditions", toJson row.runs.conditions)]) ++ [
  ("role", toJson row.role), ("theorem", toJson row.claim.toString),
  ("reported", toJson row.reported), ("hypotheses", toJson (row.runs.hypotheses.map formText)),
  ("arguments", toJson row.runs.arguments),
  ("built", match row.runs.built? with
    | some built => toJson (built.map toString)
    | none => Json.null),
  ("limit", toJson row.runs.limit)]

/-- The field `closuresRun` of the JSON report, when a claim has such a hypothesis. -/
def closureRunFields (rows : Array ClosureRunRow) : List (String × Json) :=
  if rows.isEmpty then [] else [("closuresRun", Json.arr (rows.map (·.json)))]

/-- What `runs` says, for the plain report. -/
def ClosureRuns.text (runs : ClosureRuns) : String :=
  let sources := (if runs.arguments then ["a closure that the module does not build"] else []) ++
    match runs.built? with
    | none => ["a closure that it builds, if there is one"]
    | some built => if built.isEmpty then [] else
        [s!"the closures that it builds of {", ".intercalate (built.toList.map toString)}"]
  s!"every call of {" and of ".intercalate sources} is a run of its C function \
    {runs.limit} ({", ".intercalate (runs.hypotheses.toList.map formText)})" ++
    if runs.conditions.isEmpty then "" else
      s!"; the claim also assumes of these calls: {"; ".intercalate runs.conditions.toList}"

/-- The lines of the plain report under a certified function on the hypotheses `rows` of its claims,
one for each text with the roles of its claims. -/
def closureRunLines (rows : Array ClosureRunRow) : Array String :=
  let texts := rows.foldl (init := #[]) fun texts row =>
    if texts.contains row.runs.text then texts else texts.push row.runs.text
  texts.map fun text =>
    let roles := rows.filterMap fun row => if row.runs.text == text then some row.role else none
    s!"  closures run ({", ".intercalate roles.toList}): {text}"

end CertiLeanCertify
