/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.Attributes
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Tactic.Refl

public import CertiLean.Base.Attributes
public import CertiLean.CompCert.V318.Semantics.Steps
public import Lean.Elab.Tactic.ElabTerm
public import Lean.Meta.Tactic.Refl

/-!
# Administrative Clight execution

Most execution proofs of generated Clight spend their length on transitions
that are fixed by the shape of the current statement: entering a sequence,
leaving a `skip`, entering a label, taking a branch whose condition is known,
calling a resolved function and returning into the caller. The `clight_steps`
tactic builds these `ClightSemantics.Steps` chains from the constructors of
`ClightSemantics.Step`, using the facts it is given for every premise that is
not administrative. It stops in front of any transition whose premises it
cannot discharge, such as an unsupported expression evaluation, a function
entry (which allocates), a deallocation, or an external call, and leaves that
`Steps` goal open.

Besides the facts of the call and the local hypotheses, the tactic uses the
declarations tagged `@[clight_step]` (registered in `Tactic/Attributes`):
this module tags the constant expressions, the read of a temporary that was
just set, the empty argument list, the call continuations and the function
type of an external fundef; other modules tag further premise facts where
they prove them.
-/

@[expose] public section

namespace CertiLean.Tactic.ClightSteps

open Lean Meta Elab Tactic
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics

/-- Replace the trace list of an execution by an equal one. -/
theorem Steps.of_traces_eq
    {model : Model}
    {functionEntry : FunctionEntry model}
    {source target : State model}
    {traces traces' : List model.Trace}
    (execution : Steps model functionEntry source traces target)
    (equality : traces = traces') :
    Steps model functionEntry source traces' target :=
  equality ▸ execution

/-- Reading a temporary that was just set returns the stored value. -/
theorem EvalExpr.temp_set_self
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {value : model.Value}
    {type : Clight.CType} :
    EvalExpr model locals (temps.set identifier value) memory
      (.tempVariable identifier type) value :=
  .temp (by simp [TempEnvironment.set])

/-- A call continuation satisfies `Continuation.IsCall`. -/
theorem Continuation.isCall_call
    {model : Model}
    {result : Option Clight.Ident}
    {function : Clight.Function}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {continuation : Continuation model} :
    (Continuation.call result function locals temps continuation).IsCall :=
  trivial

/-- The stop continuation satisfies `Continuation.IsCall`. -/
theorem Continuation.isCall_stop {model : Model} :
    (Continuation.stop : Continuation model).IsCall :=
  trivial

/-- An external function has the function type of its signature. -/
theorem fundefType_external
    {external : Clight.ExternalFunction}
    {arguments : List Clight.CType}
    {result : Clight.CType}
    {convention : Clight.CallingConvention} :
    fundefType (.external external arguments result convention) =
      .function arguments result convention :=
  rfl

/-- A source sequence whose head and tail are not `skip` is a sequence. -/
theorem sourceSeq_cons_of_ne_skip
    {head : Clight.Statement}
    {tail : List Clight.Statement}
    (hhead : head ≠ .skip)
    (htail : Clight.Statement.sourceSeq tail ≠ .skip) :
    Clight.Statement.sourceSeq (head :: tail) =
      .sequence head (Clight.Statement.sourceSeq tail) := by
  show Clight.Statement.sourceSequence head
    (Clight.Statement.sourceSeq tail) = _
  unfold Clight.Statement.sourceSequence
  split <;> simp_all

attribute [clight_step] EvalExpr.temp_set_self EvalExpr.constInt
  EvalExpr.constLong EvalExpr.constFloat EvalExpr.constSingle EvalExprList.nil
  Continuation.isCall_call Continuation.isCall_stop fundefType_external

meta section

/--
A fact supplied to `clight_steps`, closed over its unassigned holes, or a
local hypothesis. `head` and `reducedHead` are the head constants of its
conclusion before and after weak-head normalization, which `solvePremise`
compares with a premise. The leading binders of a supplied fact are
instantiated with fresh metavariables; a hypothesis is used as it is.
-/
private structure Fact where
  proof : Expr
  type : Expr
  head : Option Name
  reducedHead : Option Name
  binders : Bool

/-- The fact `proof : type`, with the heads of its conclusion. -/
private def Fact.ofProof (proof type : Expr) (binders : Bool := true) :
    MetaM Fact := do
  let heads (conclusion : Expr) : MetaM (Option Name × Option Name) := do
    return (conclusion.getAppFn.constName?,
      (← whnfD conclusion).getAppFn.constName?)
  let type ← instantiateMVars type
  let (head, reducedHead) ←
    if binders then forallTelescope type fun _ conclusion => heads conclusion
    else heads type
  return { proof, type, head, reducedHead, binders }

/-- Instantiate the leading binders of a fact with fresh metavariables. -/
private def Fact.instantiate (fact : Fact) :
    MetaM (Expr × Expr × Array Expr) := do
  unless fact.binders do return (fact.proof, fact.type, #[])
  let (arguments, _, type) ← forallMetaTelescope fact.type
  return (mkAppN fact.proof arguments, type, arguments)

/-- The local hypotheses that `clight_steps` may use to discharge premises. -/
private def localHypotheses : MetaM (Array Fact) := do
  let mut result := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    unless ← isProp decl.type do continue
    result := result.push (← Fact.ofProof decl.toExpr decl.type false)
  return result

/-- Whether every metavariable in `arguments` has been assigned. -/
private def allAssigned (arguments : Array Expr) : MetaM Bool :=
  arguments.allM fun argument =>
    if argument.isMVar then argument.mvarId!.isAssigned else pure true

/-- Whether two propositions are not equations in two different types. -/
private def equationTypesAgree (factType goal : Expr) : MetaM Bool := do
  match (← instantiateMVars factType).eq?, (← instantiateMVars goal).eq? with
  | some (factSort, _, _), some (goalSort, _, _) => isDefEq factSort goalSort
  | _, _ => return true

/--
Try to assign the premise `premise` from one of `facts`, then from one of the
local `hypotheses`. A fact is only unified with the premise when their heads
agree, before weak-head normalization or after it, as for `functionEntry1`
and the inductive `FunctionEntry1` it abbreviates; this filter only avoids
hopeless unification problems.
-/
private def solvePremise (facts hypotheses : Array Fact) (premise : MVarId) :
    MetaM Bool := do
  if ← premise.isAssigned then return true
  let goal ← instantiateMVars (← premise.getType)
  let head := goal.getAppFn.constName?
  let reducedHead := (← whnfD goal).getAppFn.constName?
  for fact in facts ++ hypotheses do
    unless fact.head == head ||
        (fact.reducedHead.isSome && fact.reducedHead == reducedHead) do
      continue
    let saved ← saveState
    let (proof, type, arguments) ← fact.instantiate
    if (← equationTypesAgree type goal) && (← isDefEq type goal) &&
        (← allAssigned arguments) then
      premise.assign proof
      return true
    saved.restore
  -- Function types of resolved fundefs, by computation.
  if let some (_, left, right) := (← instantiateMVars goal).eq? then
    if left.getAppFn.constName? == some ``fundefType then
      let saved ← saveState
      if ← isDefEq left right then
        premise.assign (← mkEqRefl left)
        return true
      saved.restore
  return false

/-- The components of a `Steps` goal. -/
private def stepsComponents? (goal : MVarId) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  unless type.isAppOfArity ``Steps 5 do return none
  let args := type.getAppArgs
  return some (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)

/--
Apply the transition `constructor` to the goal `Steps model functionEntry
source traces target`. All premises of the constructor must be discharged by
`facts`; otherwise the state is restored and `none` is returned. On success,
return the goal for the rest of the execution.
-/
private def applyStep (facts hypotheses : Array Fact) (goal : MVarId)
    (constructor : Name) : MetaM (Option MVarId) := do
  let saved ← saveState
  let some (model, functionEntry, source, traces, target) ←
      stepsComponents? goal
    | return none
  let step ← mkConstWithFreshMVarLevels constructor
  let (arguments, _, stepType) ← forallMetaTelescope (← inferType step)
  let stepType ← instantiateMVars stepType
  let some (stepModel, stepEntry, stepSource, trace, middle) :=
      stepApp? stepType
    | saved.restore; return none
  unless (← isDefEq stepModel model) && (← isDefEq stepEntry functionEntry) &&
      (← isDefEq stepSource source) do
    saved.restore
    return none
  for argument in arguments do
    if ← isProp (← inferType argument) then
      unless ← solvePremise facts hypotheses argument.mvarId! do
        saved.restore
        return none
  unless ← allAssigned arguments do
    saved.restore
    return none
  let restTraces ← mkFreshExprMVar (← inferType traces)
  let middle ← instantiateMVars middle
  let restType ← mkAppM ``Steps #[model, functionEntry, middle, restTraces,
    target]
  let rest ← mkFreshExprSyntheticOpaqueMVar restType (← goal.getTag)
  let consProof ← mkAppM ``Steps.cons
    #[← instantiateMVars (mkAppN step arguments), rest]
  unless ← isDefEq traces
      (← mkAppM ``List.cons #[← instantiateMVars trace, restTraces]) do
    saved.restore
    return none
  goal.assign consProof
  return some rest.mvarId!
where
  stepApp? (type : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
    if type.isAppOfArity ``Step 5 then
      let args := type.getAppArgs
      some (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
    else
      none

/--
Use a supplied execution fact `Steps … source' traces' target'` or `Step …`
whose source is the current state. If its target is also the goal's target,
the goal is closed; otherwise execution continues from its target.
-/
private def applyExecutionFact (fact : Fact) (goal : MVarId)
    (closeIfPossible : Bool) : MetaM (Option (Option MVarId)) := do
  let saved ← saveState
  let some (model, functionEntry, source, traces, target) ←
      stepsComponents? goal
    | return none
  let (proof, type, arguments) ← fact.instantiate
  let type ← whnfR (← instantiateMVars type)
  if type.isAppOfArity ``Steps 5 then
    let args := type.getAppArgs
    unless (← isDefEq args[0]! model) && (← isDefEq args[1]! functionEntry) &&
        (← isDefEq args[2]! source) do
      saved.restore
      return none
    if closeIfPossible then
      let closing ← saveState
      if (← isDefEq args[4]! target) && (← isDefEq args[3]! traces) &&
          (← allAssigned arguments) then
        goal.assign proof
        return some none
      closing.restore
    unless ← allAssigned arguments do
      saved.restore
      return none
    let middle ← instantiateMVars args[4]!
    let restTraces ← mkFreshExprMVar (← inferType traces)
    let restType ← mkAppM ``Steps
      #[model, functionEntry, middle, restTraces, target]
    let rest ← mkFreshExprSyntheticOpaqueMVar restType (← goal.getTag)
    let firstTraces ← instantiateMVars args[3]!
    unless ← isDefEq traces
        (← mkAppM ``HAppend.hAppend #[firstTraces, restTraces]) do
      saved.restore
      return none
    goal.assign (← mkAppM ``Steps.trans #[proof, rest])
    return some (some rest.mvarId!)
  else if type.isAppOfArity ``Step 5 then
    let args := type.getAppArgs
    unless (← isDefEq args[0]! model) && (← isDefEq args[1]! functionEntry) &&
        (← isDefEq args[2]! source) && (← allAssigned arguments) do
      saved.restore
      return none
    let trace ← instantiateMVars args[3]!
    let middle ← instantiateMVars args[4]!
    let restTraces ← mkFreshExprMVar (← inferType traces)
    let restType ← mkAppM ``Steps
      #[model, functionEntry, middle, restTraces, target]
    let rest ← mkFreshExprSyntheticOpaqueMVar restType (← goal.getTag)
    unless ← isDefEq traces (← mkAppM ``List.cons #[trace, restTraces]) do
      saved.restore
      return none
    goal.assign (← mkAppM ``Steps.cons #[proof, rest])
    return some (some rest.mvarId!)
  else
    saved.restore
    return none

/--
Replace the statement of the executing state `source`, whose arguments are
`args`, by `right` in the goal, using `proof : statement = right`. Return the
goal for the rewritten state.
-/
private def rewriteStatement (goal : MVarId)
    (model functionEntry source traces target : Expr) (args : Array Expr)
    (statement right proof : Expr) : MetaM MVarId := do
  let withStatement (statement : Expr) : MetaM Expr := do
    mkAppM ``Steps #[model, functionEntry,
      mkAppN source.getAppFn (args.set! 2 statement), traces, target]
  let rest ← mkFreshExprSyntheticOpaqueMVar (← withStatement right)
    (← goal.getTag)
  let motive ← withLocalDeclD `statement (← inferType statement)
    fun bound => do mkLambdaFVars #[bound] (← withStatement bound)
  goal.assign (← mkEqMPR (← mkCongrArg motive proof) rest)
  return rest.mvarId!

/--
Rewrite the statement of an executing state with a supplied equation
`statement = statement'` whose left side is the current statement.
-/
private def applyStatementFact (fact : Fact) (goal : MVarId) :
    MetaM (Option MVarId) := do
  let saved ← saveState
  let some (model, functionEntry, source, traces, target) ←
      stepsComponents? goal
    | return none
  let source ← whnfR (← instantiateMVars source)
  unless source.isAppOfArity ``State.executing 7 do return none
  let args := source.getAppArgs
  let statement := args[2]!
  let (proof, type, arguments) ← fact.instantiate
  let some (_, left, right) := (← instantiateMVars type).eq?
    | saved.restore; return none
  -- Only a statement with the same head as the equation's left side is
  -- unified with it, so that unrelated statements are never unfolded.
  let statement ← instantiateMVars statement
  unless (← instantiateMVars left).getAppFn.constName? ==
      statement.getAppFn.constName? do
    saved.restore
    return none
  unless (← isDefEq left statement) && (← allAssigned arguments) do
    saved.restore
    return none
  return some (← rewriteStatement goal model functionEntry source traces
    target args statement (← instantiateMVars right)
    (← instantiateMVars proof))

/-- Prove `statement ≠ .skip` when it reduces to another constructor. -/
private def proveNeSkipByCases (goal : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let (equality, goal) ← goal.intro1
    if (← goal.cases equality).isEmpty then return true
  catch _ => pure ()
  saved.restore
  return false

/--
A proof of `statement ≠ .skip` from the facts, the local hypotheses, or
constructor discrimination.
-/
private def proveNeSkip (premises hypotheses : Array Fact)
    (statement : Expr) : MetaM (Option Expr) := do
  let type ← mkAppM ``Ne #[statement, mkConst ``Clight.Statement.skip]
  let proof ← mkFreshExprMVar type
  if (← solvePremise premises hypotheses proof.mvarId!) ||
      (← proveNeSkipByCases proof.mvarId!) then
    return some (← instantiateMVars proof)
  return none

/-- The head and tail of a statement list that is, or reduces to, a cons. -/
private def listCons? (list : Expr) : MetaM (Option (Expr × Expr)) := do
  let list ← instantiateMVars list
  if list.isAppOfArity ``List.cons 3 then
    return some (list.getArg! 1, list.getArg! 2)
  -- Keep `(head :: rest) ++ suffix` readable as `head` and `rest ++ suffix`.
  if list.isAppOfArity ``HAppend.hAppend 6 then
    let left ← instantiateMVars (list.getArg! 4)
    if left.isAppOfArity ``List.cons 3 then
      return some (left.getArg! 1,
        ← mkAppM ``HAppend.hAppend #[left.getArg! 2, list.getArg! 5])
  let list ← whnfD list
  if list.isAppOfArity ``List.cons 3 then
    return some (list.getArg! 1, list.getArg! 2)
  return none

/--
Unfold the statement `sourceSeq (head :: tail)` of an executing state: it is
`head` when `tail` is empty, and `.sequence head (sourceSeq tail)` when
`head ≠ skip` and `sourceSeq tail ≠ skip` are proved by `proveNeSkip`.
-/
private def applySourceSeq (premises hypotheses : Array Fact)
    (goal : MVarId) :
    MetaM (Option MVarId) := do
  let saved ← saveState
  let some (model, functionEntry, source, traces, target) ←
      stepsComponents? goal
    | return none
  let source ← whnfR (← instantiateMVars source)
  unless source.isAppOfArity ``State.executing 7 do return none
  let args := source.getAppArgs
  let statement ← instantiateMVars args[2]!
  unless statement.isAppOfArity ``Clight.Statement.sourceSeq 1 do
    return none
  let some (head, tail) ← listCons? statement.appArg! | return none
  let unfolded : Option (Expr × Expr) ← do
    if (← whnfD tail).isAppOfArity ``List.nil 1 then
      pure (some (head,
        ← mkAppM ``Clight.Statement.sourceSeq_singleton #[head]))
    else
      let rest ← mkAppM ``Clight.Statement.sourceSeq #[tail]
      let some headProof ← proveNeSkip premises hypotheses head | pure none
      let some tailProof ← proveNeSkip premises hypotheses rest | pure none
      pure (some (← mkAppM ``Clight.Statement.sequence #[head, rest],
        ← mkAppM ``sourceSeq_cons_of_ne_skip #[headProof, tailProof]))
  let some (right, proof) := unfolded
    | saved.restore; return none
  let proof ← mkExpectedTypeHint proof (← mkEq statement right)
  return some (← rewriteStatement goal model functionEntry source traces
    target args statement right proof)

/-- The constructor name of `e` after weak-head normalization. -/
private def constructorName? (e : Expr) : MetaM (Option Name) := do
  let e ← whnfD (← instantiateMVars e)
  return e.getAppFn.constName?

/--
The `Step` constructors that may apply to `state`, in the order they are
tried. Transitions whose premises are not administrative are included; they
only fire when the supplied facts discharge those premises.
-/
private def candidates (state : Expr) : MetaM (List Name) := do
  let state ← whnfD (← instantiateMVars state)
  let args := state.getAppArgs
  match state.getAppFn.constName? with
  | some ``State.executing =>
      let statement := args[2]!
      let continuation := args[3]!
      match ← constructorName? statement with
      | some ``Clight.Statement.sequence => return [``Step.sequence]
      | some ``Clight.Statement.label => return [``Step.label]
      | some ``Clight.Statement.loop => return [``Step.loop]
      | some ``Clight.Statement.ifThenElse => return [``Step.ifThenElse]
      | some ``Clight.Statement.assign => return [``Step.assign]
      | some ``Clight.Statement.setTemp => return [``Step.setTemp]
      | some ``Clight.Statement.call => return [``Step.call]
      | some ``Clight.Statement.builtin => return [``Step.builtin]
      | some ``Clight.Statement.goto => return [``Step.goto]
      | some ``Clight.Statement.switch => return [``Step.switch]
      | some ``Clight.Statement.return =>
          return [``Step.returnSome, ``Step.returnNone]
      | some ``Clight.Statement.skip =>
          match ← constructorName? continuation with
          | some ``Continuation.sequence => return [``Step.skipSequence]
          | some ``Continuation.loopBody => return [``Step.skipLoopBody]
          | some ``Continuation.loopIncrement =>
              return [``Step.skipLoopIncrement]
          | some ``Continuation.switch => return [``Step.skipSwitch]
          | some ``Continuation.call | some ``Continuation.stop =>
              return [``Step.skipCall]
          | _ => return []
      | some ``Clight.Statement.break =>
          match ← constructorName? continuation with
          | some ``Continuation.sequence => return [``Step.breakSequence]
          | some ``Continuation.loopBody => return [``Step.breakLoopBody]
          | some ``Continuation.loopIncrement =>
              return [``Step.breakLoopIncrement]
          | some ``Continuation.switch => return [``Step.breakSwitch]
          | _ => return []
      | some ``Clight.Statement.continue =>
          match ← constructorName? continuation with
          | some ``Continuation.sequence => return [``Step.continueSequence]
          | some ``Continuation.loopBody => return [``Step.continueLoopBody]
          | some ``Continuation.switch => return [``Step.continueSwitch]
          | _ => return []
      | _ => return []
  | some ``State.calling =>
      match ← constructorName? args[1]! with
      | some ``Clight.Fundef.internal => return [``Step.internalFunction]
      | some ``Clight.Fundef.external => return [``Step.externalFunction]
      | _ => return []
  | some ``State.returning =>
      match ← constructorName? args[2]! with
      | some ``Continuation.call => return [``Step.returnState]
      | _ => return []
  | _ => return []

/-- Close the goal by `Steps.refl` if its source is its target. -/
private def closeByRefl (goal : MVarId) : MetaM Bool := do
  let saved ← saveState
  let some (model, functionEntry, source, _, _) ← stepsComponents? goal
    | return false
  try
    let proof ← mkAppOptM ``Steps.refl
      #[some model, some functionEntry, some source]
    if ← isDefEq (← inferType proof) (← goal.getType) then
      goal.assign proof
      return true
  catch _ => pure ()
  saved.restore
  return false

/-- Close the goal by reflexivity if its source is its (known) target. -/
private def tryRefl (goal : MVarId) : MetaM Bool := do
  let some (_, _, source, _, target) ← stepsComponents? goal
    | return false
  if (← instantiateMVars target).hasExprMVar then
    return false
  if (← constructorName? source) != (← constructorName? target) then
    return false
  closeByRefl goal

/--
Run administrative transitions from the goal's source state for at most
`fuel` steps. Return the remaining `Steps` goal, or `none` if it is closed.
-/
private partial def run
    (executions statements premises hypotheses : Array Fact)
    (goal : MVarId) (fuel : Nat) : MetaM (Option MVarId) := do
  let proceed (next : MVarId) :=
    run executions statements premises hypotheses next (fuel - 1)
  if fuel = 0 then return some goal
  if ← tryRefl goal then return none
  let some (_, _, source, _, target) ← stepsComponents? goal
    | return some goal
  let closeIfPossible := !(← instantiateMVars target).hasExprMVar
  for fact in executions do
    if let some next ← applyExecutionFact fact goal closeIfPossible then
      match next with
      | none => return none
      | some next => return ← proceed next
  for fact in statements do
    if let some next ← applyStatementFact fact goal then
      return ← proceed next
  if let some next ← applySourceSeq premises hypotheses goal then
    return ← proceed next
  for constructor in ← candidates source do
    if let some next ← applyStep premises hypotheses goal constructor then
      return ← proceed next
  -- No transition applies. A target left open by the caller is the
  -- current state.
  if (← instantiateMVars target).hasExprMVar then
    if ← closeByRefl goal then return none
  return some goal

/-- Elaborate one supplied fact, abstracting its unassigned holes. -/
private def elabFact (term : Term) : TacticM Fact := do
  let proof ← Term.withSynthesize <| Term.elabTerm term none
  let proof ← instantiateMVars proof
  let abstracted ← abstractMVars proof
  let proof :=
    if abstracted.paramNames.isEmpty then abstracted.expr else proof
  -- `abstractMVars` turns holes into leading lambdas, so their types become
  -- leading foralls that `Fact.instantiate` opens again.
  Fact.ofProof proof (← inferType proof)

private def isExecutionFact (fact : Fact) : MetaM Bool := do
  let (_, _, type) ← forallMetaTelescope fact.type
  let type ← whnfR (← instantiateMVars type)
  return type.isAppOfArity ``Steps 5 || type.isAppOfArity ``Step 5

private def isStatementFact (fact : Fact) : MetaM Bool := do
  let (_, _, type) ← forallMetaTelescope fact.type
  let some (sort, _, _) := (← instantiateMVars type).eq? | return false
  return (← whnfR sort).isConstOf ``Clight.Statement

/--
Unfold the definitions in a trace list until it is built from `List.cons`,
`List.nil`, `++` and lists that do not reduce. The result is definitionally
equal to the input.
-/
private partial def unfoldTraces (traces : Expr) : MetaM Expr := do
  let reduced ← whnfD traces
  if reduced.isAppOfArity ``List.cons 3 then
    return mkApp3 reduced.getAppFn (reduced.getArg! 0) (reduced.getArg! 1)
      (← unfoldTraces (reduced.getArg! 2))
  if reduced.isAppOfArity ``List.nil 1 then
    return reduced
  let append? : Option (Expr × Expr) :=
    if reduced.isAppOfArity ``HAppend.hAppend 6 then
      some (reduced.getArg! 4, reduced.getArg! 5)
    else if reduced.isAppOfArity ``Append.append 4 then
      some (reduced.getArg! 2, reduced.getArg! 3)
    else if reduced.isAppOfArity ``List.append 3 then
      some (reduced.getArg! 1, reduced.getArg! 2)
    else none
  if let some (left, right) := append? then
    return ← mkAppM ``HAppend.hAppend
      #[← unfoldTraces left, ← unfoldTraces right]
  return traces

/--
Close a trace equation `computed = expected`: first by `rfl`, then after
unfolding both sides with `unfoldTraces` and reassociating `++`.
-/
private def closeTraces (goal : MVarId) : TacticM (List MVarId) := do
  let saved ← saveState
  try
    goal.refl
    return []
  catch _ =>
    saved.restore
  let saved ← saveState
  try
    let some (_, left, right) := (← instantiateMVars (← goal.getType)).eq?
      | return [goal]
    let unfolded ← goal.withContext do
      mkEq (← unfoldTraces left) (← unfoldTraces right)
    let goal' ← goal.change unfolded
    setGoals [goal']
    evalTactic (← `(tactic|
      simp only [List.cons_append, List.nil_append, List.append_assoc,
        List.append_nil, List.singleton_append]))
    match ← getUnsolvedGoals with
    | [] => return []
    | _ =>
        saved.restore
        return [goal]
  catch _ =>
    saved.restore
    return [goal]

/--
`clight_steps [h₁, …, hₙ]` proves a goal
`ClightSemantics.Steps model functionEntry source traces target` by running
deterministic administrative transitions from `source`:

* `sequence`, `skip` out of a sequence, loop body or increment, or switch,
  `break` and `continue`, `label`, `loop`, and the return into a caller are
  taken directly;
* `if` is taken when the condition's evaluation and its boolean value are
  available, and the branch selected by that value is entered;
* `assign`, `setTemp`, `call`, `builtin`, `return`, `skip` out of a call,
  `goto`, `switch`, function entry and external calls are taken only when
  every premise of the transition is proved by one of the `hᵢ`, a local
  hypothesis, or a `@[clight_step]` fact (by default: constants, a read of
  the temporary that was just set, the empty argument list, call
  continuations, and the function type of an external fundef), or, for the
  function type of a fundef, by computation;
* a supplied `Steps` or `Step` fact whose source is the current state is used
  as a block of transitions, so callee bodies and helper executions proved
  elsewhere are spliced in;
* a supplied equation `statement = statement'` whose left side is the
  current statement, such as a function body equation, replaces it;
* a source sequence `sourceSeq (s :: rest)` is entered as `s` when `rest` is
  empty, and as `.sequence s (sourceSeq rest)` when `s ≠ skip` and
  `sourceSeq rest ≠ skip` are proved by one of the `hᵢ`, a local hypothesis,
  or because the statement is a constructor other than `skip`.

Execution stops when the current state is the target, or when no transition
applies. The tactic then leaves that `Steps` goal open, so an unsupported
evaluation, an allocation, a deallocation or an external call whose witness
is missing stays visible. If `traces` was not a metavariable, the traces of
the constructed execution are compared with it in a last goal. That goal is
closed when the two lists agree after unfolding definitions and reassociating
`++`, and is left open otherwise.
-/
syntax (name := clightSteps) "clight_steps" (" [" term,* "]")? : tactic

/-- Runs `clight_steps [h₁, …, hₙ]` on the main goal: sorts the supplied facts into executions,
statement equations and premises, adds the `@[clight_step]` facts to the premises, and calls `run`
with fuel 1000 (one unit per transition, supplied execution or statement rewrite). When the goal's
traces are not a metavariable, it proves the goal by `Steps.of_traces_eq` from a run with fresh
traces and an equation of those traces with the goal's, which `closeTraces` tries to close when the
run closed its goal. -/
@[tactic clightSteps, no_expose] def evalClightSteps : Tactic := fun stx => do
  match stx with
  | `(tactic| clight_steps $[[$terms,*]]?) =>
      let goal ← getMainGoal
      let others := (← getUnsolvedGoals).drop 1
      goal.withContext do
        let terms : Array Term := terms.map (·.getElems) |>.getD #[]
        let supplied ← terms.mapM elabFact
        let administrative ← (← labelled `clight_step).mapM fun name => do
          let proof ← mkConstWithFreshMVarLevels name
          Fact.ofProof proof (← inferType proof)
        let hypotheses ← localHypotheses
        let mut executions := #[]
        let mut statements := #[]
        let mut premises := #[]
        for fact in supplied do
          if ← isExecutionFact fact then executions := executions.push fact
          else if ← isStatementFact fact then
            statements := statements.push fact
          else premises := premises.push fact
        premises := premises ++ administrative
        let some (_, _, _, traces, _) ← stepsComponents? goal
          | throwError "clight_steps: the goal is not a Clight `Steps` goal"
        if (← instantiateMVars traces).isMVar then
          let rest ← run executions statements premises hypotheses goal 1000
          setGoals (rest.toList ++ others)
        else
          -- Generalize the traces, run, and compare them at the end.
          let tracesType ← inferType traces
          let freshTraces ← mkFreshExprMVar tracesType
          let some (model, functionEntry, source, _, target) ←
              stepsComponents? goal
            | throwError "clight_steps: the goal is not a Clight `Steps` goal"
          let runType ← mkAppM ``Steps
            #[model, functionEntry, source, freshTraces, target]
          let runGoal ← mkFreshExprSyntheticOpaqueMVar runType (← goal.getTag)
          let equalityType ← mkEq freshTraces traces
          let equalityGoal ← mkFreshExprSyntheticOpaqueMVar equalityType
          goal.assign (← mkAppM ``Steps.of_traces_eq #[runGoal, equalityGoal])
          let rest ← run executions statements premises hypotheses
            runGoal.mvarId! 1000
          let traceGoals ←
            if rest.isNone then closeTraces equalityGoal.mvarId!
            else pure [equalityGoal.mvarId!]
          setGoals (rest.toList ++ traceGoals ++ others)
  | _ => throwUnsupportedSyntax

end

end CertiLean.Tactic.ClightSteps
