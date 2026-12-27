/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation

/-!
# The errors that a decision goes on without

`certify` tries many routes and claims for a function and goes on when one fails. `stepFails` records such an
error in the list `droppedSteps`, which certify opens for a function and writes into its report (the field
`dropped`, docs/COVERAGE.md), and `noteDropped` a reason that is no exception. `noteOtherForm` records a claim that a
step does not take because of its form. `kernelEqual` is a conversion of the kernel that records its error. A recorded
reason is short and on one line (`shortReason`), and the terms of an error are in outline (`outlineText`). A check that
the kernel evaluates to `false` has a reason of its own (`falseCheck?`).

This module is below `CertiLean.EndToEnd`, so that the proofs of the claims there can use it. A claim that a limit
stopped is in a list of its own too (`noteStopped`, CertiLean/Tactic/Certify/CheckedDecl.lean).
-/

public section

namespace CertiLean.Tactic.Certify

open Lean

/-- The steps that ended with an error in the decisions on one function and that these decisions went on
without, by thread (`IO.getTID`): the theorem or the step, and the error. `lake exe certify` opens the list
of a function (`collectDropped`) and takes it for the report (`takeDropped`). Without an open list, as in
the command `certilean`, nothing is kept. -/
initialize droppedSteps : IO.Ref (Std.HashMap UInt64 (Array (Name × String))) ← IO.mkRef {}

/-- Open the list `droppedSteps` of this thread, empty. -/
def collectDropped : BaseIO Unit := do
  let thread ← IO.getTID
  droppedSteps.modify (·.insert thread #[])

/-- The list `droppedSteps` of this thread since `collectDropped`, which ends here. -/
def takeDropped : BaseIO (Array (Name × String)) := do
  let thread ← IO.getTID
  droppedSteps.modifyGet fun all => (all.getD thread #[], all.erase thread)

/-- The most characters that a reason in the list `droppedSteps` has, without the marks of a cut. -/
def reasonLength : Nat := 600

/-- `reason` as the list `droppedSteps` has it: on one line, and of a long one `reasonLength` characters. The
two types of a mismatch come after the whole term, so each of the three parts of such a text is cut to its
share of them. A short part leaves the rest of its share to the others. -/
def shortReason (reason : String) : String :=
  let line := " ".intercalate ((reason.splitOn "\n").map (·.trimAscii.toString))
  if line.length ≤ reasonLength then line else
    let parts := [" argument has type ", " but function has type ", " but it is expected to have type "].foldl
      (init := [line]) fun parts words => parts.flatMap fun part =>
        match part.splitOn words with
        | first :: rest@(_ :: _) => [first, words.trimAscii.toString ++ " " ++ words.intercalate rest]
        | _ => [part]
    let share := reasonLength / parts.length
    let rest := (parts.map (share - ·.length)).sum / max 1 (parts.filter (share < ·.length)).length
    " ".intercalate (parts.map fun part =>
      if part.length ≤ share + rest then part else (part.take (share + rest)).toString ++ "…")

/-- Record in an open list `droppedSteps`, once, that `step` ended with `reason` and that the decision goes
on without it. `step` is the name of a theorem. A step that is for no theorem of its own has a name in
words below the namespace of the certificate, such as `f.certified.«counted route»`. -/
def noteDropped (step : Name) (reason : String) : BaseIO Unit := do
  let thread ← IO.getTID
  droppedSteps.modify (·.modify thread fun steps =>
    let entry := (step, shortReason reason)
    if steps.contains entry then steps else steps.push entry)

/-- `e` with the text `⋯` for each part that is `levels` levels deep in it, when `e` has 255 levels or more
(`Expr.approxDepth` counts no further). The printer goes through a whole term before it leaves out a part, and it fails
at one with more levels than its limit of recursion, which no option changes (`PPContext.runCoreM`). A list of all
functions of a module can be such a term. -/
private def shallow : (levels : Nat) → (e : Expr) → StateM (Std.HashMap (Expr × Nat) Expr) Expr
  | 0, e => return if e.approxDepth < 255 then e else mkStrLit "⋯"
  | levels + 1, e => do
    if e.approxDepth < 255 then return e
    if let some done := (← get)[(e, levels)]? then return done
    let done ← e.traverseChildren (shallow levels)
    modify (·.insert (e, levels) done)
    return done

/-- `message` with other options in each of its contexts, and with `print` of the printer of terms in its place. -/
private partial def withPrinter (options : Options → Options)
    (print : (PPContext → Expr → IO FormatWithInfos) → PPContext → Expr → IO FormatWithInfos) :
    MessageData → MessageData
  | .withContext context message =>
    let env := ppExt.modifyState context.env (asyncMode := .local) fun printer =>
      -- Preserve the original printer for terms that are rendered again after collection.
      { printer with
        ppExprWithInfos := fun pp e => print printer.ppExprWithInfos { pp with env := context.env } e }
    .withContext { context with env, opts := options context.opts } (withPrinter options print message)
  | .withNamingContext context message => .withNamingContext context (withPrinter options print message)
  | .ofOriginatingSyntax stx message => .ofOriginatingSyntax stx (withPrinter options print message)
  | .tagged tag message => .tagged tag (withPrinter options print message)
  | .nest indent message => .nest indent (withPrinter options print message)
  | .group message => .group (withPrinter options print message)
  | .compose first second => .compose (withPrinter options print first) (withPrinter options print second)
  | message => message

/-- `message` with each of its terms in outline: `⋯` stands for what is more than `depth` levels deep
(`pp.deepTerms.threshold`), and at most 1000 subterms are printed (`pp.maxSteps`). The printer gets a term without the
parts that are far below the outline (`shallow`). -/
private def outline (depth : Nat) : MessageData → MessageData :=
  withPrinter
    (fun options => pp.maxSteps.set (pp.deepTerms.threshold.set (pp.deepTerms.set options false) depth) 1000)
    fun print context e => print context ((shallow 100 e).run' {})

/-- The terms in the text of `message` in their order, each with the context that it is printed in. -/
private def termsOf (message : MessageData) : BaseIO (Array (PPContext × Expr)) := do
  let terms ← IO.mkRef #[]
  discard <| (withPrinter id (fun _ context e => do
    terms.modify (·.push (context, e))
    return Format.nil) message).toString
  terms.get

/-- The text of `message` in `outline`, three levels deep, or fewer when it would have more than
`reasonLength` characters. An outline with fewer levels still shows the form of each type, and a text that is
cut does not. -/
private def outlineText (message : MessageData) : BaseIO String := do
  let mut text := ""
  for depth in [3, 2, 1] do
    text ← (outline depth message).toString
    if text.length ≤ reasonLength then break
  return text

/-- A kernel-checkable refutation of a Boolean test. Match the binders of the proposed proof
against those of the statement, so a wrong parameter type remains a reported proof error. -/
private def refutation? (goal : Expr) (provided : Expr) : Option (Expr × Expr) :=
  match goal, provided.consumeMData with
  | .mdata _ statement, given => refutation? statement given
  | .forallE binder domain body info, .forallE _ supplied rest _ => do
    guard (domain == supplied)
    let (type, proof) ← refutation? body rest
    return (.forallE binder domain type info, .lam binder domain proof info)
  | .app (.app (.app eq@(.const ``Eq _) bool@(.const ``Bool _)) check) (.const ``Bool.true _),
    .app (.app (.app (.const ``Eq _) (.const ``Bool _)) (.const ``Bool.true _)) (.const ``Bool.true _) =>
    let no := mkConst ``Bool.false
    some (mkApp3 eq bool check no, mkApp2 (mkConst ``Eq.refl [1]) bool no)
  | _, _ => none

/-- The reason of `error` when the kernel refused `Eq.refl true` as the proof of a check because it evaluates the check
to `false`, with the words that stand before the error of the kernel. That is an answer about the function and no fault of
certify. The kernel gives the same mismatch of types for a check that it cannot evaluate, such as one with an opaque
constant, and for a proof in the wrong place. So this reason needs that the kernel accepts `Eq.refl false` for the same
check, within the limit of steps that the first evaluation had. The second evaluation takes no heartbeats from the
decision. -/
def falseCheck? (error : Exception) : BaseIO (Option String) := do
  -- A mismatch at a declaration has the given type and the wanted one. One at an application has the application first,
  -- and in place of the wanted type the one of the function, whose first premise is the wanted type.
  let some (context, given, wanted) := (match (← termsOf error.toMessageData).toList with
    | [(context, given), (_, wanted)] | [_, (context, given), (_, .forallE _ wanted _ _)] => some (context, given, wanted)
    | _ => none)
    | return none
  let some (type, proof) := refutation? wanted given | return none
  let start ← IO.getNumHeartbeats
  let variables := context.lctx.getFVars
  let type := context.lctx.mkForall variables type
  let decl := .thmDecl {
    name := `certified.falseCheck, levelParams := (collectLevelParams {} type).params.toList, type
    value := context.lctx.mkLambda variables proof }
  EndToEnd.restartSteps
  let answer := context.env.toKernelEnv.addDeclCore (Core.getMaxHeartbeats context.opts).toUSize
    (maxRecDepth.get context.opts).toUSize decl none
  let reason? ← match answer with
    | .error _ => pure none
    | .ok _ => do
      let before := ((← outlineText error.toMessageData).splitOn "(kernel) ").headD ""
      let check ← outlineText (.withContext { context with mctx := {} } wanted)
      pure (some s!"{before}the kernel evaluates a check to `false`: {check}")
  IO.setNumHeartbeats start
  return reason?

/-- `noteDropped` at an exception. The text is made only for an open list. An error of the kernel can have
all tables of a module, so it is an outline (`outlineText`), which costs little, and a check that is `false` has its own
reason (`falseCheck?`). The text takes no heartbeats from the decision, whose limits so are those without the list. -/
def noteError (step : Name) (error : Exception) : BaseIO Unit := do
  if (← droppedSteps.get).contains (← IO.getTID) then
    let start ← IO.getNumHeartbeats
    noteDropped step (← (← falseCheck? error).getDM (outlineText error.toMessageData))
    IO.setNumHeartbeats start

/-- What a decision does when `step` fails with `error` and it goes on another way: with the next route, the
next form of a claim, or the same check in smaller parts. The report gets the error (`noteDropped`), also
when the theorem exists in the end, since the next form can be weaker. -/
def stepFails (step : Name) (error : Exception) : CoreM Unit := do
  trace[CertiLean.kernel] "{step} fails: {error.toMessageData}"
  noteError step error

/-- The form of the statement, the proof or the runtime `e` in a recorded reason: the constant at its head, below the
leading binders and without its namespace, and the number of its arguments. -/
private def headText (e : Expr) : String :=
  let body := e.consumeMData.getForallBody.consumeMData.getLambdaBody.consumeMData
  let head := match body.getAppFn.consumeMData with
    | .const (.str _ name) _ => name
    | head => head.ctorName
  s!"{head} with {body.getAppNumArgs} arguments"

/-- What `step` does when `what`, a theorem, its proof or its runtime, is there but as `found`, in a form that `step`
has no rule for. At a head in `known`, the other forms that `what` has, this is an ordinary answer about the function.
Any other form is new, or it is that of the step itself with other arguments, and the claims of the step would be lost
without a word: the report gets the form. A function that has no `what` has nothing to record. -/
def noteOtherForm (step : Name) (what : String) (found : Expr) (known : List Name := []) : CoreM Unit := do
  let body := found.consumeMData.getForallBody.consumeMData.getLambdaBody.consumeMData
  unless known.any body.isAppOf do
    let reason := s!"{what} has another form: {headText found}"
    trace[CertiLean.kernel] "{step} fails: {reason}"
    noteDropped step reason

/-- Whether the kernel finds `a` and `b` equal by definition. When it stops with an error, which is mostly a
limit, the answer is `otherwise`, and the report gets the error for `step` (`stepFails`). -/
def kernelEqual (step : Name) (a b : Expr) (otherwise : Bool := false) : Meta.MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok equal => return equal
  | .error error =>
    if error matches .interrupted then throwInterruptException
    stepFails step (.error .missing (error.toMessageData (← getOptions)))
    return otherwise

end CertiLean.Tactic.Certify
