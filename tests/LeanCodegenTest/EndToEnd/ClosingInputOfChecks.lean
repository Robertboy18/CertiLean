/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.CallChain.Mid
import LeanCodegen.EndToEnd.Closing.GroundConstructor
import LeanCodegen.EndToEnd.Closing.GroundLiteral
import LeanCodegen.EndToEnd.Closing.GroundString
import LeanCodegen.EndToEnd.Closing.Wrapper
import LeanCodegen.EndToEnd.Closing.Once
import LeanCodegen.EndToEnd.Closing.OnceCold
import LeanCodegen.EndToEnd.Closing.ShapedLinked
import LeanCodegen.EndToEnd.Closing.ShapedModule
import LeanCodegen.EndToEnd.Closing.Module
import LeanCodegen.EndToEnd.Closing.Counted
import LeanCodegen.Runtime.Contract.Closing
import LeanCodegen.Runtime.Contract.Header
import LeanCodegen.Source.Claim.ImageCall
import LeanCodegen.Source.Claim.ImmediateCall
import LeanCodegenTest.Codegen.CountedPap

/-!
# The former statements over `Closing.Input`, at `Closing.Input.ofChecks`

The program of a `Closing.Input` is checked against `Closing.Input.header`, so every declaration
whose statement passes through `input.programCertificate` or `input.program` mentions
`input.header` where its former statement mentioned the header of
`Config.lp64WithFacts input.inlineClosure`. The former inputs are the inputs
`Closing.Input.ofChecks recording evaluation inlineClosure valid checks index index_lt` (its
arguments are the old fields, in their order).

`#old_statements` states, for each declaration, the declaration with every `Closing.Input.header x`
replaced by the header of `Config.lp64WithFacts x.inlineClosure` (the else branch of
`Closing.Input.header`), and with its first binder of type `Closing.Input`, if it has one,
instantiated by `Closing.Input.ofChecks` of the old fields, for every value of them; the statement
is built from the current declaration, so it is not compared with the former text here
(`ClosingInputFrozen.lean` compares the frozen texts). (`CallChain.topReady` has no
such binder: it is about `topInput`, whose `filtered` is `false`.) The kernel checks it, proved by
the declaration itself (a definition whose type ends in a sort, a predicate, is stated as the
equation of its body), without adding it to the environment, like an `example`. `#filtered_rejected`
is the negative test: with the filtered header (the then branch) instead, the kernel rejects three
of them.
The tests `tests/LeanCodegenTest/EndToEnd/ClosingInput.lean` state the others (the fields,
`header_mem`, `bodyCertificate`, `definedCertificate`, `definedProgram`, `mem_definedProgram`).

Scope: every value of the old fields; the declarations listed below, which are the statements over
`Closing.Input` whose text changed with `Closing.Input.header`.
-/

open Lean Meta Elab Command
open LeanCodegen.EndToEnd

namespace LeanCodegenTest.ClosingInputOfChecks

/-- Instantiate the first binder of type `Closing.Input` of a dependent arrow by `value`: the
instance and the number of binders before it, or `none` without such a binder. -/
partial def instantiateInput (value : Expr) : Expr → Option (Expr × Nat)
  | .forallE n t b bi =>
    if t.isConstOf ``Closing.Input then some (b.instantiate1 value, 0)
    else (instantiateInput value b).map fun (b', k) => (.forallE n t b' bi, k + 1)
  | _ => none

/-- Replace every `Closing.Input.header x` by branch `branch` of the `bif` of its definition at `x`
(3: the header of `Config.lp64WithFacts x.inlineClosure`; 2: its filtered header). -/
def unheader (branch : Nat) (e : Expr) : MetaM Expr := do
  let some headerValue := (← getConstInfo ``Closing.Input.header).value?
    | throwError "`Closing.Input.header` has no value"
  return e.replace fun s =>
    if s.isAppOfArity ``Closing.Input.header 1 then
      (headerValue.beta #[s.appArg!]).getAppArgs[branch]?
    else none

/-- The former statement of `name`: at `Closing.Input.ofChecks` of the old fields for its
first binder of type `Closing.Input` (if it has one), with `unheader branch`; checked by the kernel
(the environment is not changed). -/
def checkOldStatement (branch : Nat) (name : Name) : MetaM Unit := do
  let info ← getConstInfo name
  let levels := info.levelParams.map Level.param
  let ofChecks ← getConstInfo ``Closing.Input.ofChecks
  forallTelescope ofChecks.type fun fields _ => do
    let input := mkAppN (mkConst ``Closing.Input.ofChecks) fields
    let (fields, atInput, applied, args) ← match instantiateInput input info.type with
      | some (atInput, before) => do
        let applied ← forallBoundedTelescope info.type (some before) fun pre _ =>
          mkLambdaFVars pre (mkAppN (mkConst name levels) (pre.push input))
        pure (fields, atInput, applied, fun (xs : Array Expr) =>
          xs.extract 0 before ++ #[input] ++ xs.extract before xs.size)
      | none => pure (#[], info.type, mkConst name levels, id)
    let sortValued ← forallTelescope atInput fun _ body => return body.isSort
    let (statement, proof) ← if sortValued then
        let some value := info.value? | throwError "no value"
        forallTelescope atInput fun xs _ => do
          let lhs := mkAppN applied xs
          let rhs ← unheader branch
            ((value.instantiateLevelParams info.levelParams levels).beta (args xs))
          return (← mkForallFVars xs (← mkEq lhs rhs), ← mkLambdaFVars xs (← mkEqRefl lhs))
      else pure (← unheader branch atInput, applied)
    unless sortValued || statement != atInput do throwError "no `Closing.Input.header` to replace"
    let statement ← mkForallFVars fields statement
    let proof ← mkLambdaFVars fields proof
    let declName := `LeanCodegenTest.ClosingInputOfChecks.check ++ name
    let decl : Declaration := if ← isProp statement then
        .thmDecl
          { name := declName, levelParams := info.levelParams, type := statement
            value := proof, all := [declName] }
      else
        .defnDecl
          { name := declName, levelParams := info.levelParams, type := statement
            value := proof, hints := .opaque, safety := .safe, all := [declName] }
    -- the kernel, synchronously (`addDecl` may check a theorem in a task and only log its error)
    let ctx ← readThe Core.Context
    match (← getEnv).addDeclCore ctx.maxHeartbeats.toUSize ctx.maxRecDepth.toUSize decl none with
    | .ok _ => pure ()
    | .error e => throwKernelException e

/-- `#old_statements n₁ n₂ ...`: for each declaration, the kernel checks the statement that
`checkOldStatement 3` builds from the type of the CURRENT declaration (its first binder of type
`Closing.Input` at `Closing.Input.ofChecks` of the old fields, every `Closing.Input.header x`
replaced by the header of `Config.lp64WithFacts x.inlineClosure`), proved by the declaration, and
the command reports the number checked. It does not compare that statement with the former text
of the declaration: `ClosingInputFrozen.lean` (`#frozen_check`) does that. -/
elab "#old_statements " names:ident* : command => liftTermElabM do
  let mut failed : Array MessageData := #[]
  for n in names do
    let name ← realizeGlobalConstNoOverloadWithInfo n
    try checkOldStatement 3 name
    catch e => failed := failed.push m!"{name}: {e.toMessageData}"
  logInfo m!"checked {names.size - failed.size} former statements at Closing.Input.ofChecks"
  unless failed.isEmpty do throwError MessageData.joinSep failed.toList "\n"

/-- `#filtered_rejected n₁ n₂ ...`: the negative test. With the filtered header in place of the
header (`unheader 2`) the kernel rejects each statement at `Closing.Input.ofChecks`: the check of
`#old_statements` is not vacuous. -/
elab "#filtered_rejected " names:ident* : command => liftTermElabM do
  for n in names do
    let name ← realizeGlobalConstNoOverloadWithInfo n
    let rejected ← try checkOldStatement 2 name; pure false catch _ => pure true
    unless rejected do throwError "{name}: accepted at the filtered header"
  logInfo m!"rejected {names.size} statements at the filtered header"

/-- info: checked 47 former statements at Closing.Input.ofChecks -/
#guard_msgs in
#old_statements
  LeanCodegen.EndToEnd.CallChain.topReady
  LeanCodegen.EndToEnd.Closing.moduleCallRefines
  LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked
  LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked_at
  LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines
  LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefinesAt_linked
  LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines_linked
  LeanCodegen.EndToEnd.Closing.Input.BodyReady
  LeanCodegen.EndToEnd.Closing.Input.findSymbol_pointerTarget
  LeanCodegen.EndToEnd.Closing.Input.of_constructorLiteralCheck
  LeanCodegen.EndToEnd.Closing.Input.of_groundReadCheck
  LeanCodegen.EndToEnd.Closing.Input.of_groundStringCheck
  LeanCodegen.EndToEnd.Closing.Input.programCertificate
  LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped
  LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_linked
  LeanCodegen.EndToEnd.Closing.Input.shapedModuleCallRefines_of_validateShaped
  LeanCodegen.EndToEnd.Closing.Input.wrapperCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefine
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefines_linked
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines_linked
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.exists_countedCallee
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRuns
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorObjects
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundInitialRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundLinkedCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRuns
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.headerContractCallRefines_linked
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdReadsCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_images
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates
  LeanCodegen.EndToEnd.Closing.Input.CalleeReady.bodiesRefine
  LeanCodegen.EndToEnd.Closing.Input.CalleeReady.entryCountedRefines
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_linked
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee
  LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract

/-- info: rejected 3 statements at the filtered header -/
#guard_msgs in
#filtered_rejected
  LeanCodegen.EndToEnd.Closing.Input.programCertificate
  LeanCodegen.EndToEnd.Closing.moduleCallRefines
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundCallRefines

-- The test `CountedPapTests.addTo_bodyReady`: its input `addTo.codegen.input` is a
-- `Closing.Input.ofChecks`.
/-- info: checked 1 former statements at Closing.Input.ofChecks -/
#guard_msgs in
#old_statements LeanCodegen.Tactic.CountedPapTests.addTo_bodyReady

end LeanCodegenTest.ClosingInputOfChecks
