/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Diagnostics

/-!
# The labels of a Clight body for the derivations of `certify`

The search for the statement at a label of a body, as `ClightSemantics.findLabel` finds it
(`ClosureRoute.labeled?`, `ClosureRoute.labeledInCases`), which the closure route
(`ClosureRoute.plainFrom`) and the call route (`Calls.callsReturnFrom`) read for the premise
`hfind` of `CallsReturn.goto`, and the test of whether a statement contains a `goto` to a label
(`Calls.jumpsTo`), by which the call route rejects a `goto` into the statement of its own label
(a loop, such as the `goto _start` of a tail self call) instead of unfolding it without end.
These are meta-level functions: the kernel checks the `CallsReturn` derivations they build.
-/

namespace LeanCodegen.Tactic.Codegen.ClosureRoute

open Lean Meta
open LeanCodegen.CompCert.V318

mutual

/-- The statement at the label `label` in `statement` (the term `statementE`) followed by the
statements `pending` (with their terms), and the statements after it, as `findLabel` finds them
from the continuation of `pending`: through sequences, branches and labels, `none` when
`statement` has no label `label`. A label `label` in a loop or a switch is rejected: its
continuation is not one of statements. -/
partial def labeled? (label : Clight.Ident) (statement : Clight.Statement) (statementE : Expr)
    (pending : List (Clight.Statement × Expr)) :
    MetaM (Option (Clight.Statement × Expr × List (Clight.Statement × Expr))) := do
  match statement with
  | .sequence first second =>
    if let some found ← labeled? label first (statementE.getArg! 0)
        ((second, statementE.getArg! 1) :: pending) then
      return some found
    labeled? label second (statementE.getArg! 1) pending
  | .ifThenElse _ thenBranch elseBranch =>
    if let some found ← labeled? label thenBranch (statementE.getArg! 1) pending then
      return some found
    labeled? label elseBranch (statementE.getArg! 2) pending
  | .label candidate body =>
    if candidate == label then return some (body, statementE.getArg! 1, pending)
    labeled? label body (statementE.getArg! 1) pending
  | .loop body increment =>
    if (← labeled? label body (statementE.getArg! 0) []).isSome ||
        (← labeled? label increment (statementE.getArg! 1) []).isSome then
      throwError "the label {identifierText label} of a goto is in a loop"
    return none
  | .switch _ cases =>
    if ← labeledInCases label cases (statementE.getArg! 1) then
      throwError "the label {identifierText label} of a goto is in a switch"
    return none
  | _ => return none

/-- Whether a case of the labeled statements `cases` (the term `casesE`) has the label `label`. -/
partial def labeledInCases (label : Clight.Ident) (cases : Clight.LabeledStatements)
    (casesE : Expr) : MetaM Bool := do
  match cases with
  | .nil => return false
  | .cons _ statement tail =>
    if (← labeled? label statement (casesE.getArg! 1) []).isSome then return true
    labeledInCases label tail (casesE.getArg! 2)

end

end LeanCodegen.Tactic.Codegen.ClosureRoute

namespace LeanCodegen.Tactic.Codegen.Calls

open LeanCodegen.CompCert.V318

mutual

/-- Whether the statement `statement` contains a `goto label`, in any of its sub-statements (the
cases of a switch included). -/
def jumpsTo (label : Clight.Ident) : Clight.Statement → Bool
  | .goto name => name == label
  | .sequence first second => jumpsTo label first || jumpsTo label second
  | .ifThenElse _ thenBranch elseBranch => jumpsTo label thenBranch || jumpsTo label elseBranch
  | .loop body increment => jumpsTo label body || jumpsTo label increment
  | .switch _ cases => jumpsToInCases label cases
  | .label _ body => jumpsTo label body
  | _ => false

/-- Whether a case of the labeled statements `cases` contains a `goto label` (`jumpsTo`). -/
def jumpsToInCases (label : Clight.Ident) : Clight.LabeledStatements → Bool
  | .nil => false
  | .cons _ statement tail => jumpsTo label statement || jumpsToInCases label tail

end

end LeanCodegen.Tactic.Codegen.Calls
