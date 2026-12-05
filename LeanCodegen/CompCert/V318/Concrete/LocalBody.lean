/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Concrete.Memory.Locals
import LeanCodegen.CompCert.V318.Semantics.Steps

/-!
# Clight functions that write only their own locals

`Clight.Statement.writesOnlyLocals names statement` checks that `statement` makes no call, uses no
builtin, and assigns only to the variables `names` (the l-value of every assignment is a variable
of `names`); it is computed, so the kernel decides it for a concrete function body.

`Concrete.ReturnsPreservingBlocks program runtime function` says that every run of `function` in
the concrete Clight model, called with the continuation `stop` from a memory `memory`, that
reaches a return state returns with the continuation `stop` in a memory that preserves every
block valid in `memory` (`Memory.State.PreservesExistingBlocks`).
`returnsPreservingBlocks_of_writesOnlyLocals` proves it for every function whose body writes
only its parameters and variables: their blocks are allocated fresh at function entry, so the
assignments and the final deallocation touch no block of the calling memory. The proof is an
invariant (`LocalRun`) of the states such a run passes through.
-/

namespace LeanCodegen.CompCert.V318.Clight

mutual

/-- The statement makes no call, uses no builtin, and assigns only to variables in `names`. -/
def Statement.writesOnlyLocals (names : List Ident) : Statement → Bool
  | .skip => true
  | .assign (.variable identifier _) _ => decide (identifier ∈ names)
  | .assign _ _ => false
  | .setTemp _ _ => true
  | .call _ _ _ => false
  | .builtin _ _ _ _ => false
  | .sequence first second => first.writesOnlyLocals names && second.writesOnlyLocals names
  | .ifThenElse _ thenBranch elseBranch =>
      thenBranch.writesOnlyLocals names && elseBranch.writesOnlyLocals names
  | .loop body increment => body.writesOnlyLocals names && increment.writesOnlyLocals names
  | .break => true
  | .continue => true
  | .return _ => true
  | .switch _ statements => LabeledStatements.writesOnlyLocals names statements
  | .label _ body => body.writesOnlyLocals names
  | .goto _ => true

/-- Every alternative writes only variables in `names` (`Statement.writesOnlyLocals`). -/
def LabeledStatements.writesOnlyLocals (names : List Ident) : LabeledStatements → Bool
  | .nil => true
  | .cons _ statement tail =>
      statement.writesOnlyLocals names && LabeledStatements.writesOnlyLocals names tail

end

end LeanCodegen.CompCert.V318.Clight

namespace LeanCodegen.CompCert.V318.ClightSemantics

open LeanCodegen.CompCert.V318

/-- The continuation is `stop` under frames of statements, loops and switches that write only
variables in `names`. -/
inductive Continuation.WritesOnlyLocals {model : Model} (names : List Clight.Ident) :
    Continuation model → Prop
  | stop : Continuation.WritesOnlyLocals names .stop
  | sequence {next : Clight.Statement} {continuation : Continuation model} :
      next.writesOnlyLocals names = true → continuation.WritesOnlyLocals names →
        (Continuation.sequence next continuation).WritesOnlyLocals names
  | loopBody {body increment : Clight.Statement} {continuation : Continuation model} :
      body.writesOnlyLocals names = true → increment.writesOnlyLocals names = true →
        continuation.WritesOnlyLocals names →
        (Continuation.loopBody body increment continuation).WritesOnlyLocals names
  | loopIncrement {body increment : Clight.Statement} {continuation : Continuation model} :
      body.writesOnlyLocals names = true → increment.writesOnlyLocals names = true →
        continuation.WritesOnlyLocals names →
        (Continuation.loopIncrement body increment continuation).WritesOnlyLocals names
  | switch {continuation : Continuation model} :
      continuation.WritesOnlyLocals names →
        (Continuation.switch continuation).WritesOnlyLocals names

namespace Continuation.WritesOnlyLocals

variable {model : Model} {names : List Clight.Ident}

/-- Such a continuation returns to `stop`. -/
theorem callContinuation_eq {continuation : Continuation model}
    (local_ : continuation.WritesOnlyLocals names) : continuation.callContinuation = .stop := by
  induction local_ with
  | stop => rfl
  | sequence _ _ ih => exact ih
  | loopBody _ _ _ ih => exact ih
  | loopIncrement _ _ _ ih => exact ih
  | switch _ ih => exact ih

/-- Such a continuation that is a call continuation is `stop`. -/
theorem eq_stop_of_isCall {continuation : Continuation model}
    (local_ : continuation.WritesOnlyLocals names) (call : continuation.IsCall) :
    continuation = .stop := by
  cases local_ <;> first | rfl | exact call.elim

end Continuation.WritesOnlyLocals

/-- The statement of a list of alternatives writes only variables in `names` when they do. -/
theorem sequenceOfLabeledStatements_writesOnlyLocals {names : List Clight.Ident} :
    {statements : Clight.LabeledStatements} →
      statements.writesOnlyLocals names = true →
        (sequenceOfLabeledStatements statements).writesOnlyLocals names = true
  | .nil, _ => rfl
  | .cons _ statement tail, local_ => by
      simp only [Clight.LabeledStatements.writesOnlyLocals, Bool.and_eq_true] at local_
      simp only [sequenceOfLabeledStatements, Clight.Statement.writesOnlyLocals,
        Bool.and_eq_true]
      exact ⟨local_.1, sequenceOfLabeledStatements_writesOnlyLocals local_.2⟩

theorem selectSwitchDefault_writesOnlyLocals {names : List Clight.Ident} :
    {statements : Clight.LabeledStatements} →
      statements.writesOnlyLocals names = true →
        (selectSwitchDefault statements).writesOnlyLocals names = true
  | .nil, _ => rfl
  | .cons none _ _, local_ => local_
  | .cons (some _) _ tail, local_ => by
      simp only [Clight.LabeledStatements.writesOnlyLocals, Bool.and_eq_true] at local_
      exact selectSwitchDefault_writesOnlyLocals (statements := tail) local_.2

theorem selectSwitchCase_writesOnlyLocals {names : List Clight.Ident} {value : Int} :
    {statements selected : Clight.LabeledStatements} →
      statements.writesOnlyLocals names = true →
        selectSwitchCase value statements = some selected →
          selected.writesOnlyLocals names = true
  | .nil, _, _, found => by simp [selectSwitchCase] at found
  | .cons none _ tail, _, local_, found => by
      simp only [Clight.LabeledStatements.writesOnlyLocals, Bool.and_eq_true] at local_
      exact selectSwitchCase_writesOnlyLocals (statements := tail) local_.2 found
  | .cons (some candidate) statement tail, _, local_, found => by
      simp only [selectSwitchCase] at found
      split at found
      · cases found
        exact local_
      · simp only [Clight.LabeledStatements.writesOnlyLocals, Bool.and_eq_true] at local_
        exact selectSwitchCase_writesOnlyLocals (statements := tail) local_.2 found

/-- The alternatives a `switch` selects write only variables in `names` when all do. -/
theorem selectSwitch_writesOnlyLocals {names : List Clight.Ident} {value : Int}
    {statements : Clight.LabeledStatements}
    (local_ : statements.writesOnlyLocals names = true) :
    (selectSwitch value statements).writesOnlyLocals names = true := by
  unfold selectSwitch
  split
  · next selected found => exact selectSwitchCase_writesOnlyLocals local_ found
  · exact selectSwitchDefault_writesOnlyLocals local_

mutual

/-- A label found in a statement that writes only variables in `names`, under such a
continuation, resumes at such a statement and continuation. -/
theorem findLabel_writesOnlyLocals {model : Model} (names : List Clight.Ident)
    (label : Clight.Ident) :
    (statement : Clight.Statement) → (continuation : Continuation model) →
      {found : Clight.Statement × Continuation model} →
      statement.writesOnlyLocals names = true → continuation.WritesOnlyLocals names →
      findLabel label statement continuation = some found →
        found.1.writesOnlyLocals names = true ∧ found.2.WritesOnlyLocals names
  | .sequence first second, continuation, found, local_, continuationLocal, search => by
      simp only [Clight.Statement.writesOnlyLocals, Bool.and_eq_true] at local_
      rw [findLabel] at search
      cases inner : findLabel label first (.sequence second continuation) with
      | some result =>
          rw [inner] at search
          cases search
          exact findLabel_writesOnlyLocals names label first _ local_.1
            (.sequence local_.2 continuationLocal) inner
      | none =>
          rw [inner] at search
          exact findLabel_writesOnlyLocals names label second continuation local_.2
            continuationLocal search
  | .ifThenElse _ thenBranch elseBranch, continuation, found, local_, continuationLocal,
      search => by
      simp only [Clight.Statement.writesOnlyLocals, Bool.and_eq_true] at local_
      rw [findLabel] at search
      cases inner : findLabel label thenBranch continuation with
      | some result =>
          rw [inner] at search
          cases search
          exact findLabel_writesOnlyLocals names label thenBranch _ local_.1
            continuationLocal inner
      | none =>
          rw [inner] at search
          exact findLabel_writesOnlyLocals names label elseBranch continuation local_.2
            continuationLocal search
  | .loop body increment, continuation, found, local_, continuationLocal, search => by
      simp only [Clight.Statement.writesOnlyLocals, Bool.and_eq_true] at local_
      rw [findLabel] at search
      cases inner : findLabel label body (.loopBody body increment continuation) with
      | some result =>
          rw [inner] at search
          cases search
          exact findLabel_writesOnlyLocals names label body _ local_.1
            (.loopBody local_.1 local_.2 continuationLocal) inner
      | none =>
          rw [inner] at search
          exact findLabel_writesOnlyLocals names label increment _ local_.2
            (.loopIncrement local_.1 local_.2 continuationLocal) search
  | .switch _ statements, continuation, found, local_, continuationLocal, search => by
      rw [findLabel] at search
      exact findLabelInLabeled_writesOnlyLocals names label statements _ local_
        (.switch continuationLocal) search
  | .label candidate body, continuation, found, local_, continuationLocal, search => by
      rw [findLabel] at search
      split at search
      · cases search
        exact ⟨local_, continuationLocal⟩
      · exact findLabel_writesOnlyLocals names label body continuation local_
          continuationLocal search
  | .skip, _, _, _, _, search => by simp [findLabel] at search
  | .assign _ _, _, _, _, _, search => by simp [findLabel] at search
  | .setTemp _ _, _, _, _, _, search => by simp [findLabel] at search
  | .call _ _ _, _, _, _, _, search => by simp [findLabel] at search
  | .builtin _ _ _ _, _, _, _, _, search => by simp [findLabel] at search
  | .break, _, _, _, _, search => by simp [findLabel] at search
  | .continue, _, _, _, _, search => by simp [findLabel] at search
  | .return _, _, _, _, _, search => by simp [findLabel] at search
  | .goto _, _, _, _, _, search => by simp [findLabel] at search

/-- `findLabel_writesOnlyLocals` for the alternatives of a `switch`. -/
theorem findLabelInLabeled_writesOnlyLocals {model : Model} (names : List Clight.Ident)
    (label : Clight.Ident) :
    (statements : Clight.LabeledStatements) → (continuation : Continuation model) →
      {found : Clight.Statement × Continuation model} →
      statements.writesOnlyLocals names = true → continuation.WritesOnlyLocals names →
      findLabelInLabeled label statements continuation = some found →
        found.1.writesOnlyLocals names = true ∧ found.2.WritesOnlyLocals names
  | .nil, _, _, _, _, search => by simp [findLabelInLabeled] at search
  | .cons _ statement tail, continuation, found, local_, continuationLocal, search => by
      simp only [Clight.LabeledStatements.writesOnlyLocals, Bool.and_eq_true] at local_
      rw [findLabelInLabeled] at search
      cases inner : findLabel label statement
          (.sequence (sequenceOfLabeledStatements tail) continuation) with
      | some result =>
          rw [inner] at search
          cases search
          exact findLabel_writesOnlyLocals names label statement _ local_.1
            (.sequence (sequenceOfLabeledStatements_writesOnlyLocals local_.2)
              continuationLocal) inner
      | none =>
          rw [inner] at search
          exact findLabelInLabeled_writesOnlyLocals names label tail continuation local_.2
            continuationLocal search

end

end LeanCodegen.CompCert.V318.ClightSemantics

namespace LeanCodegen.CompCert.V318.Concrete

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics

/--
Every run of `function` in the concrete Clight model, called with the continuation `stop` from a
memory `memory`, that reaches a return state returns with the continuation `stop` in a memory that
preserves every block valid in `memory`.
-/
def ReturnsPreservingBlocks (program : CheckedProgram) (runtime : Runtime.Interface)
    (function : Clight.Function) : Prop :=
  ∀ {arguments : List Value} {memory : Memory.State}
    {traces : List (clightModel program runtime).Trace} {value : Value}
    {continuation : Continuation (clightModel program runtime)} {finalMemory : Memory.State},
    Steps (clightModel program runtime) (FunctionEntry1 (clightModel program runtime)
        (allocator program runtime))
      (.calling (.internal function) arguments .stop memory) traces
      (.returning value continuation finalMemory) →
    continuation = .stop ∧ memory.PreservesExistingBlocks finalMemory

/-- The states of a run of `function` called with `stop` from `memory`, for a body that writes
only the function's parameters and variables: the call itself; a statement of the body under
frames of the body, in the locals of one function entry, with every block of `memory`
preserved; and the return with `stop`, with every block of `memory` preserved. -/
inductive LocalRun (program : CheckedProgram) (runtime : Runtime.Interface)
    (function : Clight.Function) (memory : Memory.State) :
    State (clightModel program runtime) → Prop
  | calling {arguments : List Value} :
      LocalRun program runtime function memory
        (.calling (.internal function) arguments .stop memory)
  | executing {arguments : List Value}
      {locals : LocalEnvironment (clightModel program runtime)}
      {entryTemps temps : TempEnvironment (clightModel program runtime)}
      {entryMemory current : Memory.State} {statement : Clight.Statement}
      {continuation : Continuation (clightModel program runtime)}
      (entry :
        FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
          arguments memory locals entryTemps entryMemory)
      (statementLocal :
        statement.writesOnlyLocals
          ((function.parameters ++ function.variables).map Prod.fst) = true)
      (continuationLocal :
        continuation.WritesOnlyLocals
          ((function.parameters ++ function.variables).map Prod.fst))
      (preservation : memory.PreservesExistingBlocks current) :
      LocalRun program runtime function memory
        (.executing function statement continuation locals temps current)
  | returning {value : Value} {current : Memory.State}
      (preservation : memory.PreservesExistingBlocks current) :
      LocalRun program runtime function memory (.returning value .stop current)

namespace LocalRun

variable {program : CheckedProgram} {runtime : Runtime.Interface} {function : Clight.Function}
  {memory : Memory.State}

/-- One step keeps `LocalRun`. -/
theorem step
    (body :
      function.body.writesOnlyLocals
        ((function.parameters ++ function.variables).map Prod.fst) = true)
    {source target : State (clightModel program runtime)}
    {trace : (clightModel program runtime).Trace}
    (run : LocalRun program runtime function memory source)
    (step :
      Step (clightModel program runtime)
        (FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        source trace target) :
    LocalRun program runtime function memory target := by
  cases run with
  | calling =>
      cases step with
      | internalFunction hentry =>
          exact .executing hentry body .stop
            (Memory.functionEntry_preservesExistingBlocks program runtime hentry)
  | executing entry statementLocal continuationLocal preservation =>
      cases step with
      | assign hlvalue hrvalue hcast hassign =>
          cases hlvalue with
          | «local» hlookup =>
              refine .executing entry rfl continuationLocal
                (preservation.assignLocation ?_ hassign)
              intro valid
              cases entry with
              | intro allocatedMemory namesNodup allocation parameters temporaries =>
                  exact
                    (Memory.allocateVariables_preexistingBlockDistinct program runtime
                      allocation valid hlookup) rfl
          | «global» hlocal hglobal =>
              have member := of_decide_eq_true statementLocal
              obtain ⟨⟨identifier, type⟩, pairMember, rfl⟩ := List.mem_map.mp member
              obtain ⟨block, lookup⟩ := entry.localLookup pairMember
              rw [lookup] at hlocal
              cases hlocal
          | dereference => simp [Clight.Statement.writesOnlyLocals] at statementLocal
          | structField => simp [Clight.Statement.writesOnlyLocals] at statementLocal
          | unionField => simp [Clight.Statement.writesOnlyLocals] at statementLocal
      | setTemp => exact .executing entry rfl continuationLocal preservation
      | call => simp [Clight.Statement.writesOnlyLocals] at statementLocal
      | builtin => simp [Clight.Statement.writesOnlyLocals] at statementLocal
      | sequence =>
          simp only [Clight.Statement.writesOnlyLocals, Bool.and_eq_true] at statementLocal
          exact .executing entry statementLocal.1 (.sequence statementLocal.2 continuationLocal)
            preservation
      | skipSequence =>
          cases continuationLocal with
          | sequence next rest => exact .executing entry next rest preservation
      | continueSequence =>
          cases continuationLocal with
          | sequence _ rest => exact .executing entry rfl rest preservation
      | breakSequence =>
          cases continuationLocal with
          | sequence _ rest => exact .executing entry rfl rest preservation
      | ifThenElse heval hbool =>
          simp only [Clight.Statement.writesOnlyLocals, Bool.and_eq_true] at statementLocal
          refine .executing entry ?_ continuationLocal preservation
          split
          · exact statementLocal.1
          · exact statementLocal.2
      | loop =>
          simp only [Clight.Statement.writesOnlyLocals, Bool.and_eq_true] at statementLocal
          exact .executing entry statementLocal.1
            (.loopBody statementLocal.1 statementLocal.2 continuationLocal) preservation
      | skipLoopBody =>
          cases continuationLocal with
          | loopBody body increment rest =>
              exact .executing entry increment (.loopIncrement body increment rest)
                preservation
      | continueLoopBody =>
          cases continuationLocal with
          | loopBody body increment rest =>
              exact .executing entry increment (.loopIncrement body increment rest)
                preservation
      | breakLoopBody =>
          cases continuationLocal with
          | loopBody _ _ rest => exact .executing entry rfl rest preservation
      | skipLoopIncrement =>
          cases continuationLocal with
          | loopIncrement body increment rest =>
              refine .executing entry ?_ rest preservation
              simp only [Clight.Statement.writesOnlyLocals, Bool.and_eq_true]
              exact ⟨body, increment⟩
      | breakLoopIncrement =>
          cases continuationLocal with
          | loopIncrement _ _ rest => exact .executing entry rfl rest preservation
      | returnNone hfree =>
          rw [continuationLocal.callContinuation_eq]
          exact .returning
            (preservation.freeList
              (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) hfree)
      | returnSome heval hcast hfree =>
          rw [continuationLocal.callContinuation_eq]
          exact .returning
            (preservation.freeList
              (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) hfree)
      | skipCall hcall hfree =>
          rw [continuationLocal.eq_stop_of_isCall hcall]
          exact .returning
            (preservation.freeList
              (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) hfree)
      | switch heval hargument =>
          exact .executing entry
            (sequenceOfLabeledStatements_writesOnlyLocals
              (selectSwitch_writesOnlyLocals statementLocal))
            (.switch continuationLocal) preservation
      | skipSwitch =>
          cases continuationLocal with
          | switch rest => exact .executing entry rfl rest preservation
      | breakSwitch =>
          cases continuationLocal with
          | switch rest => exact .executing entry rfl rest preservation
      | continueSwitch =>
          cases continuationLocal with
          | switch rest => exact .executing entry rfl rest preservation
      | label => exact .executing entry statementLocal continuationLocal preservation
      | goto hfind =>
          rw [continuationLocal.callContinuation_eq] at hfind
          have found := findLabel_writesOnlyLocals _ _ function.body .stop body .stop hfind
          exact .executing entry found.1 found.2 preservation
  | returning preservation => cases step

/-- Every finite execution keeps `LocalRun`. -/
theorem steps
    (body :
      function.body.writesOnlyLocals
        ((function.parameters ++ function.variables).map Prod.fst) = true)
    {source target : State (clightModel program runtime)}
    {traces : List (clightModel program runtime).Trace}
    (run : LocalRun program runtime function memory source)
    (steps :
      Steps (clightModel program runtime)
        (FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        source traces target) :
    LocalRun program runtime function memory target := by
  induction steps with
  | refl => exact run
  | cons step _ ih => exact ih (run.step body step)

end LocalRun

/-- A function whose body makes no call, uses no builtin and assigns only to its parameters and
variables returns with the continuation `stop` and every block of the calling memory
preserved. -/
theorem returnsPreservingBlocks_of_writesOnlyLocals
    {program : CheckedProgram} {runtime : Runtime.Interface} {function : Clight.Function}
    (body :
      function.body.writesOnlyLocals
        ((function.parameters ++ function.variables).map Prod.fst) = true) :
    ReturnsPreservingBlocks program runtime function := by
  intro arguments memory traces value continuation finalMemory steps
  have run := LocalRun.calling.steps body steps
  cases run with
  | returning preservation => exact ⟨rfl, preservation⟩

end LeanCodegen.CompCert.V318.Concrete
