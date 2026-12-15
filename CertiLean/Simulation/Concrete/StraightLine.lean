/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Let.BoxedScalar
import CertiLean.Simulation.Cases.Region
import CertiLean.Simulation.Concrete.Recursive
import CertiLean.Simulation.Concrete.Let.Scalar

/-!
# Straight-line generated bodies

A straight-line impure LCNF body is a chain of `let`s, each binding an erased
value, a natural literal below `UInt32.size`, or an unboxed scalar literal,
ending in a `return`. `StraightLineReady` certifies this shape together with
the representation of each erased or natural destination; the chain has any
length.

`LocatedRecursive` is the per-code recursion property: every located entry
of the code in the generated function, with a typed source state, has a
recursive generated-body simulation for each source execution, running under
an execution continuation that is independent of the continuation recorded by
the located entry. It is `LocatedRecursiveWith` (`Simulation.Concrete.Recursive`) with no root
frame and no invariant. `LocatedRecursiveWith.returnLocal`,
`LocatedRecursiveWith.boxedScalarLet`, `LocatedRecursiveWith.naturalLet` and
`LocatedRecursiveWith.scalarLet` are its steps; `LocatedRecursiveWith.unreachable` is its
`unreachable` terminal, which reaches the call of the noreturn `lean_internal_panic_unreachable`.
These steps hold at every root frame and invariant, the `let` steps when the `let` preserves the
invariant (`LetPreservesWith`); the terminals hold with lexical entries anchored at every root.
`LocatedRecursive.anchor` moves every recursion from unanchored located entries to anchored ones,
through `LocatedEntryRelation.unanchored`.
`LocatedEntryRelation.straightLineRecursive` builds the recursive
generated-body simulation of a straight-line body from them by induction on
the certificate. Each `let` is one exact world-indexed edge: the boxed-scalar
edge runs the source-stage `lean_box(index)` (`lean_box(0)` for `◾`), the
natural edge `lean_unsigned_to_nat`, the scalar edge a direct assignment. The allocation world grows along the chain,
and the source state stays typed (`SourceStateTyped.afterLet`)
until the terminal return reads it.

The theorem attaching that simulation to the emitted function body is
`LocatedRoot.body_of_casesLine` in `CertiLean.Simulation.Concrete.Cases.Body`
(the bodies with optimized ifs) at the straight-line certificate
`CasesLineReady.ofStraightLine`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
A straight-line impure LCNF body: nested `let`s of an erased value with an
object-represented destination, a natural literal below `UInt32.size` with an
object-represented destination, or an unboxed scalar literal, ending in a
`return`.
-/
inductive StraightLineReady : Code .impure → Prop where
  | return (fvarId : FVarId) :
      StraightLineReady (.return fvarId)
  | erased
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (value : declaration.value = .erased)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : StraightLineReady next) :
      StraightLineReady (.let declaration next)
  | natural
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (value : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : StraightLineReady next) :
      StraightLineReady (.let declaration next)
  | scalar
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (value : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (nextReady : StraightLineReady next) :
      StraightLineReady (.let declaration next)

namespace StraightLineReady

/-- A straight-line body has no nested join point. -/
theorem emitJoinPoints_eq
    (context : Direct.Context)
    {code : Code .impure}
    (ready : StraightLineReady code) :
    Direct.emitJoinPoints context code = .ok [] := by
  induction ready with
  | «return» =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | erased _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | natural _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalar _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

end StraightLineReady

/-- A `let` of a literal is never selected as a self tail call. -/
theorem isTailCall_let_literal
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (value : declaration.value = .lit literal) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value]

/--
The basic block of a non-tail `let` whose value emits one
statement is that statement followed by the block of its continuation.
-/
theorem emitBasicBlock_let_singleton
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {statement : Surface.Statement}
    {childStatements : List Surface.Statement}
    (notTail :
      Direct.isTailCall context (.let declaration next) = false)
    (prefixEmission :
      Direct.emitLet context declaration = .ok [statement])
    (childEmission :
      Direct.emitBasicBlock context next = .ok childStatements) :
    Direct.emitBasicBlock context (.let declaration next) =
      .ok (statement :: childStatements) := by
  simp only [Direct.emitBasicBlock, notTail, Bool.false_eq_true, ↓reduceIte]
  rw [prefixEmission, childEmission]
  rfl

/-- The exact small-natural statement executes under every continuation. -/
theorem Clight1NaturalLetExecution.targetStepsAt
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {value : Nat}
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation locals temps allocation source
        initialMemory destination fresh value)
    (statementContinuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ traces,
      ClightSemantics.Steps
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.executing caller
          (literalCallClightStatement destination
            (Clight1.LiteralCallLowering.unsignedFunctionExpression header)
            [_root_.CertiLean.EmitC.LiteralLowering.emittedIntegerLiteralClightExpr
                LP64ClightContext.context value .unsigned]
            fresh)
          statementContinuation locals temps initialMemory)
        traces
        (.executing caller .skip statementContinuation locals
          (temps.set fresh.identifier (.long (taggedWord value)))
          execution.targetExecution.finalMemory) := by
  let assignment :=
    execution.targetExecution.assignment.rebaseContinuation
      (finalContinuation := statementContinuation)
  obtain ⟨traces, steps⟩ :
      ∃ traces,
        ClightSemantics.Steps
          (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.executing caller
            (literalCallClightStatement destination
              (Clight1.LiteralCallLowering.unsignedFunctionExpression header)
              [_root_.CertiLean.EmitC.LiteralLowering.emittedIntegerLiteralClightExpr
                  LP64ClightContext.context value .unsigned]
              fresh)
            statementContinuation locals temps initialMemory)
          traces
          (.executing caller .skip statementContinuation locals
            (temps.set fresh.identifier assignment.resultValue)
            execution.targetExecution.finalMemory) :=
    ⟨_, by simpa [literalCallClightStatement] using assignment.steps⟩
  have resultValue_eq :
      assignment.resultValue = .long (taggedWord value) :=
    execution.targetExecution.resultValue_eq
  rw [resultValue_eq] at steps
  exact ⟨traces, steps⟩

/--
`LocatedRecursive … functionContinuation executionContinuation … code clightTail
root` holds when, from every located world-indexed entry of `code` in the
generated function `lowered` at `functionContinuation`, followed by the Clight
statements `clightTail` (empty by default), with lexical entries anchored at
`root` (`none` by default), a source state typed by `directContext` and a
world that `rootAllocation` extends, every source execution of `code` with result
`sourceResult` has a recursive generated-body simulation followed by
`clightTail`, running under `executionContinuation`. The result
relation is the world-indexed result relation rooted at `rootAllocation`, pinned to
`sourceResult`.

The two continuations are independent: the located entry fixes where the
generated function body sits, while the simulation runs under the
continuation of the enclosing statement, such as the arm of a Clight `if`.
It is `LocatedRecursiveWith` (`Simulation.Concrete.Recursive`) with no root frame and no
invariant.
-/
abbrev LocatedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (code : Code .impure)
    (clightTail : List Clight.Statement := [])
    (root : Option LexicalRoot := none) : Prop :=
  LocatedRecursiveWith none none program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation sourceJoins sourceResult
    (ResultRelation program runtime primitives
      projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
    code clightTail root

/--
An entry invariant anchored at a root is an unanchored entry invariant at the
same point.
-/
theorem AllocationEntryInvariant.unanchored
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (invariant :
      AllocationEntryInvariant program runtime projectionIds directContext
        function loweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState code root) :
    AllocationEntryInvariant program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState code :=
  { invariant with
    lexicalEntry :=
      invariant.lexicalEntry.elim fun lexicalEntry =>
        ⟨lexicalEntry.unanchored⟩ }

/--
A recursive world-indexed relation anchored at a root is an unanchored one at
the same point.
-/
theorem AllocationEntryRelation.unanchored
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        function loweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState code root) :
    AllocationEntryRelation program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState code :=
  { entry with invariant := entry.invariant.unanchored }

/--
A located world-indexed relation anchored at a root is an unanchored one at
the same point and Clight tail.
-/
theorem LocatedEntryRelation.unanchored
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState code clightTail root) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation targetMemory sourceJoins
      sourceState code clightTail :=
  { located with entry := located.entry.unanchored }

/--
A recursive simulation of `code` from unanchored located entries is one from
located entries anchored at any root `root`, under the same continuations,
result and Clight tail.
-/
theorem LocatedRecursive.anchor
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    (recursive :
      LocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult code clightTail)
    (root : Option LexicalRoot) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult code clightTail root := by
  intro _ _ _ _ _ located
  exact recursive located.unanchored

namespace LocatedRecursiveWith

/--
**A `return` at every frame, invariant, Clight tail and lexical root.** A `return` of the local
`fvarId` has the recursive simulation property `LocatedRecursiveWith` at every root frame
`frame`, invariant and Clight tail, with lexical entries anchored at every root, under every
execution continuation, with the result relation of `frame` (`RootFrame.resultRelation`) over the
world-indexed result relation rooted at `rootAllocation`, when at `some ⟨_, _, returnType⟩` the
local has the representation of `returnType` (`RootFrame.ReturnReady`). The return frees only the
blocks of the callee's locals, and at a frame the returned value, of the local's type in the
typed source state, has the generated type `returnType`; the Clight statements of `clightTail`
are not reached.
-/
theorem returnLocal
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {fvarId : FVarId}
    (ready : RootFrame.ReturnReady frame directContext fvarId) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation frame
        (ResultRelation program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.return fvarId) clightTail root :=
  intro fun {_ _ _ targetMemory _} premises located sourceTyped _ rootExtension preserved
      sourceExecution => by
    obtain ⟨sourceValue, sourceRead, rfl⟩ :=
      (Exec.return_iff _ _ _ _ _).mp sourceExecution
    rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
    · exact
        located.entry.unanchored.returnSimulation sourceTyped rootExtension sourceRead clightTail
    rcases
        located.unanchored.entry.returnLeafResources (primitives := primitives)
          (functionEntry := Clight1FunctionEntry program runtime)
          (continuation := executionContinuation) sourceTyped rootExtension sourceRead with
      ⟨resources⟩
    have frame :
        rootMemory.PreservesReservedBlocks reserved resources.targetMemory :=
      Memory.State.PreservesReservedBlocks.freeList (reserved := reserved)
        (ranges := blocksOfLocals program.composites targetLocals)
        (memory := targetMemory) (freed := resources.targetMemory) preserved
        (fun range member => by
          obtain ⟨_, _, lookup⟩ := localBlock_of_mem_blocksOfLocals member
          exact premises.2.2.2 lookup)
        resources.freeLocals
    have typed : GeneratedValueType sourceValue returnType := by
      obtain ⟨localType, _, lookup, localEmission, returnEmission⟩ := ready
      obtain ⟨sourceType, sourceLookup, sourceValueTyped⟩ := sourceTyped sourceRead
      rw [lookup] at sourceLookup
      cases sourceLookup
      exact sourceValueTyped.ofSameEmission (returnEmission.trans localEmission.symm)
    exact
      ⟨ReturnLeafResources.recursive
        (resultRelation :=
          FramedResultRelation reserved rootMemory returnType
            (ResultRelation program runtime primitives
              projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
        { resources with
          resultRelated := ⟨resources.resultRelated, fun _ _ _ returning => by
            cases returning
            exact frame, fun _ _ returned => by
            cases returned
            exact typed⟩ }
        clightTail⟩

/--
**An `unreachable` at every frame, invariant and lexical root.** `unreach type` has the recursive
simulation property `LocatedRecursiveWith` at every root frame `frame` and invariant, with
lexical entries anchored at every root, under every execution continuation, with the result
relation of `frame` (`RootFrame.resultRelation`) over the world-indexed result relation rooted at
`rootAllocation`. The source result is `.unreachable state`; the emitted block reaches the Clight
call of the noreturn `lean_internal_panic_unreachable`, resolved through the external declaration
retained by `header`, and the world-indexed result relation relates `.unreachable state` to that
calling state. A calling state is not a return state and `.unreachable state` is not a returned
value, so at a frame the conditions of `FramedResultRelation` hold.
-/
theorem unreachable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (type : Lean.Expr) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation frame
        (ResultRelation program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.unreach type) [] root :=
  intro fun _ located _ _ rootExtension _ sourceExecution => by
    obtain rfl := (Exec.unreachable_iff _ _ _ _ _).mp sourceExecution
    rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
    · exact located.entry.unanchored.unreachableSimulation environment header rootExtension
    rcases
        located.entry.unanchored.unreachableLeafResources (primitives := primitives)
          (functionEntry := Clight1FunctionEntry program runtime)
          (continuation := executionContinuation) environment header rootExtension with
      ⟨resources⟩
    exact
      ⟨UnreachableLeafResources.recursive
        (resultRelation :=
          FramedResultRelation reserved rootMemory returnType
            (ResultRelation program runtime primitives
              projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
        { resources with
          resultRelated :=
            ⟨resources.resultRelated, fun _ _ _ returning => (nomatch returning),
              fun _ _ returned => (nomatch returned)⟩ }⟩

end LocatedRecursiveWith

namespace LocatedEntryRelation

/--
A `let` of a value that lowers to `lean_box(index)` for an index below `2 ^ 31`
(`Clight1.BoxedScalarValue index`: `◾` at the index `0`, or a constructor with no runtime field
at its constructor index) with an object-represented destination, from a located entry of the
`let` followed by the Clight statements `clightTail`, a typed source state and a source execution
of the `let`, has a recursive generated-body simulation followed by `clightTail` under
`resultRelation` and `executionContinuation` when its continuation `next` has one after the step
(`nextSimulation`). The source step yields the boxed scalar `index` in the unchanged state;
`nextSimulation` receives the world-indexed edge (`BoxedScalarLetEdge`: the destination local,
the fresh temporary, the run of the source-stage `lean_box(index)` exposed by `boxHeader` and the
located entry of `next`), the source step, the typed written source state and the execution of
`next`.
-/
theorem boxedScalarLetSimulation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (located :
      LocatedEntryRelation program runtime projectionIds directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
        root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ edge :
        BoxedScalarLetEdge program runtime primitives boxHeader projectionIds directContext
          lowered.function lowered.stringTable functionContinuation executionContinuation
          loweringState targetLocals targetTemps allocation targetMemory sourceJoins sourceState
          declaration next clightTail index root,
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState (.tagged index) →
        SourceStateTyped directContext (sourceState.write declaration.fvarId (.tagged index)) →
        Exec (Runtime.model primitives) sourceJoins
          (sourceState.write declaration.fvarId (.tagged index)) next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context edge.fresh.finalState (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals
            (targetTemps.set edge.fresh.identifier (.long (taggedWord index)))
            edge.execution.targetExecution.finalMemory sourceJoins
            (sourceState.write declaration.fvarId (.tagged index)) next sourceResult
            clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory sourceJoins
        sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    valueShape.isTailCall_let
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨evaluatedState_eq, value_eq⟩ := valueShape.evalLet_result valueStep
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.boxedScalarLetEdge (primitives := primitives) boxHeader
      projectionIds
      (executionContinuation := executionContinuation)
      located valueShape fit valueStep objectType notTail
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId (.tagged index)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (valueShape.letResultTypeReady objectType) literalRefinement
      valueStep
  obtain ⟨child⟩ := nextSimulation edge valueStep childTyped nextExecution
  obtain ⟨_, steps⟩ :=
    edge.execution.targetStepsAt
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail
        edge.execution.lowering.prefixEmission
        child.simulation.emission)
      edge.execution.lowering.statementLowering steps
      (by simp [Clight1.boxedScalarLetClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end LocatedEntryRelation

namespace LocatedRecursiveWith

/--
A `let` of a value that lowers to `lean_box(index)` for an index below `2 ^ 31`
(`Clight1.BoxedScalarValue index`: `◾` at the index `0`, or a constructor with no runtime field at
its constructor index) with an object-represented destination extends a recursive simulation
`LocatedRecursiveWith` of its continuation code at every root frame, invariant and result relation
to the `let`, under the same execution continuation, when the `let` preserves the invariant
(`preserves`, `LetPreservesWith`, `True` at `none`). The source step yields the boxed scalar `index`
in the unchanged state; the step is the world-indexed edge (`boxedScalarLetEdge`), which runs the
source-stage `lean_box(index)` exposed by `boxHeader`; the call preserves every existing block and
the assignment writes the destination local, whose block is not reserved.
-/
theorem boxedScalarLet
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  intro fun premises located sourceTyped holds rootExtension preserved sourceExecution =>
    LocatedEntryRelation.boxedScalarLetSimulation environment boxHeader literalRefinement
      valueShape fit objectType located sourceTyped sourceExecution
      fun edge valueStep childTyped nextExecution =>
        nextRecursive.elim premises edge.child childTyped (preserves.holds holds valueStep)
          (rootExtension.trans edge.execution.targetExecution.allocationExtension)
          ((preserved.existing premises
              edge.execution.targetExecution.callPreservation).assignLocation
            premises edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult)
          nextExecution

end LocatedRecursiveWith

namespace LocatedEntryRelation

/--
A `let` of a natural literal below `UInt32.size` with an object-represented destination, from a
located entry of the `let` followed by the Clight statements `clightTail` with lexical entries
anchored at `root`, a typed source state and a source execution of the `let`, has a recursive
generated-body simulation followed by `clightTail` under `resultRelation` and
`executionContinuation` when its continuation `next` has one after the step (`nextSimulation`).
`nextSimulation` receives the world-indexed
small-natural edge (`NaturalLetEdge`: the destination local, the call of the source-stage
`lean_unsigned_to_nat` exposed by `literalHeader` and the located entry of `next`), the source
step, the typed written source state and the execution of `next`; `literalRefinement` states that
every literal step of the primitive set is a step of the concrete literal relation.
-/
theorem naturalLetSimulation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (located :
      LocatedEntryRelation program runtime projectionIds directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ edge :
        NaturalLetEdge program runtime primitives literalHeader projectionIds directContext
          lowered.function lowered.stringTable functionContinuation executionContinuation
          loweringState targetLocals targetTemps allocation targetMemory sourceJoins sourceState
          declaration next literal clightTail root,
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState (.tagged literal) →
        SourceStateTyped directContext
          (sourceState.write declaration.fvarId (.tagged literal)) →
        Exec (Runtime.model primitives) sourceJoins
          (sourceState.write declaration.fvarId (.tagged literal)) next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context edge.fresh.finalState
            (Clight1FunctionEntry program runtime) lowered.function executionContinuation
            targetLocals (targetTemps.set edge.fresh.identifier (.long (taggedWord literal)))
            edge.execution.targetExecution.finalMemory sourceJoins
            (sourceState.write declaration.fvarId (.tagged literal)) next sourceResult
            clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory sourceJoins
        sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have literalStep := valueStep
  rw [valueShape] at literalStep
  have small :
      literal < Runtime.smallNatBound RuntimeLimits.lean64 := by
    rw [Runtime.smallNatBound_lean64]
    have fit32 : literal < 2 ^ 32 :=
      UInt32.toNat_ofNat_of_lt' range ▸ (UInt32.ofNat literal).toBitVec.isLt
    omega
  obtain ⟨evaluatedState_eq, value_eq⟩ :=
    naturalImmediateSourceResult literalRefinement small literalStep
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.naturalLetEdge literalHeader projectionIds
      (executionContinuation := executionContinuation)
      located range valueShape valueStep literalRefinement objectType
      notTail
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId (.tagged literal)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (by rw [valueShape]; exact objectType) literalRefinement
      valueStep
  obtain ⟨child⟩ := nextSimulation edge valueStep childTyped nextExecution
  obtain ⟨_, steps⟩ :=
    edge.execution.targetStepsAt
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail
        edge.execution.lowering.prefixEmission
        child.simulation.emission)
      edge.execution.lowering.statementLowering steps
      (by simp [literalCallClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end LocatedEntryRelation

namespace LocatedRecursiveWith

/--
A `let` of a natural literal below `UInt32.size` with an object-represented destination extends a
recursive simulation `LocatedRecursiveWith` of its continuation code at every root frame, invariant,
result relation and Clight tail to the `let`, under the same execution continuation and with
lexical entries anchored at the same root, when the `let` preserves
the invariant (`preserves`, `LetPreservesWith`, `True` at `none`). The step is the world-indexed
small-natural edge, which runs the source-stage `lean_unsigned_to_nat` exposed by
`literalHeader`; `literalRefinement` states that every literal step of the primitive set is a step
of the concrete literal relation. The call preserves every existing block and the assignment writes
the destination local, whose block is not reserved. It is `naturalLetSimulation` with the
simulation of the continuation at the edge's located entry.
-/
theorem naturalLet
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  intro fun premises located sourceTyped holds rootExtension preserved sourceExecution =>
    LocatedEntryRelation.naturalLetSimulation environment literalHeader literalRefinement
      valueShape range objectType located sourceTyped sourceExecution
      fun edge valueStep childTyped nextExecution =>
        nextRecursive.elim premises edge.child childTyped (preserves.holds holds valueStep)
          (rootExtension.trans edge.execution.targetExecution.allocationExtension)
          ((preserved.existing premises
              edge.execution.targetExecution.callPreservation).assignLocation
            premises edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult)
          nextExecution

end LocatedRecursiveWith

namespace LocatedEntryRelation

/--
A `let` of an unboxed scalar literal, from a located entry of the `let` followed by the Clight
statements `clightTail` with lexical entries anchored at `root`, a typed source state and a
source execution of the `let`, has a recursive generated-body simulation followed by
`clightTail` under `resultRelation` and `executionContinuation` when its continuation `next` has
one after the step (`nextSimulation`). `nextSimulation` receives the world-indexed
scalar-literal edge (`ScalarLiteralEdge`: the destination local, the direct assignment of the
literal and the located entry of `next`), the source step, the typed written source state and
the execution of `next`; `literalRefinement` states that every literal step of the primitive
set is a step of the concrete literal relation.
-/
theorem scalarLiteralLetSimulation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (located :
      LocatedEntryRelation program runtime projectionIds directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ edge :
        ScalarLiteralEdge program runtime primitives projectionIds directContext
          lowered.function lowered.stringTable functionContinuation loweringState targetLocals
          targetTemps allocation targetMemory sourceJoins sourceState declaration next literal
          clightTail root,
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState (scalarLiteralSourceValue literal) →
        SourceStateTyped directContext
          (sourceState.write declaration.fvarId (scalarLiteralSourceValue literal)) →
        Exec (Runtime.model primitives) sourceJoins
          (sourceState.write declaration.fvarId (scalarLiteralSourceValue literal)) next
          sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals targetTemps
            edge.execution.targetExecution.finalMemory sourceJoins
            (sourceState.write declaration.fvarId (scalarLiteralSourceValue literal)) next
            sourceResult clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory sourceJoins
        sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have literalStep := valueStep
  rw [valueShape] at literalStep
  have concrete :=
    literalRefinement _ _ _ _ (EvalLet.literal_inv literalStep)
  have sourceResult_eq :
      evaluatedState = sourceState ∧
        value = scalarLiteralSourceValue literal := by
    cases scalarLiteral <;> cases concrete <;> exact ⟨rfl, rfl⟩
  obtain ⟨evaluatedState_eq, value_eq⟩ := sourceResult_eq
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.scalarLiteralEdge program runtime primitives
      projectionIds located scalarLiteral valueShape valueStep notTail
      literalRefinement
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have literalReady : LiteralTypeReady declaration.type literal :=
    CodeReady.letDecl_literalType lexicalEntry.ready valueShape
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId
          (scalarLiteralSourceValue literal)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (by rw [valueShape]; cases scalarLiteral <;> exact literalReady)
      literalRefinement valueStep
  obtain ⟨child⟩ := nextSimulation edge valueStep childTyped nextExecution
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail
        edge.execution.lowering.prefixEmission
        child.simulation.emission)
      edge.execution.lowering.statementLowering
      (edge.execution.targetSteps
        (functionEntry := Clight1FunctionEntry program runtime)
        lowered.function
        (.sequence
          (Clight.Statement.sourceSeq
            (child.simulation.clightStatements ++ clightTail))
          executionContinuation))
      (by simp [scalarLiteralClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end LocatedEntryRelation

namespace LocatedRecursiveWith

/--
A `let` of an unboxed scalar literal extends a recursive simulation `LocatedRecursiveWith` of its
continuation code at every root frame, invariant, result relation and Clight tail to the `let`,
under the same execution continuation and with lexical entries anchored at the same root, when the
`let` preserves the invariant (`preserves`, `LetPreservesWith`, `True` at `none`). The step is the
world-indexed scalar-literal edge, a direct assignment to the destination local, whose block is
not reserved; `literalRefinement` states that every literal step of the primitive set is a step of
the concrete literal relation.
-/
theorem scalarLet
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  intro fun premises located sourceTyped holds rootExtension preserved sourceExecution =>
    LocatedEntryRelation.scalarLiteralLetSimulation environment literalRefinement valueShape
      scalarLiteral located sourceTyped sourceExecution
      fun edge valueStep childTyped nextExecution =>
        nextRecursive.elim premises edge.child childTyped (preserves.holds holds valueStep)
          rootExtension
          (preserved.assignLocation premises edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment)
          nextExecution

end LocatedRecursiveWith

namespace LocatedEntryRelation

/--
Every source execution of a straight-line body, from a located world-indexed
entry of the exact generated block with a typed source state, has a recursive
generated-body simulation indexed by the same source result.

The complete-program facts are those of the erased-let and small-natural
edges: the checked program is the assembled program of `certified`, the
emitter context is that of the declaration, and the emitted function shadows
no runtime helper. `boxHeader` and `literalHeader` expose the source-stage
`lean_box` and `lean_unsigned_to_nat`; `literalRefinement` states that every
literal step of the primitive set is a step of the concrete literal relation.
The result relation is rooted at any world that the entry world extends.
-/
theorem straightLineRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {code : Code .impure}
    (ready : StraightLineReady code) :
    ∀ {loweringState : ToClight.State}
      {targetTemps :
        ClightSemantics.TempEnvironment (clightModel program runtime)}
      {allocation : BlockAllocation}
      {targetMemory : Memory.State}
      {sourceState : Runtime.State},
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable continuation
          loweringState targetLocals targetTemps allocation targetMemory
          sourceJoins sourceState code [] →
      SourceStateTyped directContext sourceState →
      rootAllocation.Extends allocation →
      Exec (Runtime.model primitives) sourceJoins sourceState code
          sourceResult →
      Nonempty
        (RecursiveSimulation.RecursiveBasicBlockSimulation
          (PinnedResultRelation
            (ResultRelation program runtime primitives
              projectionIds continuation.callContinuation targetLocals rootAllocation)
            sourceResult)
          directContext LP64ClightContext.context loweringState
          (Clight1FunctionEntry program runtime) lowered.function
          continuation targetLocals targetTemps targetMemory sourceJoins
          sourceState code sourceResult []) := by
  induction ready with
  | «return» fvarId =>
      exact LocatedRecursiveWith.returnLocal (frame := none) (invariant := none) trivial
  | @erased declaration next valueShape objectType _ nextRecursive =>
      exact
        LocatedRecursiveWith.boxedScalarLet (frame := none) (invariant := none)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader
          literalRefinement (.of_erased valueShape) (by decide) objectType trivial nextRecursive
  | @natural declaration next literal valueShape range objectType _
      nextRecursive =>
      exact
        LocatedRecursiveWith.naturalLet (frame := none) (invariant := none)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩
          literalHeader literalRefinement valueShape range objectType trivial
          nextRecursive
  | @scalar declaration next literal valueShape scalarLiteral _
      nextRecursive =>
      exact
        LocatedRecursiveWith.scalarLet (frame := none) (invariant := none)
          (certified := certified) ⟨directContext_eq⟩
          literalRefinement valueShape scalarLiteral trivial nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
