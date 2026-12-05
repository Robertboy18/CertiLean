/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.IsSome
import LeanCodegen.EndToEnd.GetOr0
import LeanCodegen.EndToEnd.EmptyByte
import LeanCodegen.EndToEnd.ToneOf.Execution
import LeanCodegen.EndToEnd.JoinLit.Execution
import LeanCodegen.EndToEnd.FlipLoop.Execution
import LeanCodegen.EndToEnd.ShiftLoop.Execution
import LeanCodegen.EndToEnd.FirstExport.Execution
import LeanCodegen.EndToEnd.KeepOpt
import LeanCodegen.EndToEnd.MkPair32
import LeanCodegen.EndToEnd.WrapOf.Execution
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.Source.Answer
import LeanCodegen.Source.Identity
import LeanCodegen.Source.Choose
import LeanCodegen.Source.ColorCode
import LeanCodegen.Source.Pick
import LeanCodegen.Source.IsSome
import LeanCodegen.Source.Classify
import LeanCodegen.Source.Mixed
import LeanCodegen.Source.GetOr0

/-!
# The closed theorems over the fixed runtime

`EndToEnd.dispatcher P` is the fixed runtime of a program `P`, the data runtime layers over the
empty interface. Each closed theorem below holds for every runtime interface (or, for the object
parameter of `IsSome` and `GetOr0`, for the runtime `IsScalarRuntimeLayer.extend base` of every
interface `base`, for `FirstExport` and `KeepOpt` for `RefCountRuntimeLayer.extend base`, and for
`MkPair32` and `WrapOf` for every runtime that includes the layers they call); the examples state
it at `dispatcher checked` in the concrete Clight model `clightModel checked (dispatcher checked)`,
and `Source.X.x_clight` of the certified `answer`, `identity`, `choose`, `colorCode`, `pick`,
`classify` and `mixed` at `dispatcher x.codegen.program` in
`clightModel x.codegen.program (dispatcher x.codegen.program)`. Each is one application of the
general theorem, after `IsScalarRuntimeLayer.extend_eq_of_includes` (or
`RefCountRuntimeLayer.extend_eq_of_includes`) rewrites the runtime, or with the inclusions
`dataRuntimeIncludes_dispatcher`. These statements restate the retired theorems
`execution_dispatcher`, `execution_closed_dispatcher`, `returns_dispatcher` and
`Source.X.x_clight_dispatcher` of the modules: the seven at `x.codegen.program`, and those of
`EmptyByte.reachesPanic`, `FirstExport`, `KeepOpt` (with `returns_count`), `MkPair32.execution`,
`ToneOf.execution_closed` and `WrapOf.wrapOfExecution_closed`.
-/


namespace LeanCodegen.EndToEnd.IsSome

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- `execution` of `isSome'` at `dispatcher checked`. -/
example
    (primitives : LeanCodegen.Runtime.Primitives)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState o) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory o).2] continuation
            (objectArgument initialMemory o).1)
          traces targetState ∧
        ResultRelation checked
          (dispatcher checked) primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState := by
  revert continuation
  rw [← IsScalarRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).isScalar]
  intro continuation
  exact execution (dispatcher checked) primitives projectionIds literalRefinement
    o initialMemory continuation _ sourceExecution

end LeanCodegen.EndToEnd.IsSome

namespace LeanCodegen.EndToEnd.GetOr0

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- `execution` of `getOr0` at `dispatcher checked`. -/
example
    (primitives : LeanCodegen.Runtime.Primitives)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState o) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory o).2] continuation
            (objectArgument initialMemory o).1)
          traces targetState ∧
        ResultRelation checked
          (dispatcher checked) primitives
          Program.GeneratedMainInlineHeader.identifiers.projection continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState := by
  revert continuation
  rw [← IsScalarRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).isScalar]
  intro continuation
  exact execution (dispatcher checked) primitives _ ⟨literalRefinement, boxing, rfl⟩ o
    initialMemory continuation _ sourceExecution

end LeanCodegen.EndToEnd.GetOr0

namespace LeanCodegen.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- `execution` of `emptyByte` at `dispatcher checked`. -/
example
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState v) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution primitives v (dispatcher checked) projectionIds initialMemory
    continuation sourceExecution


/-- `reachesPanic` of `emptyByte` at `dispatcher checked`. -/
example
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces external argumentTypes resultType convention callContinuation
        callMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces
          (.calling
            (.external external argumentTypes resultType convention) []
            callContinuation callMemory) ∧
        RuntimeRefinement.NamedExternal LP64ClightContext.context
          "lean_internal_panic_unreachable" external :=
  reachesPanic (dispatcher checked) v initialMemory continuation
end LeanCodegen.EndToEnd.EmptyByte

namespace LeanCodegen.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- `execution` of `toneOf` at `dispatcher checked`. -/
example
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (calls :
      CallsRefine checked (dispatcher checked) projectionIds [internalToneDeclaration] functions
        primitives.call)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState v) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal toneOfLowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution (dispatcher checked) primitives projectionIds calls v
    initialMemory continuation sourceExecution


/-- `execution_closed` of `toneOf` at `dispatcher checked`. -/
example
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty
        (entryState v) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal toneOfLowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution_closed (dispatcher checked) projectionIds v initialMemory continuation
    sourceExecution
end LeanCodegen.EndToEnd.ToneOf

namespace LeanCodegen.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- `execution` of `joinLit` at `dispatcher checked`. -/
example
    (primitives : LeanCodegen.Runtime.Primitives)
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (boolByteEntryState b x) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution (dispatcher checked) primitives primitives_call literalRefinement
    projectionIds b x initialMemory continuation sourceExecution

/-- `returns` of `joinLit` at `dispatcher checked`. -/
example
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function)
          [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation initialMemory)
        traces
        (.returning (.int (joinLit b x).toUInt32) continuation.callContinuation
          finalMemory) :=
  returns b x (dispatcher checked) initialMemory continuation

end LeanCodegen.EndToEnd.JoinLit

namespace LeanCodegen.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd.LoopParameters

/-- `execution_closed` of `flipLoop` at `dispatcher checked`. -/
example
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty
        (boolByteEntryState b x) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution_closed b x (dispatcher checked) projectionIds initialMemory continuation
    sourceExecution

/-- `returns` of `flipLoop` at `dispatcher checked`. -/
example
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function)
          [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation initialMemory)
        traces
        (.returning (.int (flipLoop b x).toUInt32) continuation.callContinuation
          finalMemory) :=
  returns b x (dispatcher checked) initialMemory continuation

end LeanCodegen.EndToEnd.FlipLoop

namespace LeanCodegen.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd.LoopParameters

/-- `execution_closed` of `shiftLoop` at `dispatcher checked`. -/
example
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x y : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty
        (entryState b x y) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [.int b.toUInt8.toUInt32, .int x.toUInt32, .int y.toUInt32] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution_closed b x y (dispatcher checked) projectionIds initialMemory continuation
    sourceExecution

/-- `returns` of `shiftLoop` at `dispatcher checked`. -/
example
    (b : Bool) (x y : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function)
          [.int b.toUInt8.toUInt32, .int x.toUInt32, .int y.toUInt32] continuation
          initialMemory)
        traces
        (.returning (.int (shiftLoop b x y).toUInt32) continuation.callContinuation
          finalMemory) :=
  returns b x y (dispatcher checked) initialMemory continuation

end LeanCodegen.EndToEnd.ShiftLoop

namespace LeanCodegen.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- `execution` of `firstExport` at `dispatcher checked`. -/
example
    (primitives : LeanCodegen.Runtime.Primitives)
    (o : Option UInt32) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
        (entryState o n) internalCode sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
            continuation ((argumentImage o n).1.target initialMemory).1)
          traces targetState ∧
        ResultRelation checked
          (dispatcher checked) primitives.withConcreteReferenceEffects
          Program.GeneratedMainInlineHeader.identifiers.projection continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState ∧
        rootAllocation.ValueRelation (argumentImage o n).2.source
          ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2) ∧
        rootAllocation.ValueRelation (objectImage o).2.source
          ((objectImage o).2.target ((argumentImage o n).1.target initialMemory).2) := by
  revert continuation
  rw [← RefCountRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).refCount]
  intro continuation
  exact execution (dispatcher checked) primitives o n initialMemory continuation
    sourceExecution

/-- `returns` of `firstExport` at `dispatcher checked`. -/
example
    (o : Option UInt32) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function)
          [(argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2]
          continuation ((argumentImage o n).1.target initialMemory).1)
        traces
        (.returning
          ((objectImage (firstExport (o, n))).2.target
            ((argumentImage o n).1.target initialMemory).2)
          continuation.callContinuation finalMemory) := by
  revert continuation
  rw [← RefCountRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).refCount]
  intro continuation
  exact returns (dispatcher checked) o n initialMemory continuation

end LeanCodegen.EndToEnd.FirstExport

namespace LeanCodegen.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- `execution` of `keepOpt` at `dispatcher checked`. -/
example
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState o) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory o).2] continuation
            (objectArgument initialMemory o).1)
          traces targetState ∧
        ResultRelation checked
          (dispatcher checked) primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState ∧
        rootAllocation.ValueRelation (objectSource o).2
          (objectArgument initialMemory o).2 := by
  revert continuation
  rw [← RefCountRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).refCount]
  intro continuation
  exact execution (dispatcher checked) primitives projectionIds o
    initialMemory continuation sourceExecution

/-- `returns` of `keepOpt` at `dispatcher checked`. -/
example
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function)
          [(objectArgument initialMemory o).2] continuation
          (objectArgument initialMemory o).1)
        traces
        (.returning (objectArgument initialMemory (keepOpt o)).2
          continuation.callContinuation finalMemory) := by
  revert continuation
  rw [← RefCountRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).refCount]
  intro continuation
  exact returns (dispatcher checked) o initialMemory continuation

/-- `returns_count` of `keepOpt` at `dispatcher checked`. -/
example
    (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
          (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory (some n)).2] continuation
            (objectArgument initialMemory (some n)).1)
          traces
          (.returning (objectArgument initialMemory (some n)).2
            continuation.callContinuation finalMemory) ∧
        finalMemory.load .int32 initialMemory.nextBlock 0 =
          some (.int (2 : Int32).toUInt32) := by
  revert continuation
  rw [← RefCountRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).refCount]
  intro continuation
  exact returns_count (dispatcher checked) n initialMemory continuation

end LeanCodegen.EndToEnd.KeepOpt

namespace LeanCodegen.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- `execution` of `mkPair32` at `dispatcher checked`. -/
example
    {primitives : LeanCodegen.Runtime.Primitives}
    (laws : DataPrimitiveLaws primitives)
    {a b : Nat}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (z : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState a b z) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function) (arguments a b z)
            continuation initialMemory)
          traces targetState ∧
        ScalarResultRelation checked (dispatcher checked) primitives
          dispatcherIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution (dataRuntimeIncludes_dispatcher checked) laws aFits bFits z
    initialMemory continuation sourceExecution

end LeanCodegen.EndToEnd.MkPair32

namespace LeanCodegen.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- `wrapOfExecution_closed` of `wrapOf` at `dispatcher checked`. -/
example
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty
        (wrapOfEntryState x) wrapOfCode sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal wrapOfLowered.function) [.int x]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) closedPrimitives
          dispatcherIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  wrapOfExecution_closed (dispatcher checked) dispatcherIds
    (dataRuntimeIncludes_dispatcher checked).scalarBoxing
    (dataRuntimeIncludes_dispatcher checked).constructor x initialMemory continuation
    sourceExecution

end LeanCodegen.EndToEnd.WrapOf

namespace LeanCodegen.Source.Answer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher)
open LeanCodegen.EndToEnd.Examples

/-- `answer_clight` at `dispatcher answer.codegen.program`. -/
example (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel answer.codegen.program (dispatcher answer.codegen.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel answer.codegen.program (dispatcher answer.codegen.program))
        (Clight1FunctionEntry answer.codegen.program (dispatcher answer.codegen.program))
        (.calling (.internal answer.codegen.function) [.int n] continuation
          initialMemory)
        traces (.returning (.int (answer n)) continuation.callContinuation finalMemory) :=
  answer_clight (dispatcher answer.codegen.program) n initialMemory continuation

end LeanCodegen.Source.Answer

namespace LeanCodegen.Source.Identity

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher)
open LeanCodegen.EndToEnd.Examples

/-- `identity_clight` at `dispatcher identity.codegen.program`. -/
example (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel identity.codegen.program (dispatcher identity.codegen.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel identity.codegen.program (dispatcher identity.codegen.program))
        (Clight1FunctionEntry identity.codegen.program (dispatcher identity.codegen.program))
        (.calling (.internal identity.codegen.function) [.int n] continuation
          initialMemory)
        traces (.returning (.int (identity n)) continuation.callContinuation finalMemory) :=
  identity_clight (dispatcher identity.codegen.program) n initialMemory continuation

end LeanCodegen.Source.Identity

namespace LeanCodegen.Source.Choose

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher)
open LeanCodegen.EndToEnd.Examples

/-- `choose_clight` at `dispatcher choose.codegen.program`. -/
example (b : Bool) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel choose.codegen.program (dispatcher choose.codegen.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel choose.codegen.program (dispatcher choose.codegen.program))
        (Clight1FunctionEntry choose.codegen.program (dispatcher choose.codegen.program))
        (.calling (.internal choose.codegen.function)
          [.int b.toUInt8.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (choose b x y)) continuation.callContinuation finalMemory) :=
  choose_clight (dispatcher choose.codegen.program) b x y initialMemory continuation

end LeanCodegen.Source.Choose

namespace LeanCodegen.Source.ColorCode

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher)
open LeanCodegen.EndToEnd.Examples

/-- `colorCode_clight` at `dispatcher colorCode.codegen.program`. -/
example (c : Color)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel colorCode.codegen.program (dispatcher colorCode.codegen.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel colorCode.codegen.program (dispatcher colorCode.codegen.program))
        (Clight1FunctionEntry colorCode.codegen.program (dispatcher colorCode.codegen.program))
        (.calling (.internal colorCode.codegen.function)
          [.int c.tag.toUInt32] continuation initialMemory)
        traces (.returning (.int (colorCode c)) continuation.callContinuation finalMemory) :=
  colorCode_clight (dispatcher colorCode.codegen.program) c initialMemory continuation

end LeanCodegen.Source.ColorCode

namespace LeanCodegen.Source.Pick

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher)
open LeanCodegen.EndToEnd.Examples

/-- `pick_clight` at `dispatcher pick.codegen.program`. -/
example (c : Color) (x y z : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel pick.codegen.program (dispatcher pick.codegen.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel pick.codegen.program (dispatcher pick.codegen.program))
        (Clight1FunctionEntry pick.codegen.program (dispatcher pick.codegen.program))
        (.calling (.internal pick.codegen.function)
          [.int c.tag.toUInt32, .int x, .int y, .int z] continuation initialMemory)
        traces (.returning (.int (pick c x y z)) continuation.callContinuation finalMemory) :=
  pick_clight (dispatcher pick.codegen.program) c x y z initialMemory continuation

end LeanCodegen.Source.Pick

namespace LeanCodegen.Source.Classify

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher)
open LeanCodegen.EndToEnd.Examples

/-- `classify_clight` at `dispatcher classify.codegen.program`. -/
example (c d : Color) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel classify.codegen.program (dispatcher classify.codegen.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel classify.codegen.program (dispatcher classify.codegen.program))
        (Clight1FunctionEntry classify.codegen.program (dispatcher classify.codegen.program))
        (.calling (.internal classify.codegen.function)
          [.int c.tag.toUInt32, .int d.tag.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (classify c d x y)) continuation.callContinuation finalMemory) :=
  classify_clight (dispatcher classify.codegen.program) c d x y initialMemory continuation

end LeanCodegen.Source.Classify

namespace LeanCodegen.Source.Mixed

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher)
open LeanCodegen.EndToEnd.Examples

/-- `mixed_clight` at `dispatcher mixed.codegen.program`. -/
example (c : Color) (b : Bool)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel mixed.codegen.program (dispatcher mixed.codegen.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel mixed.codegen.program (dispatcher mixed.codegen.program))
        (Clight1FunctionEntry mixed.codegen.program (dispatcher mixed.codegen.program))
        (.calling (.internal mixed.codegen.function)
          [.int c.tag.toUInt32, .int b.toUInt8.toUInt32] continuation initialMemory)
        traces (.returning (.int (mixed c b)) continuation.callContinuation finalMemory) :=
  mixed_clight (dispatcher mixed.codegen.program) c b initialMemory continuation

end LeanCodegen.Source.Mixed

namespace LeanCodegen.Source.IsSome

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher dataRuntimeIncludes_dispatcher)
open LeanCodegen.EndToEnd.IsSome

/-- `isSome_clight` at `dispatcher checked`. -/
example
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function)
          [(objectArgument initialMemory o).2] continuation
          (objectArgument initialMemory o).1)
        traces
        (.returning (.int (isSome' o)) continuation.callContinuation finalMemory) := by
  revert continuation
  rw [← IsScalarRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).isScalar]
  intro continuation
  exact isSome_clight (dispatcher checked) o initialMemory continuation

end LeanCodegen.Source.IsSome

namespace LeanCodegen.Source.GetOr0

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (dispatcher dataRuntimeIncludes_dispatcher)
open LeanCodegen.EndToEnd.GetOr0

/-- `getOr0_clight` at `dispatcher checked`. -/
example
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function)
          [(objectArgument initialMemory o).2] continuation
          (objectArgument initialMemory o).1)
        traces
        (.returning (.int (getOr0 o)) continuation.callContinuation finalMemory) := by
  revert continuation
  rw [← IsScalarRuntimeLayer.extend_eq_of_includes
    (dataRuntimeIncludes_dispatcher checked).isScalar]
  intro continuation
  exact getOr0_clight (dispatcher checked) o initialMemory continuation

end LeanCodegen.Source.GetOr0
