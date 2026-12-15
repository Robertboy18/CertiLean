/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.IsSome
import CertiLean.EndToEnd.GetOr0
import CertiLean.EndToEnd.EmptyByte
import CertiLean.EndToEnd.ToneOf.Execution
import CertiLean.EndToEnd.JoinLit.Execution
import CertiLean.EndToEnd.FlipLoop.Execution
import CertiLean.EndToEnd.ShiftLoop.Execution
import CertiLean.EndToEnd.FirstExport.Execution
import CertiLean.EndToEnd.KeepOpt
import CertiLean.EndToEnd.MkPair32
import CertiLean.EndToEnd.WrapOf.Execution
import CertiLean.EndToEnd.Dispatcher
import CertiLean.Source.Answer
import CertiLean.Source.Identity
import CertiLean.Source.Choose
import CertiLean.Source.ColorCode
import CertiLean.Source.Pick
import CertiLean.Source.IsSome
import CertiLean.Source.Classify
import CertiLean.Source.Mixed
import CertiLean.Source.GetOr0

/-!
# The closed theorems over the fixed runtime

`EndToEnd.dispatcher P` is the fixed runtime of a program `P`, the data runtime layers over the
empty interface. Each closed theorem below holds for every runtime interface (or, for the object
parameter of `IsSome` and `GetOr0`, for the runtime `IsScalarRuntimeLayer.extend base` of every
interface `base`, for `FirstExport` and `KeepOpt` for `RefCountRuntimeLayer.extend base`, and for
`MkPair32` and `WrapOf` for every runtime that includes the layers they call); the examples state
it at `dispatcher checked` in the concrete Clight model `clightModel checked (dispatcher checked)`,
and `Source.X.x_clight` of the certified `answer`, `identity`, `choose`, `colorCode`, `pick`,
`classify` and `mixed` at `dispatcher x.certified.program` in
`clightModel x.certified.program (dispatcher x.certified.program)`. Each is one application of the
general theorem, after `IsScalarRuntimeLayer.extend_eq_of_includes` (or
`RefCountRuntimeLayer.extend_eq_of_includes`) rewrites the runtime, or with the inclusions
`dataRuntimeIncludes_dispatcher`. These statements restate the retired theorems
`execution_dispatcher`, `execution_closed_dispatcher`, `returns_dispatcher` and
`Source.X.x_clight_dispatcher` of the modules: the seven at `x.certified.program`, and those of
`EmptyByte.reachesPanic`, `FirstExport`, `KeepOpt` (with `returns_count`), `MkPair32.execution`,
`ToneOf.execution_closed` and `WrapOf.wrapOfExecution_closed`.
-/


namespace CertiLean.EndToEnd.IsSome

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `execution` of `isSome'` at `dispatcher checked`. -/
example
    (primitives : CertiLean.Runtime.Primitives)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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

end CertiLean.EndToEnd.IsSome

namespace CertiLean.EndToEnd.GetOr0

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `execution` of `getOr0` at `dispatcher checked`. -/
example
    (primitives : CertiLean.Runtime.Primitives)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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

end CertiLean.EndToEnd.GetOr0

namespace CertiLean.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `execution` of `emptyByte` at `dispatcher checked`. -/
example
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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
end CertiLean.EndToEnd.EmptyByte

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `execution` of `toneOf` at `dispatcher checked`. -/
example
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (calls :
      CallsRefine checked (dispatcher checked) projectionIds [internalToneDeclaration] functions
        primitives.call)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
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
end CertiLean.EndToEnd.ToneOf

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `execution` of `joinLit` at `dispatcher checked`. -/
example
    (primitives : CertiLean.Runtime.Primitives)
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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

end CertiLean.EndToEnd.JoinLit

namespace CertiLean.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.LoopParameters

/-- `execution_closed` of `flipLoop` at `dispatcher checked`. -/
example
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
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

end CertiLean.EndToEnd.FlipLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.LoopParameters

/-- `execution_closed` of `shiftLoop` at `dispatcher checked`. -/
example
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x y : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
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

end CertiLean.EndToEnd.ShiftLoop

namespace CertiLean.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- `execution` of `firstExport` at `dispatcher checked`. -/
example
    (primitives : CertiLean.Runtime.Primitives)
    (o : Option UInt32) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult :
      ExecResult (CertiLean.Runtime.model primitives.withConcreteReferenceEffects)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives.withConcreteReferenceEffects) JoinEnv.empty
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

end CertiLean.EndToEnd.FirstExport

namespace CertiLean.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- `execution` of `keepOpt` at `dispatcher checked`. -/
example
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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

end CertiLean.EndToEnd.KeepOpt

namespace CertiLean.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- `execution` of `mkPair32` at `dispatcher checked`. -/
example
    {primitives : CertiLean.Runtime.Primitives}
    (laws : DataPrimitiveLaws primitives)
    {a b : Nat}
    (aFits : a < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64)
    (z : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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

end CertiLean.EndToEnd.MkPair32

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `wrapOfExecution_closed` of `wrapOf` at `dispatcher checked`. -/
example
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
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

end CertiLean.EndToEnd.WrapOf

namespace CertiLean.Source.Answer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher)
open CertiLean.EndToEnd.Examples

/-- `answer_clight` at `dispatcher answer.certified.program`. -/
example (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel answer.certified.program (dispatcher answer.certified.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel answer.certified.program (dispatcher answer.certified.program))
        (Clight1FunctionEntry answer.certified.program (dispatcher answer.certified.program))
        (.calling (.internal answer.certified.function) [.int n] continuation
          initialMemory)
        traces (.returning (.int (answer n)) continuation.callContinuation finalMemory) :=
  answer_clight (dispatcher answer.certified.program) n initialMemory continuation

end CertiLean.Source.Answer

namespace CertiLean.Source.Identity

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher)
open CertiLean.EndToEnd.Examples

/-- `identity_clight` at `dispatcher identity.certified.program`. -/
example (n : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel identity.certified.program (dispatcher identity.certified.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel identity.certified.program (dispatcher identity.certified.program))
        (Clight1FunctionEntry identity.certified.program (dispatcher identity.certified.program))
        (.calling (.internal identity.certified.function) [.int n] continuation
          initialMemory)
        traces (.returning (.int (identity n)) continuation.callContinuation finalMemory) :=
  identity_clight (dispatcher identity.certified.program) n initialMemory continuation

end CertiLean.Source.Identity

namespace CertiLean.Source.Choose

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher)
open CertiLean.EndToEnd.Examples

/-- `choose_clight` at `dispatcher choose.certified.program`. -/
example (b : Bool) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel choose.certified.program (dispatcher choose.certified.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel choose.certified.program (dispatcher choose.certified.program))
        (Clight1FunctionEntry choose.certified.program (dispatcher choose.certified.program))
        (.calling (.internal choose.certified.function)
          [.int b.toUInt8.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (choose b x y)) continuation.callContinuation finalMemory) :=
  choose_clight (dispatcher choose.certified.program) b x y initialMemory continuation

end CertiLean.Source.Choose

namespace CertiLean.Source.ColorCode

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher)
open CertiLean.EndToEnd.Examples

/-- `colorCode_clight` at `dispatcher colorCode.certified.program`. -/
example (c : Color)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel colorCode.certified.program (dispatcher colorCode.certified.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel colorCode.certified.program (dispatcher colorCode.certified.program))
        (Clight1FunctionEntry colorCode.certified.program (dispatcher colorCode.certified.program))
        (.calling (.internal colorCode.certified.function)
          [.int c.tag.toUInt32] continuation initialMemory)
        traces (.returning (.int (colorCode c)) continuation.callContinuation finalMemory) :=
  colorCode_clight (dispatcher colorCode.certified.program) c initialMemory continuation

end CertiLean.Source.ColorCode

namespace CertiLean.Source.Pick

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher)
open CertiLean.EndToEnd.Examples

/-- `pick_clight` at `dispatcher pick.certified.program`. -/
example (c : Color) (x y z : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel pick.certified.program (dispatcher pick.certified.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel pick.certified.program (dispatcher pick.certified.program))
        (Clight1FunctionEntry pick.certified.program (dispatcher pick.certified.program))
        (.calling (.internal pick.certified.function)
          [.int c.tag.toUInt32, .int x, .int y, .int z] continuation initialMemory)
        traces (.returning (.int (pick c x y z)) continuation.callContinuation finalMemory) :=
  pick_clight (dispatcher pick.certified.program) c x y z initialMemory continuation

end CertiLean.Source.Pick

namespace CertiLean.Source.Classify

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher)
open CertiLean.EndToEnd.Examples

/-- `classify_clight` at `dispatcher classify.certified.program`. -/
example (c d : Color) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel classify.certified.program (dispatcher classify.certified.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel classify.certified.program (dispatcher classify.certified.program))
        (Clight1FunctionEntry classify.certified.program (dispatcher classify.certified.program))
        (.calling (.internal classify.certified.function)
          [.int c.tag.toUInt32, .int d.tag.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (classify c d x y)) continuation.callContinuation finalMemory) :=
  classify_clight (dispatcher classify.certified.program) c d x y initialMemory continuation

end CertiLean.Source.Classify

namespace CertiLean.Source.Mixed

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher)
open CertiLean.EndToEnd.Examples

/-- `mixed_clight` at `dispatcher mixed.certified.program`. -/
example (c : Color) (b : Bool)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel mixed.certified.program (dispatcher mixed.certified.program))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps
        (clightModel mixed.certified.program (dispatcher mixed.certified.program))
        (Clight1FunctionEntry mixed.certified.program (dispatcher mixed.certified.program))
        (.calling (.internal mixed.certified.function)
          [.int c.tag.toUInt32, .int b.toUInt8.toUInt32] continuation initialMemory)
        traces (.returning (.int (mixed c b)) continuation.callContinuation finalMemory) :=
  mixed_clight (dispatcher mixed.certified.program) c b initialMemory continuation

end CertiLean.Source.Mixed

namespace CertiLean.Source.IsSome

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher dataRuntimeIncludes_dispatcher)
open CertiLean.EndToEnd.IsSome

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

end CertiLean.Source.IsSome

namespace CertiLean.Source.GetOr0

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcher dataRuntimeIncludes_dispatcher)
open CertiLean.EndToEnd.GetOr0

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

end CertiLean.Source.GetOr0
