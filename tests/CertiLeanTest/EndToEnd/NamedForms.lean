/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.IsSome
import CertiLean.EndToEnd.GetOr0
import CertiLean.EndToEnd.JoinLit.Certified
import CertiLean.EndToEnd.FlipLoop.Certified
import CertiLean.EndToEnd.ShiftLoop.Certified
import CertiLean.EndToEnd.EmptyByte
import CertiLeanTest.EndToEnd.ToneOf.Execution

/-!
# The spelled-out forms of the named per-example statements

`IsSome.execution` and `GetOr0.execution` are stated with `ObjectRefines`, the `returns` theorems of
`joinLit`, `flipLoop` and `shiftLoop` with `Returns`, and the closed theorems `execution_closed` of
`flipLoop` and `shiftLoop` and `EmptyByte.execution` with `RefinesFrom`, and the `rootInvariant`
theorems of `emptyByte` and `toneOf` with `SingleParameterRootInvariant`. Each example below states
the theorem without the named concept, with every argument spelled out, and is proved in one line
from the named form: the named forms cover the same runtimes,
primitive sets, memories, continuations and source executions.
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

/-- `execution` with its arguments spelled out. -/
example
    (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (IsScalarRuntimeLayer.extend base)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
        (entryState o) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (IsScalarRuntimeLayer.extend base))
          (Clight1FunctionEntry checked (IsScalarRuntimeLayer.extend base))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory o).2] continuation
            (objectArgument initialMemory o).1)
          traces targetState ∧
        ResultRelation checked
          (IsScalarRuntimeLayer.extend base) primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState :=
  execution base primitives projectionIds literalRefinement o initialMemory continuation _
    sourceExecution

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

/-- `execution` with its arguments spelled out. -/
example
    (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (IsScalarRuntimeLayer.extend base)))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
        (entryState o) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps
          (clightModel checked (IsScalarRuntimeLayer.extend base))
          (Clight1FunctionEntry checked (IsScalarRuntimeLayer.extend base))
          (.calling (.internal lowered.function)
            [(objectArgument initialMemory o).2] continuation
            (objectArgument initialMemory o).1)
          traces targetState ∧
        ResultRelation checked
          (IsScalarRuntimeLayer.extend base) primitives
          Program.GeneratedMainInlineHeader.identifiers.projection continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution base primitives _ ⟨literalRefinement, boxing, rfl⟩ o initialMemory continuation _
    sourceExecution

end CertiLean.EndToEnd.GetOr0

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `returns` with its arguments spelled out. -/
example
    (runtime : Concrete.Runtime.Interface)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal lowered.function)
          [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation initialMemory)
        traces
        (.returning (.int (joinLit b x).toUInt32) continuation.callContinuation
          finalMemory) :=
  returns b x runtime initialMemory continuation

end CertiLean.EndToEnd.JoinLit

namespace CertiLean.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `execution_closed` with its arguments spelled out. -/
example
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
        (boolByteEntryState b x) (LoopParameters.loopCode trueArm) sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal lowered.function)
            [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked runtime closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution_closed b x runtime projectionIds initialMemory continuation sourceExecution

/-- `returns` with its arguments spelled out. -/
example
    (runtime : Concrete.Runtime.Interface)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal lowered.function)
          [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation initialMemory)
        traces
        (.returning (.int (flipLoop b x).toUInt32) continuation.callContinuation
          finalMemory) :=
  returns b x runtime initialMemory continuation

end CertiLean.EndToEnd.FlipLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `execution_closed` with its arguments spelled out. -/
example
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x y : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
        (entryState b x y) (LoopParameters.loopCode trueArm) sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal lowered.function)
            [.int b.toUInt8.toUInt32, .int x.toUInt32, .int y.toUInt32] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked runtime closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution_closed b x y runtime projectionIds initialMemory continuation sourceExecution

/-- `returns` with its arguments spelled out. -/
example
    (runtime : Concrete.Runtime.Interface)
    (b : Bool) (x y : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal lowered.function)
          [.int b.toUInt8.toUInt32, .int x.toUInt32, .int y.toUInt32] continuation
          initialMemory)
        traces
        (.returning (.int (shiftLoop b x y).toUInt32) continuation.callContinuation
          finalMemory) :=
  returns b x y runtime initialMemory continuation

end CertiLean.EndToEnd.ShiftLoop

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

/-- `execution` with every argument explicit. -/
example
    (runtime : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (v : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
        (entryState v) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal lowered.function) [.int v.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked runtime primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  execution primitives v runtime projectionIds initialMemory continuation sourceExecution

/-- `rootInvariant` with every argument explicit. -/
example
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {v : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    AllocationRootRuntimeInvariant checked runtime projectionIds
      directContext lowered.function startState entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
      (entryState v) code :=
  rootInvariant projectionIds entry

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

/-- `rootInvariant` with every argument explicit. -/
example
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {v : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) toneOfLowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    AllocationRootRuntimeInvariant checked runtime projectionIds
      toneOfContext toneOfLowered.function startState entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
      (entryState v) code :=
  rootInvariant projectionIds entry

end CertiLean.EndToEnd.ToneOf
