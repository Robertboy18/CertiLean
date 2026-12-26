/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.IsScalar
import CertiLean.Simulation.Concrete.Layers
import CertiLean.Simulation.Concrete.Layers.Closure
import CertiLean.Simulation.Concrete.Layers.StringAllocation

section

/-!
# The retired `lean_is_scalar` layer characterization

The statement of the retired `IsScalarRuntimeLayer.extend_isScalar_iff`,
with its hypothesis structure `IsScalarRuntimeLayer.Layer`, which nothing else used, spelled out
here: when the base interface has no transition for an external named `lean_is_scalar`, a
`lean_is_scalar` transition of `IsScalarRuntimeLayer.extend base` is exactly a
`IsScalarRuntimeLayer.Call` transition. No library proof needs it: `extend` and the executions of
the helper hold for every base interface.
-/

namespace CertiLeanTest.CompCert.IsScalarLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The retired `IsScalarRuntimeLayer.Layer`: the base interface has no transition for an external
named `lean_is_scalar`, whatever its signature. -/
structure Layer (base : Runtime.Interface) : Prop where
  baseExcluded :
    ∀ {signature : Clight.Signature}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value},
      ¬ base.externalCall (.external "lean_is_scalar" signature) arguments
          memory trace result finalMemory

/-- The statement of the retired `IsScalarRuntimeLayer.extend_isScalar_iff`. -/
example
    {base : Runtime.Interface}
    (layer : Layer base)
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value} :
    (Runtime.IsScalarRuntimeLayer.extend base).externalCall AdaptedHeader.isScalar arguments memory
        trace result finalMemory ↔
      Runtime.IsScalarRuntimeLayer.Call base AdaptedHeader.isScalar arguments memory trace result
        finalMemory :=
  ⟨fun call => Or.elim call (absurd · layer.baseExcluded) id, Or.inr⟩

end CertiLeanTest.CompCert.IsScalarLayer

end

section

/-!
# The calls of a runtime layer through `externalUnion`

Each `example` below states one of the retired per-layer `call_external` theorems of
`IsScalarRuntimeLayer`, `ScalarBoxingRuntimeLayer`, `StringRuntimeLayer` and `ClosureRuntimeLayer`,
or the retired `base_external` theorem of `ClosureRuntimeLayer`. The `extend` of each of these
layers is `externalUnion base (Call base)` (Simulation/Concrete/Layers/Union.lean), so each statement is
proved by one application of `externalCall_externalUnion_right` or
`externalCall_externalUnion_left`. The last example runs `lean_is_scalar` on the tagged scalar
`lean_box 3`.
-/

namespace CertiLeanTest.CompCert.LayerUnion

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The statement of the retired `IsScalarRuntimeLayer.call_external`. -/
example
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    (IsScalarRuntimeLayer.extend base).externalCall external arguments memory trace result
      finalMemory :=
  externalCall_externalUnion_right call

/-- The statement of the retired `ScalarBoxingRuntimeLayer.call_external`. -/
example
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      ScalarBoxingRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    (ScalarBoxingRuntimeLayer.extend base).externalCall external arguments memory trace result
      finalMemory :=
  externalCall_externalUnion_right call

/-- The statement of the retired `StringRuntimeLayer.call_external`. -/
example
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      StringRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    (StringRuntimeLayer.extend base).externalCall external arguments memory trace result
      finalMemory :=
  externalCall_externalUnion_right call

/-- The statement of the retired `ClosureRuntimeLayer.base_external`. -/
example
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call : base.externalCall external arguments memory trace result finalMemory) :
    (ClosureRuntimeLayer.extend base).externalCall external arguments memory trace result
      finalMemory :=
  externalCall_externalUnion_left call

/-- The statement of the retired `ClosureRuntimeLayer.call_external`. -/
example
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    (ClosureRuntimeLayer.extend base).externalCall external arguments memory trace result
      finalMemory :=
  externalCall_externalUnion_right call

/-- `lean_is_scalar (lean_box 3)` returns 1 in the layer over any base interface. -/
example {base : Runtime.Interface} {memory : Memory.State} :
    (IsScalarRuntimeLayer.extend base).externalCall AdaptedHeader.isScalar
      [.long (UInt64.ofNat 7)] memory base.emptyTrace (.int (UInt32.ofNat 1)) memory :=
  externalCall_externalUnion_right (.tagged (IsScalarRuntimeLayer.taggedWord_odd 3))

end CertiLeanTest.CompCert.LayerUnion

end
