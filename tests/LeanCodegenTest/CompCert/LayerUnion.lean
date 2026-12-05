/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.IsScalar
import LeanCodegen.Simulation.Concrete.Layers
import LeanCodegen.Simulation.Concrete.Layers.Closure

/-!
# The calls of a runtime layer through `externalUnion`

Each `example` below states one of the retired per-layer `call_external` theorems of
`IsScalarRuntimeLayer`, `CstrToNatRuntimeLayer`, `ScalarBoxingRuntimeLayer`, `StringRuntimeLayer`
and `ClosureRuntimeLayer`, or one of the retired `base_external` theorems of
`CstrToNatRuntimeLayer` and `ClosureRuntimeLayer`. The `extend` of each of these layers is
`externalUnion base (Call base)` (Simulation/Concrete/Layers/Union.lean), so each statement is
proved by one application of `externalCall_externalUnion_right` or
`externalCall_externalUnion_left`. The last example runs `lean_is_scalar` on the tagged scalar
`lean_box 3`.
-/

namespace LeanCodegenTest.CompCert.LayerUnion

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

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

/-- The statement of the retired `CstrToNatRuntimeLayer.base_external`. -/
example
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      base.externalCall external arguments memory trace result finalMemory) :
    (CstrToNatRuntimeLayer.extend base).externalCall external arguments memory trace result
      finalMemory :=
  externalCall_externalUnion_left call

/-- The statement of the retired `CstrToNatRuntimeLayer.call_external`. -/
example
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      CstrToNatRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    (CstrToNatRuntimeLayer.extend base).externalCall external arguments memory trace result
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

end LeanCodegenTest.CompCert.LayerUnion
