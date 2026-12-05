/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.IsScalar

/-!
# The retired `lean_is_scalar` layer characterization

The statement of the retired `IsScalarRuntimeLayer.extend_isScalar_iff`,
with its hypothesis structure `IsScalarRuntimeLayer.Layer`, which nothing else used, spelled out
here: when the base interface has no transition for an external named `lean_is_scalar`, a
`lean_is_scalar` transition of `IsScalarRuntimeLayer.extend base` is exactly a
`IsScalarRuntimeLayer.Call` transition. No library proof needs it: `extend` and the executions of
the helper hold for every base interface.
-/

namespace LeanCodegenTest.CompCert.IsScalarLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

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

end LeanCodegenTest.CompCert.IsScalarLayer
