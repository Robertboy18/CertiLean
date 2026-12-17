/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.WordBoundary
import CertiLean.Runtime.Concrete.Alloc
import CertiLean.Simulation.Concrete.Layers.Union
import CertiLean.ToClight.LP64

namespace CertiLean.CompCert.V318.Concrete.Runtime.WordNatRuntimeLayer

open CertiLean.EmitC

local notation "ctx" => LP64ClightContext.context

def external : Clight.ExternalFunction :=
  ToClight.externalFunction ctx (WordBoundary.bigSpec ctx).name (ToClight.externalSignature (WordBoundary.bigSpec ctx).arguments
    (WordBoundary.bigSpec ctx).result Clight.defaultCallingConvention)

theorem external_eq : external = .external "lean_big_uint64_to_nat" (ToClight.externalSignature
    [ScalarClight.uint64Type] (RuntimeHeaderClight.objectPointerType ctx) Clight.defaultCallingConvention) := rfl

/-- The allocating word call exposes a fresh object pointer, not its private MPZ payload. -/
inductive Call (runtime : Runtime.Interface) : Clight.ExternalFunction → List Value → Memory.State →
    runtime.Trace → Value → Memory.State → Prop
  | allocate {word : UInt64} {memory finalMemory : Memory.State}
      (large : 2 ^ 63 ≤ word.toNat) (transition : ObjectAllocationMemory memory finalMemory) :
      Call runtime external [.long word] memory runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) finalMemory

def extend (base : Runtime.Interface) : Runtime.Interface := externalUnion base (Call base)

theorem transported : Transported Call := by
  intro runtime added name args memory trace result finalMemory call
  cases call with | allocate large transition => exact .allocate large transition

theorem includes (base : Runtime.Interface) : Includes Call (extend base) :=
  includes_externalUnion transported base

theorem step {program : CheckedProgram} {runtime : Runtime.Interface} {entry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    (allocator : Includes Call runtime) {word : UInt64} (large : 2 ^ 63 ≤ word.toNat)
    {memory finalMemory : Memory.State} (transition : ObjectAllocationMemory memory finalMemory)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Step (clightModel program runtime) entry
      (.calling (RuntimeHeaderClight.externalFundef ctx (WordBoundary.bigSpec ctx)) [.long word] continuation memory)
      runtime.emptyTrace (.returning (.pointer memory.nextBlock Offset.zero) continuation finalMemory) := by
  apply ClightSemantics.Step.externalFunction
  exact allocator.call (.allocate large transition)

theorem other_iff {base : Runtime.Interface} {name : Clight.ExternalFunction} (other : name ≠ external)
    {args : List Value} {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} :
    (extend base).externalCall name args memory trace result finalMemory ↔
      base.externalCall name args memory trace result finalMemory := by
  refine ⟨fun call => ?_, Or.inl⟩
  rcases call with old | new
  · exact old
  · cases new; exact (other rfl).elim

end CertiLean.CompCert.V318.Concrete.Runtime.WordNatRuntimeLayer
