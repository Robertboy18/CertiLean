/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.WordBoundary
public import CertiLean.Runtime.Concrete.Alloc
public import CertiLean.Runtime.Lowering.LP64
public import CertiLean.Simulation.Concrete.Layers.Union

/-!
# The external call `lean_big_uint64_to_nat` on LP64

`external` is the Clight external function `lean_big_uint64_to_nat` of `WordBoundary.bigSpec` at
the LP64 context, from `uint64_t` to `lean_object *` (`external_eq`). In `lean.h`,
`lean_uint64_to_nat` calls it for the words above `LEAN_MAX_SMALL_NAT`, which is `2 ^ 63 - 1` on
LP64.

`Call` models it for those words only: on `.long word` with `2 ^ 63 ≤ word.toNat` it returns a
pointer to the fresh block `memory.nextBlock` at offset zero, with the empty trace, and the memory
effect of one object allocation (`ObjectAllocationMemory`); the contents of the new object are not
constrained. `extend base` adds these calls to the interface `base` (`externalUnion`), and
`includes` shows that it includes them. `step` is the Clight step of the call in any runtime that
includes them, and `other_iff`: at every other external function, `extend base` has the calls of
`base`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.WordNatRuntimeLayer

open CertiLean.EmitC

local notation "ctx" => LP64ClightContext.context

/-- The Clight external function `lean_big_uint64_to_nat` of `WordBoundary.bigSpec` at the LP64
context: one `uint64_t` argument, a `lean_object *` result and the default calling convention. -/
def external : Clight.ExternalFunction :=
  ToClight.externalFunction ctx (WordBoundary.bigSpec ctx).name (ToClight.externalSignature (WordBoundary.bigSpec ctx).arguments
    (WordBoundary.bigSpec ctx).result Clight.defaultCallingConvention)

/-- `external` is, by `rfl`, the external function named `lean_big_uint64_to_nat` with the
signature from `uint64_t` to `lean_object *` at the default calling convention. -/
theorem external_eq : external = .external "lean_big_uint64_to_nat" (ToClight.externalSignature
    [ScalarClight.uint64Type] (RuntimeHeaderClight.objectPointerType ctx) Clight.defaultCallingConvention) := rfl

/-- The allocating word call exposes a fresh object pointer, not its private MPZ payload. -/
inductive Call (runtime : Runtime.Interface) : Clight.ExternalFunction → List Value → Memory.State →
    runtime.Trace → Value → Memory.State → Prop
  | allocate {word : UInt64} {memory finalMemory : Memory.State}
      (large : 2 ^ 63 ≤ word.toNat) (transition : ObjectAllocationMemory memory finalMemory) :
      Call runtime external [.long word] memory runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) finalMemory

/-- The interface `base` with the calls of `Call base` added to its external calls
(`externalUnion`). -/
def extend (base : Runtime.Interface) : Runtime.Interface := externalUnion base (Call base)

/-- `Call` is `Transported`: a call of `Call` read at `externalUnion runtime added` is a call of
`Call` read at `runtime`. -/
theorem transported : Transported Call := by
  intro runtime added name args memory trace result finalMemory call
  cases call with | allocate large transition => exact .allocate large transition

/-- `extend base` includes the calls of `Call` (`includes_externalUnion`). -/
theorem includes (base : Runtime.Interface) : Includes Call (extend base) :=
  includes_externalUnion transported base

/-- In a runtime that includes `Call`, the Clight call of the external `lean_big_uint64_to_nat` on
`.long word` with `2 ^ 63 ≤ word.toNat` steps, under any continuation and with the empty trace, to
the return of the pointer to `memory.nextBlock` at offset zero in any `finalMemory` that
`ObjectAllocationMemory` relates to `memory`. -/
theorem step {program : CheckedProgram} {runtime : Runtime.Interface} {entry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    (allocator : Includes Call runtime) {word : UInt64} (large : 2 ^ 63 ≤ word.toNat)
    {memory finalMemory : Memory.State} (transition : ObjectAllocationMemory memory finalMemory)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Step (clightModel program runtime) entry
      (.calling (RuntimeHeaderClight.externalFundef ctx (WordBoundary.bigSpec ctx)) [.long word] continuation memory)
      runtime.emptyTrace (.returning (.pointer memory.nextBlock Offset.zero) continuation finalMemory) := by
  apply ClightSemantics.Step.externalFunction
  exact allocator.call (.allocate large transition)

end CertiLean.CompCert.V318.Concrete.Runtime.WordNatRuntimeLayer
