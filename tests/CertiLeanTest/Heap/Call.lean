/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Call.Run
import CertiLeanTest.Body.CallSite

/-!
# A counted call

`someCallRun_counted` is a concrete instance of `CountedClightCallRun`. It is the call of the
Clight function of `getOr0` on `some 5` (`CertiLeanTest.Body.CallSite.someCallRun`), whose final
heap is one `Option.some` constructor with count 1. The call is counted from every headroom to
every final headroom `h` with `1 + h < 2 ^ 31`. `someCall_heapBoundary` carries the caller's
`HeapBoundary` through that call (`CountedClightCallRun.heapBoundary`, with `ShapeStep.refl`: the
call keeps the source state). `someCallReturn_counted` is the same call with the continuation
`stop` (`CountedClightCallRun.callReturn`): it returns `5` to `stop`, the form in which
`lean_apply_n` runs the code of a closure.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (HeapBoundary ShapeContext ShapeStep)
open CertiLean.EndToEnd.GetOr0
open CertiLeanTest.Body.CallSite (callProgram callRuntime someCallRun)

namespace CertiLeanTest.Heap.Call

/-- The heap of the argument state of `some 5` holds one object, the `Option.some` constructor
with count 1 and the field `5`, at address 0. -/
theorem someSource_heap (address : Nat) :
    (objectSource (some 5)).1.heap address =
      if address = 0 then
        some
          (CertiLean.Runtime.HeapObject.initialConstructor someInfo
            [.tagged (5 : UInt32).toNat])
      else none :=
  rfl

/-- **A counted call.** The call of `getOr0` on `some 5` is a `CountedClightCallRun` from every
headroom to every final headroom `finalHeadroom` with `1 + finalHeadroom < 2 ^ 31`. -/
theorem someCallRun_counted {headroom finalHeadroom : Nat} (room : 1 + finalHeadroom < 2 ^ 31) :
    CountedClightCallRun callProgram callRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection getOr0.certified.function
      (GeneratedValueType · EndToEnd.uint32) headroom finalHeadroom [(objectSource (some 5)).2]
      (objectSource (some 5)).1 (objectSource (some 5)).1 (.scalar (.uint32 5)) :=
  (someCallRun.entryCountedCallRun headroom).counted_of_constructors fun address object lookup => by
    rw [someSource_heap] at lookup
    split at lookup
    · cases lookup
      exact ⟨⟨_, _, _, rfl⟩, room, by intro uncounted; cases uncounted⟩
    · cases lookup

/-- **A counted call to `stop`.** The call of `getOr0` on `some 5` with the continuation `stop` is
a `CountedClightCallReturn` from every headroom to every final headroom `finalHeadroom` with
`1 + finalHeadroom < 2 ^ 31`, by `CountedClightCallRun.callReturn` on `someCallRun_counted`. -/
theorem someCallReturn_counted {headroom finalHeadroom : Nat} (room : 1 + finalHeadroom < 2 ^ 31) :
    CountedClightCallReturn callProgram callRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection getOr0.certified.function
      (GeneratedValueType · EndToEnd.uint32) headroom finalHeadroom [(objectSource (some 5)).2]
      (objectSource (some 5)).1 (objectSource (some 5)).1 (.scalar (.uint32 5)) :=
  (someCallRun_counted room).callReturn

/--
**The caller's boundary through the call.** Suppose the `HeapBoundary` holds at `headroom` under
`shapes` between the caller state `(objectSource (some 5)).1` and `memory`, every `reserved` block
is valid, and the argument values are related to the argument `some 5` and fixed by the parameter
cast. Then the call of `getOr0` steps back to the caller's frame with the result `5` in the
temporary. The `HeapBoundary` holds again under `shapes` at every final headroom
`finalHeadroom` with `1 + finalHeadroom < 2 ^ 31`, in a world extending `allocation`, with the
`reserved` blocks kept and the result related.
-/
theorem someCall_heapBoundary {headroom finalHeadroom : Nat} {reserved : Block → Prop}
    {shapes : ShapeContext} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel callProgram callRuntime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel callProgram callRuntime)}
    {continuation : ClightSemantics.Continuation (clightModel callProgram callRuntime)}
    {temporary : Clight.Ident}
    (room : 1 + finalHeadroom < 2 ^ 31)
    (boundary :
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection reserved shapes
        headroom allocation (objectSource (some 5)).1 memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation [(objectSource (some 5)).2] argumentValues)
    (casted :
      ArgumentsCasted callProgram callRuntime memory
        (getOr0.certified.function.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel callProgram callRuntime)
        (Clight1FunctionEntry callProgram callRuntime)
        (.calling (.internal getOr0.certified.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection reserved shapes
        finalHeadroom finalAllocation (objectSource (some 5)).1 finalMemory ∧
      finalAllocation.ValueRelation (.scalar (.uint32 5)) resultValue ∧
      GeneratedValueType (.scalar (.uint32 5)) EndToEnd.uint32 :=
  (someCallRun_counted (headroom := headroom) room).heapBoundary boundary valid related casted
    (ShapeStep.refl _)

end CertiLeanTest.Heap.Call
