/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Laws
public import CertiLean.Runtime.Concrete.Value

/-! # Obligations for a one-byte function returning a small natural

`FramedByteRuns program function parameter code contract payload` collects four facts about a
function with one `uint8` parameter: the parameter type; `payload byte < smallNatBound` at the
64-bit limits; on the source side, for primitives satisfying `contract`, each execution of `code`
from the empty state with the parameter bound to the byte returns `.tagged (payload byte)` with
an empty heap and allocation cursor 0; and on the target side, for every runtime interface, byte,
memory and continuation, the Clight call on the byte as an `int` returns the tagged word of
`payload byte` and preserves existing blocks. `FramedByteRuns.refines` (in
`EndToEnd.FramedByteRefinement`) derives `Refines` from these facts.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean.Compiler.LCNF CompCert.V318 Concrete

/-- The two operational obligations for a one-byte function returning an immediate Nat.
The contract restricts source primitives only. No target runtime is singled out. -/
structure FramedByteRuns (program : CheckedProgram) (function : Clight.Function)
    (parameter : Param .impure) (code : Code .impure) (contract : CertiLean.Runtime.Primitives → Prop)
    (payload : UInt8 → Nat) : Prop where
  parameterType : parameter.type = ImpureType.uint8
  small : ∀ byte, payload byte < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64
  source : ∀ primitives, contract primitives → ∀ byte outcome,
    Exec (CertiLean.Runtime.model primitives) .empty
      (CertiLean.Runtime.State.empty.write parameter.fvarId (.scalar (.uint8 byte))) code outcome →
    ∃ final : CertiLean.Runtime.State, outcome = .returned (.tagged (payload byte)) final ∧
      final.heap = CertiLean.Runtime.Heap.empty ∧ final.next = 0
  target : ∀ (runtime : Concrete.Runtime.Interface) byte memory continuation,
    ∃ final traces, Memory.State.PreservesExistingBlocks memory final ∧
      ClightSemantics.Steps (clightModel program runtime)
        (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal function) [.int byte.toUInt32] continuation memory) traces
        (.returning (.long (Concrete.Runtime.taggedWord (payload byte))) continuation.callContinuation final)

end CertiLean.EndToEnd
