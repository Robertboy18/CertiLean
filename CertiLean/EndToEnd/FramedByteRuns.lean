/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Laws
import CertiLean.Runtime.Concrete.Value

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
