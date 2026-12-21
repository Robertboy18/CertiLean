/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordAllocator
import CertiLean.Simulation.Concrete.WordNat

/-! # The allocating branch of the word wrapper

At a runtime that includes `WordNatRuntimeLayer.Call`, for a recording linked with the 64-bit
`clight1` configuration whose file demands the word boundary: `largeWordReturns` shows that the
wrapper on a word at or above `2 ^ 63` returns, in 8 steps with empty traces, a pointer to a block
at or above the old frontier that is the last valid block of the final memory. For locals that
satisfy `LocalAllocationInvariant` and have no local named `lean_uint64_to_nat`,
`largeWordStore` runs the call and the store of its result into an object-pointer local in 15
steps with the effects of `WordProgramBoundary.WordStoreEffect`, and `largeWordAssignment`
applies this, for a direct context with the LP64 target, to the statement lowered from an
object-typed let of a natural literal in `[2 ^ 63, UInt64.size)`, which stores the pointer in the
destination and leaves other valid blocks unchanged.
-/

namespace CertiLean.EndToEnd.Config.WordLinked

open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws

variable {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}

local notation "ctx" => LP64ClightContext.context
local notation "literalCfg" => Config.mk ctx rfl HeaderStage.clight1 initializers main
local notation "wordBody" => UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx

/-- At a runtime admitting the typed allocator, the large branch returns the last freshly allocated block. -/
theorem largeWordReturns (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    {word : UInt64} (large : 2 ^ 63 ≤ word.toNat) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime)) :
    ∃ block finalMemory, ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
      (.calling (.internal wordBody) [.long word] continuation memory) (List.replicate 8 runtime.emptyTrace)
      (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      memory.PreservesExistingBlocks finalMemory ∧ memory.nextBlock.toNat ≤ block.toNat ∧
      finalMemory.validBlock block ∧ finalMemory.nextBlock = FrontendHelpers.positiveSucc block := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.largeWordReturns runtime allocator large memory continuation

/-- At a runtime admitting the typed allocator, the emitted call of the word wrapper for a natural at or above `2 ^ 63`
and the store of its result into the object destination run in fifteen silent steps, with the effects of
`WordProgramBoundary.WordStoreEffect`. -/
theorem largeWordStore (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    {value : Nat} (large : 2 ^ 63 ≤ value) (fits : value < UInt64.size) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    (allocated : Memory.LocalAllocationInvariant linked.program.composites locals memory) (temporary : Clight.Ident)
    {identifier : Clight.Ident} {destinationBlock : Block} (lookup : locals identifier = some (destinationBlock, objectType))
    {left : Clight.Expr} (typed : left = .variable identifier objectType) :
    ∃ block afterCall stored,
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller (.sequence (.sequence .skip (.call (some temporary) WordNatural.functionExpression [WordNatural.argument value]))
          (.assign left (.tempVariable temporary objectType))) continuation locals temps memory) (List.replicate 15 runtime.emptyTrace)
        (.executing caller .skip continuation locals (temps.set temporary (.pointer block Offset.zero)) stored) ∧
      WordProgramBoundary.WordStoreEffect linked.program locals memory destinationBlock block afterCall stored := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.largeWordStore runtime allocator large fits caller locals temps memory continuation absent allocated
    temporary lookup typed

end CertiLean.EndToEnd.Config.WordLinked
