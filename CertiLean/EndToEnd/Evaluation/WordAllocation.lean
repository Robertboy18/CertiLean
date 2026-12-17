/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordAllocator
import CertiLean.Simulation.Concrete.WordNat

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

structure WordStoreEffect (program : CheckedProgram) (locals : ClightSemantics.LocalEnvironmentData Block)
    (memory : Memory.State) (destination returned : Block) (afterCall stored : Memory.State) : Prop where
  preserved : memory.PreservesExistingBlocks afterCall
  bound : memory.nextBlock.toNat ≤ returned.toNat
  valid : afterCall.validBlock returned
  last : afterCall.nextBlock = FrontendHelpers.positiveSucc returned
  assigned : Memory.assign program.composites objectType afterCall destination Offset.zero .full (.pointer returned Offset.zero) stored
  loaded : stored.load .int64 destination 0 = some (.pointer returned Offset.zero)
  frontier : stored.nextBlock = afterCall.nextBlock
  unchanged : ∀ other, memory.validBlock other → other ≠ destination → memory.AgreesAt stored other
  allocated : Memory.LocalAllocationInvariant program.composites locals stored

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
      WordStoreEffect linked.program locals memory destinationBlock block afterCall stored := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  obtain ⟨block, afterCall, stored, run, effect⟩ := boundary.largeWordStore runtime allocator
    large fits caller locals temps memory continuation absent allocated temporary lookup typed
  exact ⟨block, afterCall, stored, run, effect.preserved, effect.bound, effect.valid, effect.last,
    effect.assigned, effect.loaded, effect.frontier, effect.unchanged, effect.allocated⟩

/-- The allocating word let stores its returned pointer, without modifying any other old block. -/
theorem largeWordAssignment (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl) {value : Nat}
    (large : 2 ^ 63 ≤ value) (fits : value < UInt64.size) (shape : decl.value = .lit (.nat value))
    (object : decl.type = ImpureType.object) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    (allocated : Memory.LocalAllocationInvariant linked.program.composites locals memory) {destinationBlock : Block}
    (lookup : locals destination.generatedLocal.binding.identifier = some (destinationBlock, objectType)) :
    ∃ surface statement block stored, Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller statement continuation locals temps memory) (List.replicate 15 runtime.emptyTrace)
        (.executing caller .skip continuation locals (temps.set (WordNatural.fresh state).identifier (.pointer block Offset.zero)) stored) ∧
      stored.load .int64 destinationBlock 0 = some (.pointer block Offset.zero) ∧
      (∀ other, memory.validBlock other → other ≠ destinationBlock → memory.AgreesAt stored other) ∧
      Memory.LocalAllocationInvariant linked.program.composites locals stored ∧ memory.nextBlock.toNat ≤ block.toNat ∧
      stored.validBlock block ∧ stored.nextBlock = FrontendHelpers.positiveSucc block := by
  obtain ⟨block, _, stored, steps, effect⟩ := linked.largeWordStore valid needed runtime allocator large fits caller
    locals temps memory continuation absent allocated (WordNatural.fresh state).identifier lookup (objectDestination destination object)
  have notSmall := Nat.not_lt.mpr (Nat.le_trans (by decide : UInt32.size ≤ 2 ^ 63) large)
  exact ⟨_, _, block, stored, WordNatural.emitLet target destination notSmall fits shape, WordNatural.lowerPrefix destination fits,
    steps, effect.loaded, effect.unchanged, effect.allocated, effect.bound,
    by simpa only [Memory.State.validBlock, effect.frontier] using effect.valid, effect.frontier.trans effect.last⟩

end CertiLean.EndToEnd.Config.WordLinked
