/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordRun
import CertiLean.Simulation.Concrete.WordProgramStore

namespace CertiLean.EndToEnd.Config.WordLinked

open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws

variable {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}

local notation "ctx" => LP64ClightContext.context
local notation "literalCfg" => Config.mk ctx rfl HeaderStage.clight1 initializers main
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordBody" => UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

/-- The emitted designator and constant argument resolve at any word, before the wrapper branches. -/
theorem wordCallResolution (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (absent : locals wordName = none) (value : Nat) :
    Nonempty (ClightSemantics.CallResolution (clightModel linked.program runtime) locals temps memory
      WordNatural.functionExpression [WordNatural.argument value] [ScalarClight.uint64Type] objectType
      Clight.defaultCallingConvention [.long (UInt64.ofNat value)] (.internal wordBody)) := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.wordCallResolution runtime locals temps memory absent value

theorem objectDestination {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (destination : LetLocal direct ctx state decl) (object : decl.type = ImpureType.object) :
    ToClight.localExpr destination.generatedLocal.binding = .variable destination.generatedLocal.binding.identifier objectType := by
  exact WordProgramBoundary.objectDestination destination object

theorem storeObjectResult {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)} {memory afterCall : Memory.State}
    (allocated : Memory.LocalAllocationInvariant program.composites locals memory) {identifier : Clight.Ident} {block : Block}
    (lookup : locals identifier = some (block, objectType)) (preserved : memory.PreservesExistingBlocks afterCall)
    (result : Value) (canonical : Scalar.CanonicalFor objectType result) :
    ∃ stored, Memory.assign program.composites objectType afterCall block Offset.zero .full result stored ∧
      stored.load .int64 block 0 = some result ∧ stored.nextBlock = afterCall.nextBlock ∧
      (∀ other, memory.validBlock other → other ≠ block → memory.AgreesAt stored other) ∧
      Memory.LocalAllocationInvariant program.composites locals stored := by
  exact WordProgramBoundary.storeObjectResult allocated lookup preserved result canonical

structure SmallWordStoreEffect (program : CheckedProgram) (locals : ClightSemantics.LocalEnvironmentData Block)
    (memory : Memory.State) (destination : Block) (value : Nat) (afterCall stored : Memory.State) : Prop where
  preserved : memory.PreservesExistingBlocks afterCall
  assigned : Memory.assign program.composites objectType afterCall destination Offset.zero .full
    (.long (Concrete.Runtime.taggedWord value)) stored
  loaded : stored.load .int64 destination 0 = some (.long (Concrete.Runtime.taggedWord value))
  frontier : stored.nextBlock = afterCall.nextBlock
  unchanged : ∀ other, memory.validBlock other → other ≠ destination → memory.AgreesAt stored other
  allocated : Memory.LocalAllocationInvariant program.composites locals stored

/-- Keep the actual store witness so source-state simulation can account for the changed destination. -/
theorem smallWordStore (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    {value : Nat} (small : value < 2 ^ 63) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    (absent : locals wordName = none)
    (allocated : Memory.LocalAllocationInvariant linked.program.composites locals memory) (temporary : Clight.Ident)
    {identifier : Clight.Ident} {destinationBlock : Block} (lookup : locals identifier = some (destinationBlock, objectType))
    {left : Clight.Expr} (typed : left = .variable identifier objectType) :
    ∃ traces afterCall stored,
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller (.sequence (.sequence .skip (.call (some temporary) WordNatural.functionExpression [WordNatural.argument value]))
          (.assign left (.tempVariable temporary objectType))) continuation locals temps memory) traces
        (.executing caller .skip continuation locals
          (temps.set temporary (.long (Concrete.Runtime.taggedWord value))) stored) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      SmallWordStoreEffect linked.program locals memory destinationBlock value afterCall stored := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  obtain ⟨traces, afterCall, stored, run, silent, effect⟩ := boundary.smallWordStore runtime
    small caller locals temps memory continuation absent allocated temporary lookup typed
  exact ⟨traces, afterCall, stored, run, silent, effect.preserved, effect.assigned, effect.loaded,
    effect.frontier, effect.unchanged, effect.allocated⟩

/-- Executing the actual emitted singleton stores the tagged literal and preserves the other old blocks. -/
theorem smallWordAssignment (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target)
    (destination : LetLocal direct ctx state decl) {value : Nat} (notSmall : ¬ value < UInt32.size)
    (small : value < 2 ^ 63) (shape : decl.value = .lit (.nat value)) (object : decl.type = ImpureType.object)
    (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime)) (absent : locals wordName = none)
    (allocated : Memory.LocalAllocationInvariant linked.program.composites locals memory) {block : Block}
    (lookup : locals destination.generatedLocal.binding.identifier = some (block, objectType)) :
    ∃ surface statement traces finalMemory, Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller statement continuation locals temps memory) traces (.executing caller .skip continuation locals
          (temps.set (WordNatural.fresh state).identifier (.long (Concrete.Runtime.taggedWord value))) finalMemory) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      finalMemory.load .int64 block 0 = some (.long (Concrete.Runtime.taggedWord value)) ∧
      (∀ other, memory.validBlock other → other ≠ block → memory.AgreesAt finalMemory other) ∧
      Memory.LocalAllocationInvariant linked.program.composites locals finalMemory := by
  have fits : value < UInt64.size := Nat.lt_trans small (by decide)
  obtain ⟨traces, _, stored, run, silent, effect⟩ := linked.smallWordStore valid needed runtime small caller locals
    temps memory continuation absent allocated (WordNatural.fresh state).identifier lookup (objectDestination destination object)
  exact ⟨_, _, traces, stored, WordNatural.emitLet target destination notSmall fits shape,
    WordNatural.lowerPrefix destination fits, run, silent, effect.loaded, effect.unchanged, effect.allocated⟩

end CertiLean.EndToEnd.Config.WordLinked
