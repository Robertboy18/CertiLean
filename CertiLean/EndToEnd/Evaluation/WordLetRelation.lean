/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.WordProgramRelation

namespace CertiLean.EndToEnd.Config.WordLinked

open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws

variable {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}

local notation "ctx" => LP64ClightContext.context
local notation "literalCfg" => Config.mk ctx rfl HeaderStage.clight1 initializers main
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx

/-- The tagged word let relates the source write and target load for every runtime. -/
theorem smallWordRelatedAssignment (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (small : value < 2 ^ 63) (shape : decl.value = .lit (.nat value))
    (object : decl.type = ImpureType.object) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    {destinationBlock : Block} (lookup : locals destination.generatedLocal.binding.identifier = some (destinationBlock, objectType))
    {ids : ProjectionHeaderClight.Identifiers} {world : Concrete.Runtime.BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals world source memory) :
    ∃ surface statement traces stored later,
      Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value) source source (.tagged value) ∧
      (∀ primitives : CertiLean.Runtime.Primitives,
        EvalLet (CertiLean.Runtime.model (primitives.withConcreteLiteral RuntimeLimits.lean64))
          source decl.type decl.value source (.tagged value)) ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller statement continuation locals temps memory) traces
        (.executing caller .skip continuation locals
          (temps.set (WordNatural.fresh state).identifier (.long (Concrete.Runtime.taggedWord value))) stored) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      world.Extends later ∧ Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals later
        (source.write decl.fvarId (.tagged value)) stored ∧
      (source.write decl.fvarId (.tagged value)).read decl.fvarId = some (.tagged value) ∧
      stored.load .int64 destinationBlock 0 = some (.long (Concrete.Runtime.taggedWord value)) ∧
      later.ValueRelation (.tagged value) (.long (Concrete.Runtime.taggedWord value)) := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.smallWordRelatedAssignment runtime target destination notSmall small shape object caller locals temps memory continuation absent lookup relation

/-- The allocating word let writes related values to the source variable and its Clight local. -/
theorem largeWordRelatedAssignment (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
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
    {destinationBlock : Block} (lookup : locals destination.generatedLocal.binding.identifier = some (destinationBlock, objectType))
    {ids : ProjectionHeaderClight.Identifiers} {world : Concrete.Runtime.BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals world source memory) :
    ∃ surface statement block stored later evaluated sourceValue,
      Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value) source evaluated sourceValue ∧
      (∀ primitives : CertiLean.Runtime.Primitives,
        EvalLet (CertiLean.Runtime.model (primitives.withConcreteLiteral RuntimeLimits.lean64))
          source decl.type decl.value evaluated sourceValue) ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller statement continuation locals temps memory) (List.replicate 15 runtime.emptyTrace)
        (.executing caller .skip continuation locals (temps.set (WordNatural.fresh state).identifier (.pointer block Offset.zero)) stored) ∧
      world.Extends later ∧ Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals later
        (evaluated.write decl.fvarId sourceValue) stored ∧
      (evaluated.write decl.fvarId sourceValue).read decl.fvarId = some sourceValue ∧
      stored.load .int64 destinationBlock 0 = some (.pointer block Offset.zero) ∧
      later.ValueRelation sourceValue (.pointer block Offset.zero) := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.largeWordRelatedAssignment runtime allocator target destination large fits shape object caller locals temps memory continuation absent lookup relation

/-- Every natural emitted through the word wrapper has a related source write and target load. -/
theorem wordRelatedAssignment (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size) (shape : decl.value = .lit (.nat value))
    (object : decl.type = ImpureType.object) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    {destinationBlock : Block} (lookup : locals destination.generatedLocal.binding.identifier = some (destinationBlock, objectType))
    {ids : ProjectionHeaderClight.Identifiers} {world : Concrete.Runtime.BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals world source memory) :
    ∃ surface statement traces stored later evaluated sourceValue targetValue,
      Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value) source evaluated sourceValue ∧
      (∀ primitives : CertiLean.Runtime.Primitives,
        EvalLet (CertiLean.Runtime.model (primitives.withConcreteLiteral RuntimeLimits.lean64))
          source decl.type decl.value evaluated sourceValue) ∧
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller statement continuation locals temps memory) traces
        (.executing caller .skip continuation locals (temps.set (WordNatural.fresh state).identifier targetValue) stored) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      world.Extends later ∧ Concrete.Runtime.GeneratedFunctionStateRelation ids linked.program.composites locals later
        (evaluated.write decl.fvarId sourceValue) stored ∧
      (evaluated.write decl.fvarId sourceValue).read decl.fvarId = some sourceValue ∧
      stored.load .int64 destinationBlock 0 = some targetValue ∧ later.ValueRelation sourceValue targetValue := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.wordRelatedAssignment runtime allocator target destination notSmall fits shape object caller locals temps memory continuation absent lookup relation

end CertiLean.EndToEnd.Config.WordLinked
