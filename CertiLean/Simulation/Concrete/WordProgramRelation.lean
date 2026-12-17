/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.WordProgramStore
import CertiLean.EndToEnd.Evaluation.WordRelation

/-! Source and target state relations after a word-literal assignment. -/

namespace CertiLean.CompCert.V318.Concrete.WordProgramBoundary

open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws

variable {program : CheckedProgram}

local notation "ctx" => LP64ClightContext.context
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx

/-- The tagged word let relates the source write and target load for every runtime. -/
theorem smallWordRelatedAssignment (boundary : WordProgramBoundary program) (runtime : Concrete.Runtime.Interface)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (small : value < 2 ^ 63) (shape : decl.value = .lit (.nat value))
    (object : decl.type = ImpureType.object) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    {destinationBlock : Block} (lookup : locals destination.generatedLocal.binding.identifier = some (destinationBlock, objectType))
    {ids : ProjectionHeaderClight.Identifiers} {world : Concrete.Runtime.BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : Concrete.Runtime.GeneratedFunctionStateRelation ids program.composites locals world source memory) :
    ∃ surface statement traces stored later,
      Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value) source source (.tagged value) ∧
      (∀ primitives : CertiLean.Runtime.Primitives,
        EvalLet (CertiLean.Runtime.model (primitives.withConcreteLiteral RuntimeLimits.lean64))
          source decl.type decl.value source (.tagged value)) ∧
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller statement continuation locals temps memory) traces
        (.executing caller .skip continuation locals
          (temps.set (WordNatural.fresh state).identifier (.long (Concrete.Runtime.taggedWord value))) stored) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      world.Extends later ∧ Concrete.Runtime.GeneratedFunctionStateRelation ids program.composites locals later
        (source.write decl.fvarId (.tagged value)) stored ∧
      (source.write decl.fvarId (.tagged value)).read decl.fvarId = some (.tagged value) ∧
      stored.load .int64 destinationBlock 0 = some (.long (Concrete.Runtime.taggedWord value)) ∧
      later.ValueRelation (.tagged value) (.long (Concrete.Runtime.taggedWord value)) := by
  have fits : value < UInt64.size := Nat.lt_trans small (by decide)
  obtain ⟨traces, _, stored, run, silent, effect⟩ := boundary.smallWordStore runtime small caller locals
    temps memory continuation absent relation.callerLocals (WordNatural.fresh state).identifier lookup
    (objectDestination destination object)
  obtain ⟨later, extension, _, paired⟩ := relation.preserveTarget effect.preserved
  refine ⟨_, _, traces, stored, later, WordNatural.emitLet target destination notSmall fits shape,
    WordNatural.lowerPrefix destination fits, .natImmediate small, ?_, run, silent, extension,
    paired.writeAssignLocal lookup decl.fvarId (.tagged value) effect.assigned, ?_, effect.loaded, ?_⟩
  · intro primitives
    rw [shape]
    exact .literal (CertiLean.Runtime.LiteralEvaluation.natImmediate small)
  · simp only [CertiLean.Runtime.State.read_write, ↓reduceIte]
  · exact { representation := .tagged value small, allocated := trivial }

/-- The allocating word let writes related values to the source variable and its Clight local. -/
theorem largeWordRelatedAssignment (boundary : WordProgramBoundary program) (runtime : Concrete.Runtime.Interface)
    (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl) {value : Nat}
    (large : 2 ^ 63 ≤ value) (fits : value < UInt64.size) (shape : decl.value = .lit (.nat value))
    (object : decl.type = ImpureType.object) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    {destinationBlock : Block} (lookup : locals destination.generatedLocal.binding.identifier = some (destinationBlock, objectType))
    {ids : ProjectionHeaderClight.Identifiers} {world : Concrete.Runtime.BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : Concrete.Runtime.GeneratedFunctionStateRelation ids program.composites locals world source memory) :
    ∃ surface statement block stored later evaluated sourceValue,
      Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value) source evaluated sourceValue ∧
      (∀ primitives : CertiLean.Runtime.Primitives,
        EvalLet (CertiLean.Runtime.model (primitives.withConcreteLiteral RuntimeLimits.lean64))
          source decl.type decl.value evaluated sourceValue) ∧
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller statement continuation locals temps memory) (List.replicate 15 runtime.emptyTrace)
        (.executing caller .skip continuation locals (temps.set (WordNatural.fresh state).identifier (.pointer block Offset.zero)) stored) ∧
      world.Extends later ∧ Concrete.Runtime.GeneratedFunctionStateRelation ids program.composites locals later
        (evaluated.write decl.fvarId sourceValue) stored ∧
      (evaluated.write decl.fvarId sourceValue).read decl.fvarId = some sourceValue ∧
      stored.load .int64 destinationBlock 0 = some (.pointer block Offset.zero) ∧
      later.ValueRelation sourceValue (.pointer block Offset.zero) := by
  obtain ⟨block, _, stored, run, effect⟩ := boundary.largeWordStore runtime allocator large fits caller
    locals temps memory continuation absent relation.callerLocals (WordNatural.fresh state).identifier lookup
    (objectDestination destination object)
  obtain ⟨later, extension, paired, related⟩ := relation.allocateMPZAtLast value
    effect.preserved effect.bound effect.valid effect.last
  have notSmall := Nat.not_lt.mpr (Nat.le_trans (by decide : UInt32.size ≤ 2 ^ 63) large)
  refine ⟨_, _, block, stored, later, _, _, WordNatural.emitLet target destination notSmall fits shape,
    WordNatural.lowerPrefix destination fits, .natMPZ large, ?_, run, extension,
    paired.writeAssignLocal lookup decl.fvarId _ effect.assigned, ?_, effect.loaded, related⟩
  · intro primitives
    rw [shape]
    exact .literal (CertiLean.Runtime.LiteralEvaluation.natMPZ large)
  · simp only [CertiLean.Runtime.State.read_write, ↓reduceIte]

/-- Every natural emitted through the word wrapper has a related source write and target load. -/
theorem wordRelatedAssignment (boundary : WordProgramBoundary program) (runtime : Concrete.Runtime.Interface)
    (allocator : Concrete.Runtime.Includes Concrete.Runtime.WordNatRuntimeLayer.Call runtime)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (target : direct.target = LP64ClightContext.context.target) (destination : LetLocal direct ctx state decl) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (fits : value < UInt64.size) (shape : decl.value = .lit (.nat value))
    (object : decl.type = ImpureType.object) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    {destinationBlock : Block} (lookup : locals destination.generatedLocal.binding.identifier = some (destinationBlock, objectType))
    {ids : ProjectionHeaderClight.Identifiers} {world : Concrete.Runtime.BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : Concrete.Runtime.GeneratedFunctionStateRelation ids program.composites locals world source memory) :
    ∃ surface statement traces stored later evaluated sourceValue targetValue,
      Direct.emitLet direct decl = .ok surface ∧
      (ToClight.lowerStatements ctx surface).run state = .ok ([statement], (WordNatural.fresh state).finalState) ∧
      CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat value) source evaluated sourceValue ∧
      (∀ primitives : CertiLean.Runtime.Primitives,
        EvalLet (CertiLean.Runtime.model (primitives.withConcreteLiteral RuntimeLimits.lean64))
          source decl.type decl.value evaluated sourceValue) ∧
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller statement continuation locals temps memory) traces
        (.executing caller .skip continuation locals (temps.set (WordNatural.fresh state).identifier targetValue) stored) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      world.Extends later ∧ Concrete.Runtime.GeneratedFunctionStateRelation ids program.composites locals later
        (evaluated.write decl.fvarId sourceValue) stored ∧
      (evaluated.write decl.fvarId sourceValue).read decl.fvarId = some sourceValue ∧
      stored.load .int64 destinationBlock 0 = some targetValue ∧ later.ValueRelation sourceValue targetValue := by
  by_cases small : value < 2 ^ 63
  · obtain ⟨surface, statement, traces, stored, later, emitted, lowered, literal, evaluated, run,
      silent, extension, paired, read, loaded, related⟩ := boundary.smallWordRelatedAssignment runtime
        target destination notSmall small shape object caller locals temps memory continuation absent lookup relation
    exact ⟨surface, statement, traces, stored, later, source, .tagged value, _, emitted, lowered,
      literal, evaluated, run, silent, extension, paired, read, loaded, related⟩
  · obtain ⟨surface, statement, block, stored, later, sourceAfter, sourceValue, emitted, lowered,
      literal, evaluated, run, extension, paired, read, loaded, related⟩ := boundary.largeWordRelatedAssignment runtime allocator target destination (Nat.le_of_not_lt small) fits shape object caller
        locals temps memory continuation absent lookup relation
    exact ⟨surface, statement, _, stored, later, sourceAfter, sourceValue, .pointer block Offset.zero,
      emitted, lowered, literal, evaluated, run, fun _ member => (List.mem_replicate.mp member).2,
      extension, paired, read, loaded, related⟩

end CertiLean.CompCert.V318.Concrete.WordProgramBoundary
