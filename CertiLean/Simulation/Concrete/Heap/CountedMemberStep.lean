/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.RetainedSuffix

/-!
# Framed counted steps with distinct source invariants

A checked member application and a checked drop can each precede a separately
certified continuation. The source invariants need not agree on either side.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}

    {returnType : Expr} {next : Code .impure}
    {here after : Option (Runtime.State → Prop)}

/-- Consume a checked ordinary member application in a warm module. The
precondition and the transport of source facts come from the same call site. -/
theorem BodyModule.countedPresentStep
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {pre : Name → List Runtime.Value → Runtime.State → Prop}
    (checked : module.checkPresentCallAt P callee.directContext callee.lowered.function
      index declaration next = true)
    (keeps : TieKeeps projectionIds extra)
    (rootWarm : warm reserved rootAllocation rootMemory)
    (entries : CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state →
          EntriesRun (ClightCallRunAt (fun allocation state memory =>
            WithCounts 0 extra allocation state memory ∧
            RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
              allocation state memory) program runtime projectionIds) P name function
            resultTyped arguments state finalState result) P functions primitives.call)
    (site : CountedLetCall primitives pre here after declaration)
    (suffix : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) after
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation next [] none [WithCounts 0 extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) [] none [WithCounts 0 extra] := by
  refine BodyModule.checkPresentCallAt_elim checked ?_
  intro call function found internal notTail types variables declared mask resultType
  exact (LocatedRecursiveWith.ordinaryCallLetStepOn (precondition := pre)
    (good := fun allocation state memory =>
      WithCounts 0 extra allocation state memory ∧
      RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
        allocation state memory)
    (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
      ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
        RootFrame.WarmWithin.existing extension preserved tied.2⟩)
    (fun _ _ _ _ _ _ _ outcome _ _ tied =>
      ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
        outcome.assignment, RootFrame.WarmWithin.assign outcome.destinationLookup
          outcome.assignment tied.2⟩)
    entries call found internal notTail types variables declared mask resultType
    (site.2 _ _ call.value_eq) site.1
    (suffix.change_entryPremise fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
      fun _ _ _ premises extension preserved tied =>
        ⟨tied, premises, rootWarm, extension, preserved⟩

/-- Specialization when the caller is itself a member of the module. -/
theorem BodyModule.countedMemberStep
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {pre : Name → List Runtime.Value → Runtime.State → Prop}
    (checked : module.checkMemberCall P callee.toJoinedCallee index declaration next = true)
    (keeps : TieKeeps projectionIds extra)
    (rootWarm : warm reserved rootAllocation rootMemory)
    (entries : CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state →
          EntriesRun (ClightCallRunAt (fun allocation state memory =>
            WithCounts 0 extra allocation state memory ∧
            RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
              allocation state memory) program runtime projectionIds) P name function
            resultTyped arguments state finalState result) P functions primitives.call)
    (site : CountedLetCall primitives pre here after declaration)
    (suffix : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) after
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation next [] none [WithCounts 0 extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) [] none [WithCounts 0 extra] := by
  unfold BodyModule.checkMemberCall at checked
  simp only [Bool.and_eq_true] at checked
  exact BodyModule.countedPresentStep checked.1.1 keeps rootWarm entries site suffix

/-- Either checked decrement route can transport the source fact to the
separately checked continuation. This also supports a caller executing
with the module's closed call relation. -/
theorem CalleeBodyReadyWith.countedDropStep
    {objectId : FVarId} {tails containers : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {base : Runtime.Primitives}
    (sameDec : primitives.decrement = base.decrement)
    (sameDel : primitives.delete = base.delete)
    (body : CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
      true pointers cells tails true (.dec objectId 1 true false none next))
    (checkedProgramInput : program.input = certified.program)
    (keepsPreserve : KeepsPreserveTarget extra)
    (site : CountedDropFrees projectionIds extra here objectId false after
      (containers := containers))
    (suffix : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) after
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation next [] none [WithCounts 0 extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId 1 true false none next) [] none
      [WithCounts 0 extra] := by
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
  obtain ⟨decrement, release, live, steps, closureHeap⟩ := site
  have dec : Runtime.DecrementRefinement base → Runtime.DecrementRefinement primitives := by
    intro h
    constructor
    · rw [sameDec]
      exact h.decrement
    · rw [sameDel]
      exact h.delete
  apply LocatedRecursiveWith.withCounts_of_counted (otherType := default)
  cases body with
  | checkedDec _ _ runtime_eq includes certificate projectionIds_eq objectLayout refinement _ =>
    subst runtime_eq projectionIds_eq
    exact LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith (certified := certified)
      (fact := InvariantHolds here) (nextFact := InvariantHolds after)
      (dec refinement) checkedProgramInput certificate includes objectLayout namesNodup
      callee.functionNames
      (fun relation holds held => DecrementFreesAt.freeable relation (live holds held))
      steps decrement release keepsPreserve closureHeap
      (LocatedRecursiveWith.counted_of_withCounts suffix)
  | mixedDec _ _ runtime_eq includes site helper refinement _ =>
    subst runtime_eq
    exact LocatedEntryRelation.countedCheckedDecFreeingRecursiveOver (certified := certified)
      (fact := InvariantHolds here) (nextFact := InvariantHolds after)
      (dec refinement) checkedProgramInput (.external site helper) includes namesNodup
      callee.functionNames
      (fun relation holds held => DecrementFreesAt.freeable relation (live holds held))
      steps decrement release keepsPreserve closureHeap
      (LocatedRecursiveWith.counted_of_withCounts suffix)
  | externalDec _ _ includes header refinement _ =>
    exact LocatedEntryRelation.countedDecCallAtRecursiveWith (certified := certified)
      (fact := InvariantHolds here) (nextFact := InvariantHolds after)
      (closures := false) live includes (dec refinement) checkedProgramInput
      header callee.functionNames steps decrement release keepsPreserve closureHeap
      (LocatedRecursiveWith.counted_of_withCounts suffix)

end CertiLean.CompCert.V318.Concrete.Runtime
