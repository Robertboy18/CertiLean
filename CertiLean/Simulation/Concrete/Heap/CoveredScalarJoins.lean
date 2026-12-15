/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredJoins
import CertiLean.Simulation.Concrete.Heap.CountedScalarProj
import CertiLean.Simulation.Concrete.Closure.RefCountWith
import CertiLean.Runtime.Contract.OwnedBigRun

/-!
# Covered bodies after scalar field reads

A function body often reads scalar fields of an owned object (`let y := sproj[n, k] x`) before a
body of the covered route with join points (`CoveredJoinsReady`), as Lean's structure update
`{ r with text := s }` does to copy the scalar fields of `r` into a fresh object. A scalar read
needs the scalar areas of the constructor objects of the source heap related to the target memory
(`ScalarHeapReady`), which the covered route does not carry.

* `CoveredScalarJoinsReady`: a `CoveredJoinsReadyWith` body with no call in a reset block
  (`resetCalls = false`) after `sproj` and object `oproj` lets in any order, each with a fact
  transport across the write of its local.
* `CoveredScalarJoinsReady.countedReturnRecursiveWith`: such a body has the counted simulation of
  `CoveredJoinsReady.countedReturnRecursive` under the further entry premise `ScalarHeapReady`:
  each `sproj` let is `LocatedEntryRelation.countedScalarProjectionLetRecursiveWith` and each
  `oproj` let `LocatedEntryRelation.countedProjectionLetRecursiveWith`, both at
  `extra := ScalarHeapReady`, and the covered body after them drops the premise
  (`LocatedRecursiveWith.of_entryPremises_imp`).
* `CoveredScalarJoinsReadyWith` and its `countedReturnRecursiveWith`: the same at `resetCalls`,
  so that the reset blocks after the reads may hold the steps that `resetHeldSteps` takes, under
  the laws `ResetCallLaws` of the calls when `resetCalls = true`; `CoveredScalarJoinsReady.toWith`
  and `CoveredScalarJoinsReady.ofWith` identify the case `resetCalls = false` with
  `CoveredScalarJoinsReady`.

It holds for every program, function, fact and body.
-/
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- `CoveredScalarJoinsReady … returnType caller signatures frame finalHeadroom headroom fact code`:
`code` is a body that is ready for the covered route with no call in a reset block
(`CoveredJoinsReadyWith` at `resetCalls = false`) at `fact`, or a
`let y := sproj[n, k] x` whose result type is the expression of the scalar field type `fieldType`
(`typed`), with `k` a multiple of the field's width (`aligned`) and `8 * n + k < 2 ^ 32` (`fit`),
whose read and the write of `y` give `nextFact` from `fact` (`factWrite`), before a body that is
ready at `nextFact`, or a `let y := x.i` (`oproj`) whose result type is an object type, whose
projection and the write of `y` give `nextFact` from `fact` (`factWrite`), before a body that is
ready at `nextFact`. -/
inductive CoveredScalarJoinsReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat) :
    Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop where
  /-- A body that is ready for the covered route at `fact`. -/
  | joins {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
      (ready :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom false headroom fact code) :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact code
  /-- A scalar field read before a body that is ready at `nextFact`. -/
  | scalarProjection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {wordIndex offset : Nat}
      {objectId : FVarId} {fieldType : ScalarFieldType}
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source →
            EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              value →
              nextFact (source.write declaration.fvarId value))
      (nextReady :
        CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom nextFact next) :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact (.let declaration next)
  /-- An object field read before a body that is ready at `nextFact`. -/
  | projection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
          fact source → source.read objectId = some object →
            CertiLean.Runtime.ObjectProjection index object source source result →
            nextFact (source.write declaration.fvarId result))
      (nextReady :
        CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom nextFact next) :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact (.let declaration next)

/-- `CoveredScalarJoinsReadyWith … returnType caller signatures frame finalHeadroom resetCalls
headroom fact code`: `CoveredScalarJoinsReady` with the body after the reads ready for the covered
route at `resetCalls` (`CoveredJoinsReadyWith … resetCalls`), so that at `resetCalls = true` its
reset blocks may hold the steps that `resetHeldSteps` takes (call `let`s, nullary constructors,
releases): `code` is such a body at `fact`, or a scalar field read `let y := sproj[n, k] x`
(`typed`, `aligned`, `fit`, `factWrite`) or an object field read `let y := x.i` (`objectType`,
`factWrite`) before a body that is ready at `nextFact`. -/
inductive CoveredScalarJoinsReadyWith
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat) (resetCalls : Bool) :
    Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop where
  /-- A body that is ready for the covered route at `fact` and `resetCalls`. -/
  | joins {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
      (ready :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom fact code) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code
  /-- A scalar field read before a body that is ready at `nextFact`. -/
  | scalarProjection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {wordIndex offset : Nat}
      {objectId : FVarId} {fieldType : ScalarFieldType}
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source →
            EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              value →
              nextFact (source.write declaration.fvarId value))
      (nextReady :
        CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration next)
  /-- An object field read before a body that is ready at `nextFact`. -/
  | projection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
          fact source → source.read objectId = some object →
            CertiLean.Runtime.ObjectProjection index object source source result →
            nextFact (source.write declaration.fvarId result))
      (nextReady :
        CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration next)

/-- A `CoveredScalarJoinsReady` body is `CoveredScalarJoinsReadyWith` at `resetCalls = false`, with
the same reads and the same body after them, for every program, frame, headroom and fact. -/
theorem CoveredScalarJoinsReady.toWith {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (ready :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact code) :
    CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom false headroom fact code := by
  induction ready with
  | joins ready => exact .joins ready
  | scalarProjection valueShape typed aligned fit factWrite _ ih =>
      exact .scalarProjection valueShape typed aligned fit factWrite ih
  | projection valueShape objectType factWrite _ ih =>
      exact .projection valueShape objectType factWrite ih

/-- A `CoveredScalarJoinsReadyWith` body at `resetCalls = false` is `CoveredScalarJoinsReady`, with
the same reads and the same body after them, for every program, frame, headroom and fact. -/
theorem CoveredScalarJoinsReady.ofWith {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (ready :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom false headroom fact code) :
    CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom fact code := by
  induction ready with
  | joins ready => exact .joins ready
  | scalarProjection valueShape typed aligned fit factWrite _ ih =>
      exact .scalarProjection valueShape typed aligned fit factWrite ih
  | projection valueShape objectType factWrite _ ih =>
      exact .projection valueShape objectType factWrite ih

open CertiLean.EmitC.GeneratedMain in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Soundness of `CoveredScalarJoinsReadyWith`, for all programs.** Under the premises of
`CoveredJoinsReady.countedReturnRecursive` at `resetCalls`, with the laws `ResetCallLaws` of the
calls of `signatures` when `resetCalls = true` (`laws`), and the scalar getters of the header
(`getters`), a `CoveredScalarJoinsReadyWith … resetCalls` body has the counted simulation from
`headroom` to `finalHeadroom` at the fact `fact` under the further entry premise
`ScalarHeapReady`, before every Clight tail `clightTail` that is empty when the body emits no join
point (`tailed`): each scalar field read is
`LocatedEntryRelation.countedScalarProjectionLetRecursiveWith` and each object field read
`LocatedEntryRelation.countedProjectionLetRecursiveWith` (both at `extra := ScalarHeapReady`, kept
by `ScalarHeapReady.keepsLetAssign`), and the body after them is
`CoveredJoinsReady.countedReturnRecursive` at `resetCalls` and `laws`, whose entry premises are
among these (`LocatedRecursiveWith.of_entryPremises_imp`).
-/
theorem CoveredScalarJoinsReadyWith.countedReturnRecursiveWith
    {resetCalls : Bool}
    {ids : DataRuntimeHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection primitives signatures)
    (laws :
      resetCalls = true →
        ResetCallLaws program runtime ids.release.projection primitives signatures)
    (layer : ObjectTagLayer program runtime)
    (objectTagAbsent : targetLocals layer.ids.objectTag = none)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    (ready :
      CoveredScalarJoinsReadyWith certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom resetCalls headroom
        fact code)
    (bounded : 1 + headroom < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives ids.release.projection
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, ScalarHeapReady]) := by
  induction ready generalizing executionContinuation sourceJoins clightTail with
  | joins ready =>
      have body :=
        CoveredJoinsReady.countedReturnRecursive
          (rootAllocation := rootAllocation)
          (reserved := reserved) (rootMemory := rootMemory) (sourceResult := sourceResult)
          (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          projection_eq certificate composites_eq includes
          decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
          incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian runs
          laws layer objectTagAbsent structural ready bounded tailed
      unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
      refine LocatedRecursiveWith.of_entryPremises_imp ?_ body
      intro _ _ _ held premise member
      rcases List.mem_cons.mp member with rfl | member
      · exact held _ (List.mem_cons.mpr (.inl rfl))
      rcases List.mem_singleton.mp member with rfl
      exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  | scalarProjection valueShape typed aligned fit factWrite _ ih =>
      have next :=
        ih (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedScalarProjectionLetRecursiveWith certificate composites_eq
        getters functionNames compatibility valueShape typed aligned fit littleEndian
        (extra := ScalarHeapReady) (fun held => held) ScalarHeapReady.keepsLetAssign factWrite
        next
  | projection valueShape objectType factWrite _ ih =>
      have next :=
        ih (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
        functionNames compatibility valueShape objectType (extra := ScalarHeapReady) factWrite
        (fun _ outcome preservation held =>
          ScalarHeapReady.keepsLetAssign outcome.initialRelation.runtime
            outcome.finalRelation.runtime rfl outcome.allocationExtension preservation
            outcome.destinationLookup outcome.assignment held)
        next

open CertiLean.EmitC.GeneratedMain in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Soundness of `CoveredScalarJoinsReady`, for all programs.** Under the premises of
`CoveredJoinsReady.countedReturnRecursive` and the scalar getters of the header (`getters`), a
`CoveredScalarJoinsReady` body has the counted simulation from `headroom` to `finalHeadroom` at the
fact `fact` under the further entry premise `ScalarHeapReady`, before every Clight tail
`clightTail` that is empty when the body emits no join point (`tailed`):
`CoveredScalarJoinsReadyWith.countedReturnRecursiveWith` at `resetCalls = false` (no laws are
needed) of `CoveredScalarJoinsReady.toWith`.
-/
theorem CoveredScalarJoinsReady.countedReturnRecursiveWith
    {ids : DataRuntimeHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection primitives signatures)
    (layer : ObjectTagLayer program runtime)
    (objectTagAbsent : targetLocals layer.ids.objectTag = none)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    (ready :
      CoveredScalarJoinsReady certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom fact code)
    (bounded : 1 + headroom < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives ids.release.projection
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, ScalarHeapReady]) :=
  CoveredScalarJoinsReadyWith.countedReturnRecursiveWith (resetCalls := false) projection_eq
    certificate composites_eq getters includes decrementRefinement checkedProgramInput directTarget
    exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
    argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader tagHeader setters
    littleEndian runs (fun no => nomatch no) layer objectTagAbsent structural ready.toWith bounded
    tailed

end CertiLean.CompCert.V318.Concrete.Runtime
