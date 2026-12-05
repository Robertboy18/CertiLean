/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Cases.Body
import LeanCodegen.Simulation.Concrete.Data.Box
import LeanCodegen.Simulation.Concrete.Data.Ctor
import LeanCodegen.Simulation.Concrete.Data.Runtime
import LeanCodegen.Simulation.Concrete.Data.ScalarSetInternal

/-!
# Generated bodies with constructors and scalar boxing

`DataLineReady directContext readback` extends the certificate
`CasesLineReady` by two `let` steps: a constructor with at least one field
(`lean_alloc_ctor` followed by `lean_ctor_set` for every object argument),
followed by a chain of scalar and `size_t` setters on the new object
(`lean_ctor_set_<type>` and `lean_ctor_set_usize`, `ScalarSetChain`), and
`box` of a scalar (`lean_box*`). Lets, ifs and switches on bytes nest to any
depth and the chains have any length, as for `CasesLineReady`. When
`readback` is `true`, every constructor also has no `size_t` field and fewer
than eight scalar bytes, and every box is of a `UInt8`, `UInt16` or `UInt32`
scalar (`taggedBoxType?`); when it is `false` these premises are void.

`LocatedEntryRelation.dataLineRecursive` builds the recursive
generated-body simulation (`DataLocatedRecursive readback`) of a certified
body by induction on the certificate, for both values of `readback` at once:
from `LocatedEntryRelation.referenceConstructorLetRecursive`,
`ScalarSetChain.writableRecursive` and
`LocatedEntryRelation.boxLetRecursive`, which are proved for
both values, from the steps that
`LocatedEntryRelation.casesLineRecursive` uses at `false` and
from their scalar-heap versions (Data/ScalarRecursive.lean) at `true`, for
any runtime that includes the constructor, the scalar-setter and the
specialized-boxing layers (`DataLineIncludes`, which
`DataRuntimeIncludes.dataLine` derives from the data runtime), and for any
runtime header with the certificates `DataLineHeader`: of the header built
by `Clight1.RuntimeHeader.build` (`DataLineHeader.ofBuild`, every setter
external) or by `DataSetterRuntimeHeaderClight.build`
(`DataLineHeader.ofSetterBuild`, Clight1 bodies for the integer and `size_t`
setters).
`LocatedRoot.body_of_dataLine` attaches that simulation
at `false` to the emitted function body, for the result relation
`ResultRelation`, and
`LocatedRoot.scalarBody_of_dataLine` at `true`, for
`ScalarResultRelation`.

The constructor step relates the new object's tag, object fields, reference
count and header word. At `true`, every step also keeps
`EmbeddedConstructorScalarHeapRelation`: every constructor object of the
source heap has its `size_t` and scalar area read back from its block. The
allocation establishes it for the new object, whose scalar area lies in the
last 8-byte word of the block that `lean_alloc_ctor` zeroes (hence
`usize = 0` and `ssize < 8`); a scalar setter writes the value's bytes into
that area. A returned result therefore relates the scalar areas of the
returned heap in the final memory (`ScalarResultRelation`).

Boxing a `UInt64`, `USize`, `Float` or `Float32` allocates a constructor
object whose scalar area the relation would read back; the step does not
derive that readback from the helper's memory effect, so these boxes are
certified at `false` only.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/--
An impure LCNF body built from the steps of `CasesLineReady` and two more
`let` steps: a constructor with at least one field (`constructor`), whose
continuation starts with a chain of scalar and `size_t` setters on the new
object (`ScalarSetChain`) and then is again certified, and `box` of a scalar
(`box`). When `readback` is `true`, the constructor also has no `size_t`
field and fewer than eight scalar bytes (`noUSize`, `small`) and the box is
of a scalar whose box is a tagged word (`tagged`, `taggedBoxType?`). Every
arm of a `cases` block is again certified.
-/
inductive DataLineReady (directContext : Direct.Context) (readback : Bool) :
    Code .impure → Prop where
  | return (fvarId : FVarId) :
      DataLineReady directContext readback (.return fvarId)
  | erased
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (value : declaration.value = .erased)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : DataLineReady directContext readback next) :
      DataLineReady directContext readback (.let declaration next)
  | natural
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (value : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : DataLineReady directContext readback next) :
      DataLineReady directContext readback (.let declaration next)
  | scalar
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (value : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (nextReady : DataLineReady directContext readback next) :
      DataLineReady directContext readback (.let declaration next)
  | constructor
      {declaration : LetDecl .impure}
      {next tail : Code .impure}
      {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (value : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (noUSize : readback = true → info.usize = 0)
      (small : readback = true → info.ssize < 8)
      (scalarSets : ScalarSetChain declaration.fvarId tail next)
      (tailReady : DataLineReady directContext readback tail) :
      DataLineReady directContext readback (.let declaration next)
  | box
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {sourceType : Expr}
      {valueId : FVarId}
      (value : declaration.value = .box sourceType valueId)
      (tagged : readback = true → taggedBoxType? sourceType = true)
      (nextReady : DataLineReady directContext readback next) :
      DataLineReady directContext readback (.let declaration next)
  | scalarIf
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alt ∈ alternatives, DataLineReady directContext readback alt.getCode) :
      DataLineReady directContext readback
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarSwitch
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = true)
      (armsReady :
        ∀ alt ∈ alternatives, DataLineReady directContext readback alt.getCode) :
      DataLineReady directContext readback
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

namespace DataLineReady

/-- A certified body has no join point outside its `cases` arms. -/
theorem emitJoinPoints_eq
    {directContext : Direct.Context}
    {readback : Bool}
    {code : Code .impure}
    (ready : DataLineReady directContext readback code) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  induction ready with
  | «return» =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | erased _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | natural _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalar _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | constructor _ _ _ _ scalarSets _ tailJoins =>
      simpa only [Direct.emitJoinPoints, scalarSets.emitJoinPoints_eq] using
        tailJoins
  | box _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarIf =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarSwitch =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

end DataLineReady

/--
`DataPrimitiveLaws primitives`: every literal step of `primitives` is a
concrete `LiteralEvaluation RuntimeLimits.lean64` step (`LiteralRefinement`),
every box and unbox step is a concrete one (`BoxingRefinement`), and the byte
order is little-endian.
-/
structure DataPrimitiveLaws (primitives : Runtime.Primitives) : Prop where
  literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64
  boxing : Runtime.BoxingRefinement primitives
  littleEndian : primitives.byteOrder = .little

/--
`DataLineIncludes runtime program ids`: `runtime` includes the constructor
layer (`lean_alloc_ctor`, `lean_ctor_set`), the specialized-boxing layer and
the scalar-setter layer, the runtime layers that a body certified by
`DataLineReady` calls into.
-/
structure DataLineIncludes (runtime : Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    Prop where
  constructor : ConstructorRuntimeLayer.Includes runtime program ids
  scalarBoxing : ScalarBoxingRuntimeLayer.Includes runtime
  scalarSet : ScalarSetRuntimeLayer.Includes runtime program

/-- A runtime that includes every data layer includes the layers of
`DataLineReady` bodies. -/
theorem DataRuntimeIncludes.dataLine
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    (includes : DataRuntimeIncludes runtime program ids) :
    DataLineIncludes runtime program ids :=
  ⟨includes.constructor, includes.scalarBoxing, includes.scalarSet⟩

/--
`DataLineHeader program runtimeHeader`: the header certificates that the
steps of a body certified by `DataLineReady` use in `runtimeHeader`: the
natural-literal helpers (`literal`), `lean_box`, `lean_alloc_ctor` and
`lean_ctor_set` (`objectSet`), the boxing helper of every scalar-boxing type
(`scalarBox`) and the routes of the scalar and `size_t` setter calls of
`program` (`setters`).
-/
structure DataLineHeader (program : CheckedProgram)
    (runtimeHeader : Program.HeaderBoundary) : Type where
  literal :
    Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
      runtimeHeader
  objectSet :
    Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context
      runtimeHeader
  scalarBox :
    ∀ type : Correspondence.ScalarBoxingType,
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type
  setters : ScalarSetters program runtimeHeader

/--
The certificates of a header built by `Clight1.RuntimeHeader.build`, which
declares every scalar and `size_t` setter as an external function.
-/
noncomputable def DataLineHeader.ofBuild
    {program : CheckedProgram}
    {importedInitializationFunctions : List String}
    {runtimeHeader : Program.HeaderBoundary}
    (runtimeHeaderBuild :
      Clight1.RuntimeHeader.build LP64ClightContext.context
          importedInitializationFunctions =
        .ok runtimeHeader) :
    DataLineHeader program runtimeHeader where
  literal :=
    Classical.choice
      (Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _
        runtimeHeaderBuild)
  objectSet :=
    { ids :=
        Classical.choose
          (Clight1.RuntimeHeader.initializationBoundaryCertificate_of_build
            _ _ _ runtimeHeaderBuild)
      initialization :=
        Classical.choose_spec
          (Clight1.RuntimeHeader.initializationBoundaryCertificate_of_build
            _ _ _ runtimeHeaderBuild) }
  scalarBox type :=
    Classical.choice
      (Clight1.ScalarBoxingHeader.boxCertificate_of_build _ _ _ type
        runtimeHeaderBuild)
  setters := .ofBuild runtimeHeaderBuild

/--
The certificates of a header built by `DataSetterRuntimeHeaderClight.build`,
which defines the integer and `size_t` setters as Clight1 bodies and declares
the float setters as external functions, for a program that keeps the
transparent generated-main helpers and has the composites of the
generated-main inline header.
-/
noncomputable def DataLineHeader.ofSetterBuild
    {program : CheckedProgram}
    {importedInitializationFunctions : List String}
    {runtimeHeader : Program.HeaderBoundary}
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (runtimeHeaderBuild :
      GeneratedMain.DataSetterRuntimeHeaderClight.build LP64ClightContext.context
          importedInitializationFunctions =
        .ok runtimeHeader) :
    DataLineHeader program runtimeHeader where
  literal :=
    Classical.choice
      (GeneratedMain.DataSetterRuntimeHeaderClight.literalCertificate_of_build _ _ _
        runtimeHeaderBuild)
  objectSet :=
    { ids :=
        Classical.choose
          (GeneratedMain.DataSetterRuntimeHeaderClight.initializationBoundaryCertificate_of_build
            _ _ _ runtimeHeaderBuild)
      initialization :=
        Classical.choose_spec
          (GeneratedMain.DataSetterRuntimeHeaderClight.initializationBoundaryCertificate_of_build
            _ _ _ runtimeHeaderBuild) }
  scalarBox type :=
    Classical.choice
      (GeneratedMain.DataSetterRuntimeHeaderClight.scalarBoxCertificate_of_build _ _ _ type
        runtimeHeaderBuild)
  setters := .ofSetterBuild emittedProgram composites_eq runtimeHeaderBuild

namespace LocatedEntryRelation

/--
**Recursive simulation of bodies with constructors and scalar boxing.**

Every body certified by `DataLineReady directContext readback` has the
recursive simulation property `DataLocatedRecursive readback`: from every
located entry of the body in the generated function at
`functionContinuation` with a typed source state and a world that
`rootAllocation` extends, whose memory relates the `size_t` and scalar area of
every constructor object of the source heap if `readback` is `true`, every
source execution with result `sourceResult` has a recursive generated-body
simulation under `executionContinuation`, which is independent of
`functionContinuation`, for the result relation
`DataResultRelation readback` (`ScalarResultRelation` at `true`,
`ResultRelation` at `false`).

The premises are `includes`, the inclusion of the constructor,
specialized-boxing and scalar-setter runtime layers in `runtime`
(`DataLineIncludes`); `environment` (the checked program is the assembled
program of `certified`, the emitter context is that of the declaration, and
the emitted function shadows no runtime helper); `header`, the certificates of
`lean_box`, the natural-literal helpers, `lean_alloc_ctor`, `lean_ctor_set`,
the scalar-boxing helpers and the setter routes in the runtime header
(`DataLineHeader`); and `laws`, the literal, boxing and byte-order laws of
`primitives` (`DataPrimitiveLaws`).
-/
theorem dataLineRecursive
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
    {readback : Bool}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : DataLineIncludes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header : DataLineHeader program runtimeHeader)
    (laws : DataPrimitiveLaws primitives)
    {code : Code .impure}
    (ready : DataLineReady directContext readback code) :
    DataLocatedRecursive readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult code := by
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let boxHeader := header.objectSet.toBoxHeader
  let literalHeader := header.literal
  let setterHeader := header.objectSet
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      cases readback
      · exact
          LocatedRecursiveWith.returnLocal (frame := none) (invariant := none) (fvarId := fvarId)
          trivial located sourceTyped rootExtension
            sourceExecution
      · exact
          returnScalarRecursive fvarId located (scalars rfl) sourceTyped
            rootExtension sourceExecution
  | @erased declaration next valueShape objectType _ nextRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      cases readback
      · exact
          LocatedRecursiveWith.boxedScalarLet (frame := none) (invariant := none)
            environment boxHeader laws.literal
            (.of_erased valueShape) (by decide) objectType trivial
            (DataLocatedRecursive.toLocatedRecursive
              (nextRecursive (executionContinuation := executionContinuation)))
            located sourceTyped rootExtension sourceExecution
      · exact
          boxedScalarLetScalarRecursive environment boxHeader laws.literal
            (.of_erased valueShape) (by decide) objectType
            (DataLocatedRecursive.toScalarLocatedRecursive
              (nextRecursive (executionContinuation := executionContinuation)))
            located (scalars rfl) sourceTyped rootExtension sourceExecution
  | @natural declaration next literal valueShape range objectType _
      nextRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      cases readback
      · exact
          LocatedRecursiveWith.naturalLet (frame := none) (invariant := none)
            environment literalHeader laws.literal
            valueShape range objectType trivial
            (DataLocatedRecursive.toLocatedRecursive
              (nextRecursive (executionContinuation := executionContinuation)))
            located sourceTyped rootExtension sourceExecution
      · exact
          naturalLetScalarRecursive environment literalHeader
            laws.literal valueShape range objectType
            (DataLocatedRecursive.toScalarLocatedRecursive
              (nextRecursive (executionContinuation := executionContinuation)))
            located (scalars rfl) sourceTyped rootExtension sourceExecution
  | @scalar declaration next literal valueShape scalarLiteral _
      nextRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      cases readback
      · exact
          LocatedRecursiveWith.scalarLet (frame := none) (invariant := none)
            (certified := certified)
            ⟨environment.directContext_eq⟩ laws.literal valueShape
            scalarLiteral trivial
            (DataLocatedRecursive.toLocatedRecursive
              (nextRecursive (executionContinuation := executionContinuation)))
            located sourceTyped rootExtension sourceExecution
      · exact
          scalarLetScalarRecursive (certified := certified)
            ⟨environment.directContext_eq⟩ laws.literal valueShape
            scalarLiteral
            (DataLocatedRecursive.toScalarLocatedRecursive
              (nextRecursive (executionContinuation := executionContinuation)))
            located (scalars rfl) sourceTyped rootExtension sourceExecution
  | @constructor declaration next tail info arguments valueShape reference
      noUSize small scalarSets _ tailRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      exact
        referenceConstructorLetRecursive (certified := certified)
          includes.constructor environment.checkedProgramInput
          environment.directContext_eq environment.functionNames setterHeader
          valueShape reference noUSize small
          (scalarSets.writableRecursive (certified := certified) (frame := none)
            includes.scalarSet environment header.setters laws.littleEndian
            (WritableLocatedRecursive.of_dataLocatedRecursive _
              (tailRecursive (executionContinuation := executionContinuation))))
          located scalars sourceTyped rootExtension sourceExecution
  | @box declaration next sourceType valueId valueShape tagged _
      nextRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      exact
        boxLetRecursive (certified := certified) includes.scalarBoxing
          header.scalarBox environment.checkedProgramInput
          environment.functionNames laws.boxing laws.littleEndian valueShape
          tagged
          (nextRecursive (executionContinuation := executionContinuation))
          located scalars sourceTyped rootExtension sourceExecution
  | @scalarIf typeName resultType discriminant alternatives discriminantType
      route armsReady armsRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      cases readback
      · exact
          LocatedRecursiveWith.scalarIf (frame := none) (invariant := none) compatibility
          discriminantType route
            (fun alt mem => (armsReady alt mem).emitJoinPoints_eq)
            (fun alt mem =>
              DataLocatedRecursive.toLocatedRecursive
                (armsRecursive alt mem
                  (executionContinuation := executionContinuation)))
            located sourceTyped rootExtension sourceExecution
      · exact
          scalarIfScalarRecursive compatibility discriminantType route
            (fun alt mem => (armsReady alt mem).emitJoinPoints_eq)
            (fun alt mem =>
              DataLocatedRecursive.toScalarLocatedRecursive
                (armsRecursive alt mem
                  (executionContinuation := executionContinuation)))
            located (scalars rfl) sourceTyped rootExtension sourceExecution
  | @scalarSwitch typeName resultType discriminant alternatives
      discriminantType route armsReady armsRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        scalars sourceTyped rootExtension sourceExecution
      exact
        scalarSwitchSimulation located route discriminantType rfl sourceTyped
          sourceExecution
          (by
            intro armLoweringState armContinuation armTail tag armCode
              selection armJoins armLocated armExecution armReturn
            obtain ⟨alt, mem, code_eq⟩ := selectAlt?_mem selection
            subst code_eq
            obtain ⟨surfaceJoins, joinsInitialState, joinsFinalState,
                joinsEmission, joinsLowering⟩ := armJoins
            have surfaceJoins_eq : surfaceJoins = [] :=
              Except.ok.inj
                (joinsEmission.symm.trans (armsReady alt mem).emitJoinPoints_eq)
            subst surfaceJoins_eq
            rw [ToClight.lowerStatements] at joinsLowering
            have armTail_eq : armTail = [] :=
              (congrArg Prod.fst
                (Except.ok.inj
                  (show Except.ok ([], joinsInitialState) = _
                    from joinsLowering))).symm
            subst armTail_eq
            rw [← armReturn]
            exact
              armsRecursive alt mem
                (executionContinuation := armContinuation)
                armLocated scalars sourceTyped rootExtension armExecution)

end LocatedEntryRelation

namespace LocatedRoot

/--
**World-indexed bodies with constructors and scalar boxing.**

For an emitted function whose body `code` is certified by
`DataLineReady directContext false`, entered at its exact located root with
a typed source state, every source execution of `code` with result
`sourceResult` has an exact generated-body certificate for that same
`sourceResult`, for the result relation `ResultRelation` at
the call continuation of the function's continuation. The result relation is
rooted at any world that the entry world extends. The remaining premises are
those of `LocatedEntryRelation.dataLineRecursive`.
-/
theorem body_of_dataLine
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (includes : DataLineIncludes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header : DataLineHeader program runtimeHeader)
    (laws : DataPrimitiveLaws primitives)
    (ready : DataLineReady directContext false code)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located ready.emitJoinPoints_eq fun located =>
    DataLocatedRecursive.toLocatedRecursive
      (LocatedEntryRelation.dataLineRecursive
        (certified := certified) (functionContinuation := continuation)
        (executionContinuation := continuation) includes environment
        header laws ready)
      located sourceTyped rootExtension sourceExecution

/--
**World-indexed bodies with constructors and scalar boxing, with the scalar
readback.**

For an emitted function whose body `code` is certified by
`DataLineReady directContext true`, entered at its exact located root with a
typed source state and an entry memory that relates the `size_t` and scalar
area of every constructor object of the source heap (`scalars`), every
source execution of `code` with result `sourceResult` has an exact
generated-body certificate for that same `sourceResult`, for the result
relation `ScalarResultRelation` at the call continuation of the function's
continuation: a returned result also relates the scalar areas of the
returned heap in the final memory. The result relation is rooted at any
world that the entry world extends. The remaining premises are those of
`LocatedEntryRelation.dataLineRecursive`.
-/
theorem scalarBody_of_dataLine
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (includes : DataLineIncludes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header : DataLineHeader program runtimeHeader)
    (laws : DataPrimitiveLaws primitives)
    (ready : DataLineReady directContext true code)
    (scalars :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
        outerMemory)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ScalarResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located ready.emitJoinPoints_eq fun located =>
    DataLocatedRecursive.toScalarLocatedRecursive
      (LocatedEntryRelation.dataLineRecursive
        (certified := certified) (functionContinuation := continuation)
        (executionContinuation := continuation) includes environment
        header laws ready)
      located scalars sourceTyped rootExtension sourceExecution

end LocatedRoot

end LeanCodegen.CompCert.V318.Concrete.Runtime
