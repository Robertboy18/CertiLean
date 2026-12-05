/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Cases.Switch
import LeanCodegen.Simulation.Concrete.Data.Root

/-!
# Generated bodies with ifs and switches on bytes

`CasesLineReady` extends the straight-line certificate `StraightLineReady` by
`cases` blocks on a discriminant of LCNF type `UInt8`, every arm of which is
again certified. The emitter lowers such a block to a C `if` when
`caseAlternativesUseSwitch` is false (the alternatives are `[ctor, ctor]` or
`[ctor, default]`) and to a C `switch` otherwise. Lets, ifs and switches nest
to any depth and the chains have any length.

`LocatedEntryRelation.casesLineRecursive` builds the recursive
generated-body simulation (`LocatedRecursive`) of a certified body by
induction on the certificate, from the straight-line steps of
`LeanCodegen.Simulation.Concrete.StraightLine`,
`LocatedRecursiveWith.scalarIf` and
`LocatedEntryRelation.scalarSwitchSimulation`. The induction
hypothesis holds at every execution continuation, so a step may run its
subterms under a continuation other than its own.

`LocatedRoot.body_of_casesLine` attaches that simulation
to the emitted function body; at `CasesLineReady.ofStraightLine` it is the
straight-line theorem.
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

universe u

/--
An impure LCNF body built from the steps of `StraightLineReady` and `cases`
blocks on bytes: nested `let`s of an erased value with an object-represented
destination, a natural literal below `UInt32.size` with an object-represented
destination, or an unboxed scalar literal; `cases` blocks on a discriminant
of type `UInt8` in `directContext` whose alternatives the emitter lowers to a
C `if` (`scalarIf`) or to a C `switch` (`scalarSwitch`), with every arm
certified; and `return`s.
-/
inductive CasesLineReady (directContext : Direct.Context) :
    Code .impure → Prop where
  | return (fvarId : FVarId) :
      CasesLineReady directContext (.return fvarId)
  | erased
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (value : declaration.value = .erased)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : CasesLineReady directContext next) :
      CasesLineReady directContext (.let declaration next)
  | natural
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (value : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : CasesLineReady directContext next) :
      CasesLineReady directContext (.let declaration next)
  | scalar
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (value : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (nextReady : CasesLineReady directContext next) :
      CasesLineReady directContext (.let declaration next)
  | scalarIf
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alt ∈ alternatives, CasesLineReady directContext alt.getCode) :
      CasesLineReady directContext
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
        ∀ alt ∈ alternatives, CasesLineReady directContext alt.getCode) :
      CasesLineReady directContext
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

namespace CasesLineReady

/-- A certified body has no join point outside its `cases` arms. -/
theorem emitJoinPoints_eq
    {directContext : Direct.Context}
    {code : Code .impure}
    (ready : CasesLineReady directContext code) :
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
  | scalarIf =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarSwitch =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

/-- Every straight-line body is certified, in every emitter context. -/
theorem ofStraightLine
    {directContext : Direct.Context}
    {code : Code .impure}
    (ready : StraightLineReady code) :
    CasesLineReady directContext code := by
  induction ready with
  | «return» fvarId =>
      exact .return fvarId
  | erased value objectType _ nextReady =>
      exact .erased value objectType nextReady
  | natural value range objectType _ nextReady =>
      exact .natural value range objectType nextReady
  | scalar value scalarLiteral _ nextReady =>
      exact .scalar value scalarLiteral nextReady

end CasesLineReady

namespace LocatedEntryRelation

/--
**Recursive simulation of bodies with ifs and switches on bytes.**

Every body certified by `CasesLineReady` has the recursive simulation property
`LocatedRecursive`: from every located entry of the body in the generated
function at `functionContinuation`, with a typed source state and a world that
`rootAllocation` extends, every source execution with result `sourceResult` has a
recursive generated-body simulation under `executionContinuation`, which is
independent of `functionContinuation`.

The premises are those of `straightLineRecursive`: the checked program is the
assembled program of `certified`, the emitter context is that of the
declaration, the emitted function shadows no runtime helper, `boxHeader` and
`literalHeader` expose the source-stage `lean_box` and
`lean_unsigned_to_nat`, and `literalRefinement` states that every literal step
of `primitives` is a concrete `LiteralEvaluation`.
-/
theorem casesLineRecursive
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
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {code : Code .impure}
    (ready : CasesLineReady directContext code) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult code := by
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      directContext_eq rfl
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        sourceTyped rootExtension sourceExecution
      exact
        LocatedRecursiveWith.returnLocal (frame := none) (invariant := none) (fvarId := fvarId)
          trivial located sourceTyped rootExtension
          sourceExecution
  | @erased declaration next valueShape objectType _ nextRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        sourceTyped rootExtension sourceExecution
      exact
        LocatedRecursiveWith.boxedScalarLet (frame := none) (invariant := none)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader
          literalRefinement (.of_erased valueShape) (by decide) objectType trivial
          (nextRecursive (executionContinuation := executionContinuation))
          located sourceTyped rootExtension sourceExecution
  | @natural declaration next literal valueShape range objectType _
      nextRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        sourceTyped rootExtension sourceExecution
      exact
        LocatedRecursiveWith.naturalLet (frame := none) (invariant := none)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩
          literalHeader literalRefinement valueShape range objectType trivial
          (nextRecursive (executionContinuation := executionContinuation))
          located sourceTyped rootExtension sourceExecution
  | @scalar declaration next literal valueShape scalarLiteral _
      nextRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        sourceTyped rootExtension sourceExecution
      exact
        LocatedRecursiveWith.scalarLet (frame := none) (invariant := none)
          (certified := certified) ⟨directContext_eq⟩
          literalRefinement valueShape scalarLiteral trivial
          (nextRecursive (executionContinuation := executionContinuation))
          located sourceTyped rootExtension sourceExecution
  | @scalarIf typeName resultType discriminant alternatives discriminantType
      route armsReady armsRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        sourceTyped rootExtension sourceExecution
      exact
        LocatedRecursiveWith.scalarIf (frame := none) (invariant := none) compatibility
          discriminantType route
          (fun alt mem => (armsReady alt mem).emitJoinPoints_eq)
          (fun alt mem =>
            armsRecursive alt mem
              (executionContinuation := executionContinuation))
          located sourceTyped rootExtension sourceExecution
  | @scalarSwitch typeName resultType discriminant alternatives
      discriminantType route armsReady armsRecursive =>
      intro loweringState targetTemps allocation targetMemory sourceState located
        sourceTyped rootExtension sourceExecution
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
                armLocated sourceTyped rootExtension armExecution)

end LocatedEntryRelation

namespace LocatedRoot

/--
**World-indexed bodies with ifs and switches on bytes.**

For an emitted function whose body `code` is a chain of `let`s, `if`s and
`switch`es on bytes ending in `return`s (`CasesLineReady`), entered at its exact
located root with a typed source state, every source execution of `code` with
result `sourceResult` has an exact generated-body certificate for that same
`sourceResult`. The result relation is rooted at any world that the entry
world extends. It is `body_of_located` with the simulation
`LocatedEntryRelation.casesLineRecursive`, whose premises are the remaining ones.
-/
theorem body_of_casesLine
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
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (ready : CasesLineReady directContext code)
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
    LocatedEntryRelation.casesLineRecursive
      (certified := certified) (functionContinuation := continuation)
      (executionContinuation := continuation) checkedProgramInput
      directContext_eq functionNames boxHeader literalHeader
      literalRefinement ready located sourceTyped rootExtension
      sourceExecution

end LocatedRoot

end LeanCodegen.CompCert.V318.Concrete.Runtime
