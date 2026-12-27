/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Jump.Calls
public import CertiLean.Simulation.Concrete.Jump.Premised
public import CertiLean.Simulation.Concrete.Jump.Ready
public import CertiLean.Simulation.Concrete.Jump.ScalarPrefix
public import CertiLean.Simulation.Contract.Route

/-!
# Bodies with join points and jumps under entry premises

`JoinBodyReady.framedUnder` simulates the bodies that `JoinBodyReady` certifies at the framed
result relation and with no entry premise. `JoinBodyReady.premisedRecursive` simulates the same
bodies at every result relation `resultRelation` and every list `premises` of entry premises that
survive a jump (`KeepsJump`) and a `let` run as a call and an assignment into a local block
(`KeepsLetAssign`): the join declarations by `LocatedRecursiveWith.joinPoint`, the jumps by
`JumpStructuralEnvironment.premisedJumpRecursive`, the scalar and small natural literal `let`s by
`LocatedRecursiveWith.premisedScalarLet` and `LocatedRecursiveWith.premisedLet`, the `if`s on a
byte by `LocatedRecursiveWith.scalarIfRecursive`; the returns, the leaves and the other `let` steps
are hypotheses of the same form, and the object `cases` are the instance argument
`ObjectCasesPremised` (`Jump/ObjTag.lean`), which holds on the object-tag route
(`ObjectCasesPremised.of_objectTag`, the second `example`) and at the trivial invariant
(`ObjectCasesPremised.true`). Every execution continuation of the body has the call continuation
`returnContinuation`, so the result relation is the same at every step.

`ScalarPrefix.premisedReadStep` is the `let` step of the scalar and `size_t` field reads that
`ScalarPrefix.readCheck` accepts, under every list of entry premises that contains
`ScalarHeapReady` and survives the `let` assignments.

`JoinCallStep.stepRecursiveAt` is the `let` step of every call that `JoinCallStep` accepts,
ordinary or extern, at every entry premise `good` that the argument setup and the store of the
call's result keep, in the form of the premise `stepRecursive` of `premisedRecursive`, from calls
that refine under it (`CallsRefineAt`). `JoinCallStep.scalarHeapStepRecursive` is its instance at
`ScalarHeapReady`, whose setup and store keep it (`ScalarHeapReady.keepsPreserveTarget`,
`ScalarHeapReady.afterCallStore`). The linked header externs refine under it
(`Header.callsRefineAt_externLinks`, the third `example`), and the last `example` gives its
premise `closed` a value.

At `premises := [ScalarHeapReady]` and the result relation `ResultRelationAt ScalarHeapReady`, the
returns are `LocatedRecursiveWith.returnLocal_at`; the first `example` is that instance, for
a body with no leaf whose other `let` steps are field reads, and gives every premise of
`premisedRecursive` and `premisedReadStep` a value but the instance `ObjectCasesPremised`, which
the second `example` gives. They hold for every program, body, join environment and list of
premises.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

namespace JoinBodyReady

/--
**Every body with join points and jumps under entry premises.** A body certified by
`JoinBodyReady … leaf letStep env code` has the simulation `LocatedRecursiveWith` at the root frame
of `reserved`, `rootMemory` and `returnType`, the invariant `invariant`, the result relation
`resultRelation` and the entry premises `premises`, under every source join environment that
extends `env`, every execution continuation with the call continuation `returnContinuation` and
every Clight tail, when the join bodies of `env` have it (the first hypothesis of the conclusion).
The premises survive the jumps (`keepsJump`) and the literal `let`s (`keepsLet`); the returns
(`returnRecursive`), the `leaf` bodies (`leafRecursive`) and the `let`s with `letStep`
(`stepRecursive`) are simulated by the caller, and the object `cases` by the instance
`casesPremised`. By induction on the certificate: a join declaration
adds its body, simulated at `env`, to the join bodies. For every program and body.
-/
theorem premisedRecursive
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
    {functionDeclaration : Decl .impure}
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {root : Option LexicalRoot}
    {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    [casesPremised :
      ObjectCasesPremised invariant program runtime primitives projectionIds directContext
        lowered functionContinuation returnContinuation targetLocals rootAllocation reserved
        rootMemory returnType resultRelation premises root]
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (keepsJump : ∀ premise ∈ premises, KeepsJump premise)
    (keepsLet : ∀ premise ∈ premises, KeepsLetAssign premise)
    (returnRecursive :
      ∀ ⦃fvarId : FVarId⦄, ReturnTypeReadiness.ReturnReady directContext returnType fvarId →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement) (sourceJoins : JoinEnv)
            (sourceResult : ExecResult (Runtime.model primitives)),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
              program runtime primitives projectionIds directContext lowered
              functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
              sourceResult resultRelation (.return fvarId) clightTail root
              (entryPremises := premises))
    (leafRecursive :
      ∀ ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement) (sourceJoins : JoinEnv)
            (sourceResult : ExecResult (Runtime.model primitives)),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
              program runtime primitives projectionIds directContext lowered
              functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
              sourceResult resultRelation code clightTail root (entryPremises := premises))
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves invariant primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement),
            (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model primitives),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                  program runtime primitives projectionIds directContext lowered
                  functionContinuation executionContinuation targetLocals rootAllocation
                  sourceJoins sourceResult resultRelation next clightTail root
                  (entryPremises := premises)) →
            ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model primitives),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                  program runtime primitives projectionIds directContext lowered
                  functionContinuation executionContinuation targetLocals rootAllocation
                  sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
                  (entryPremises := premises))
    {env : JoinEnv} {code : Code .impure}
    (ready : JoinBodyReady invariant primitives directContext returnType leaf letStep env code) :
    (∀ ⦃fvarId : FVarId⦄ ⦃declaration : FunDecl .impure⦄, env fvarId = some declaration →
      JumpPreserves invariant primitives declaration ∧
        ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          bodyContinuation.callContinuation = returnContinuation →
          ∀ {surfaceBody : Surface.Statement} {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext LP64ClightContext.context
                declaration.value surfaceBody bodyInitialState bodyFinalState clightBodies)
            ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation bodyContinuation targetLocals rootAllocation sourceJoins
                sourceResult resultRelation declaration.value bodyLowering.lowering.clightJoins
                root (entryPremises := premises)) →
      ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement) ⦃sourceJoins : JoinEnv⦄,
          JoinEnv.Extends sourceJoins env →
          ∀ sourceResult : ExecResult (Runtime.model primitives),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
              program runtime primitives projectionIds directContext lowered
              functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
              sourceResult resultRelation code clightTail root (entryPremises := premises) := by
  induction ready with
  | leaf ready =>
      exact fun _ _ sameCall clightTail sourceJoins _ sourceResult =>
        leafRecursive ready sameCall clightTail sourceJoins sourceResult
  | «return» fvarId returned =>
      exact fun _ _ sameCall clightTail sourceJoins _ sourceResult =>
        returnRecursive returned sameCall clightTail sourceJoins sourceResult
  | jmp arguments declared =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      refine structural.premisedJumpRecursive argumentsEnvironment header keepsJump ?_ ?_
      · intro selected found
        obtain rfl := sourceExtends.lookup declared found
        exact (bodies declared).1
      · intro selected found bodyContinuation bodySame surfaceBody bodyInitialState
          bodyFinalState clightBodies bodyLowering
        obtain rfl := sourceExtends.lookup declared found
        exact (bodies declared).2 (bodySame.trans sameCall) bodyLowering sourceExtends
          sourceResult
  | @jp env declaration next fresh preserves _ _ bodyRecursive nextRecursive =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      have grows : JoinEnv.Extends (env.insert declaration) env :=
        JoinEnv.Extends.insert_of_fresh fresh
      refine LocatedRecursiveWith.joinPoint
        (nextRecursive ?_ sameCall clightTail (sourceExtends.insert declaration) sourceResult)
      intro fvarId selected found
      by_cases same : (fvarId == declaration.fvarId) = true
      · have selected_eq : selected = declaration := by
          unfold JoinEnv.insert at found
          rw [ite_eq_left same] at found
          exact (Option.some.inj found).symm
        subst selected_eq
        exact ⟨preserves, fun _ bodySame _ _ _ _ bodyLowering _ bodyExtends bodyResult =>
          bodyRecursive bodies bodySame bodyLowering.lowering.clightJoins
            (bodyExtends.trans grows) bodyResult⟩
      · have earlier : env fvarId = some selected := by
          unfold JoinEnv.insert at found
          rw [ite_eq_right same] at found
          exact found
        exact ⟨(bodies earlier).1, fun _ bodySame _ _ _ _ bodyLowering _ bodyExtends bodyResult =>
          (bodies earlier).2 bodySame bodyLowering (bodyExtends.trans grows) bodyResult⟩
  | scalarLiteralLet valueShape scalarLiteral preserves _ nextRecursive =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      exact LocatedRecursiveWith.premisedScalarLet literalEnvironment literalRefinement
        valueShape scalarLiteral preserves keepsLet
        (nextRecursive bodies sameCall clightTail sourceExtends sourceResult)
  | scalarIf discriminantType route armsJoins _ armsRecursive =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      exact LocatedRecursiveWith.scalarIfRecursive compatibility discriminantType route armsJoins
        fun alternative member =>
          armsRecursive alternative member bodies
            ((ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
              executionContinuation).trans sameCall) [] sourceExtends sourceResult
  | naturalLet valueShape range objectType preserves _ nextRecursive =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      exact LocatedRecursiveWith.premisedLet keepsLet preserves
        (fun located sourceTyped sourceExecution simulateNext =>
          LocatedEntryRelation.naturalLetSimulation argumentsEnvironment literalHeader
            literalRefinement valueShape range objectType located sourceTyped sourceExecution
            fun edge valueStep childTyped nextExecution =>
              simulateNext edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation
                edge.execution.targetExecution.destinationLookup
                edge.execution.targetExecution.assignment.assignResult valueStep edge.child
                childTyped nextExecution)
        (nextRecursive bodies sameCall clightTail sourceExtends sourceResult)
  | persistentInc _ nextRecursive =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      exact LocatedEntryRelation.persistentIncRecursiveWith
        (nextRecursive bodies sameCall clightTail sourceExtends sourceResult)
  | stepLet step preserves _ nextRecursive =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      exact stepRecursive step preserves sameCall clightTail
        (fun _ nextExtends nextResult =>
          nextRecursive bodies sameCall clightTail nextExtends nextResult)
        sourceExtends sourceResult
  | objectCases discriminantLookup objectType discriminantShape armsJoins _ armsRecursive =>
      intro bodies executionContinuation sameCall clightTail sourceJoins sourceExtends
        sourceResult
      exact casesPremised.simulate discriminantLookup objectType discriminantShape armsJoins
        sameCall clightTail sourceJoins sourceResult fun alt member _ armCall =>
          armsRecursive alt member bodies armCall [] sourceExtends sourceResult

end JoinBodyReady

section Reads

open CertiLean.CompCert.V318.Concrete.Laws

/--
**A field read under entry premises**, in the form of the `stepRecursive` premise of
`JoinBodyReady.premisedRecursive` at the projection identifiers of the generated-main inline
header: a `let` that `ScalarPrefix.readCheck` accepts (a scalar field read `sproj` or a `size_t`
field read `uproj`) and that keeps the invariant extends the simulation of its continuation under
every join environment that extends `env` to the `let`, at every result relation, Clight tail and
lexical root, under every list of entry premises that contains `ScalarHeapReady` (`scalarReady`)
and survives the `let` assignments (`keeps`): `ScalarPrefix.recursive` at the one-read prefix of
`ScalarPrefix.readCheck_sound`. For every program and body.
-/
theorem ScalarPrefix.premisedReadStep
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {invariant : Runtime.State → Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    (scalarReady : ScalarHeapReady ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise) :
    ∀ ⦃declaration : LetDecl .impure⦄, ScalarPrefix.readCheck declaration = true →
      LetPreserves invariant primitives declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement),
          (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection
                directContext lowered functionContinuation executionContinuation targetLocals
                rootAllocation sourceJoins sourceResult resultRelation next clightTail root
                (entryPremises := premises)) →
          ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection
                directContext lowered functionContinuation executionContinuation targetLocals
                rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
                clightTail root (entryPremises := premises) :=
  fun _ checked preserves _ _ _ _ _ nextRecursive _ sourceExtends sourceResult =>
    ScalarPrefix.recursive certificate composites_eq getters functionNames compatibility
      littleEndian scalarReady keeps
      (ScalarPrefix.readCheck_sound (joinReady := fun _ _ => True) checked preserves .done)
      (nextRecursive sourceExtends sourceResult)

/- `JoinBodyReady.premisedRecursive` at the entry premise `ScalarHeapReady` and the result
relation `ResultRelationAt ScalarHeapReady`, for a body with no leaf whose other `let` steps are
the field reads of `ScalarPrefix.readCheck`, under no join declaration: the premise survives the
jumps (`ScalarHeapReady.keepsJump`) and the `let`s (`ScalarHeapReady.keepsLetAssign`), the reads
are `ScalarPrefix.premisedReadStep`, the returns are `LocatedRecursiveWith.returnLocal_at`
(`EmbeddedConstructorScalarHeapRelation.freeLocals`), and the empty join environment has no join
body. The object `cases` step `casesPremised` is an instance argument: the next `example` gives
it at the entry premise `ScalarHeapReady`. -/
example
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
    {functionDeclaration : Decl .impure}
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {root : Option LexicalRoot}
    [casesPremised :
      ObjectCasesPremised invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation.callContinuation targetLocals rootAllocation
        reserved rootMemory returnType
        (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
          (ResultRelationAt ScalarHeapReady program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection
            executionContinuation.callContinuation targetLocals rootAllocation))
        [ScalarHeapReady] root]
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    {code : Code .impure}
    (ready :
      JoinBodyReady invariant primitives directContext returnType (fun _ => False)
        (fun declaration => ScalarPrefix.readCheck declaration = true) JoinEnv.empty code)
    (clightTail : List Clight.Statement) (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt ScalarHeapReady program runtime primitives
          Program.GeneratedMainInlineHeader.identifiers.projection
          executionContinuation.callContinuation targetLocals rootAllocation))
      code clightTail root (entryPremises := [ScalarHeapReady]) :=
  JoinBodyReady.premisedRecursive argumentsEnvironment header literalHeader structural
    compatibility literalEnvironment literalRefinement
    (fun premise member => by
      rcases List.mem_singleton.mp member with rfl
      exact ScalarHeapReady.keepsJump)
    (fun premise member => by
      rcases List.mem_singleton.mp member with rfl
      exact ScalarHeapReady.keepsLetAssign)
    (fun _ returned _ sameCall _ _ _ => by
      rw [← sameCall]
      exact LocatedRecursiveWith.returnLocal_at
        (fun _ _ _ _ relation released holds =>
          EmbeddedConstructorScalarHeapRelation.freeLocals holds relation released)
        returned)
    (fun _ impossible => False.elim impossible)
    (ScalarPrefix.premisedReadStep certificate composites_eq getters functionNames compatibility
      littleEndian (List.mem_singleton.mpr rfl)
      (fun premise member => by
        rcases List.mem_singleton.mp member with rfl
        exact ScalarHeapReady.keepsLetAssign))
    ready
    (fun _ _ found => by simp [JoinEnv.empty] at found) rfl clightTail
    (JoinEnv.Extends.empty sourceJoins) sourceResult

/- `ObjectCasesPremised.of_objectTag` at the entry premise `ScalarHeapReady`, which survives the
setup call of `lean_obj_tag` (`ScalarHeapReady.keepsPreserveTarget`), at the generated-main
identifiers with the LP64 context facts `IsScalarRuntimeLayer.objectTag_identifier` and
`IsScalarRuntimeLayer.leanObjectType_eq_objectType`; `clight1ObjectTagSlice_of_certificate` gives
the slice for every LP64 complete-program certificate. -/
example {invariant : Runtime.State → Prop} {program : CheckedProgram} {base : Runtime.Interface}
    {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {root : Option LexicalRoot}
    (slice :
      IsScalarRuntimeLayer.Clight1ObjectTagSlice program
        Program.GeneratedMainInlineHeader.identifiers)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent :
      targetLocals Program.GeneratedMainInlineHeader.identifiers.objectTag = none) :
    ObjectCasesPremised invariant program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation returnContinuation targetLocals
      rootAllocation reserved rootMemory returnType resultRelation [ScalarHeapReady] root :=
  ObjectCasesPremised.of_objectTag slice IsScalarRuntimeLayer.objectTag_identifier
    IsScalarRuntimeLayer.leanObjectType_eq_objectType compatibility objectTagAbsent
    fun premise member => by
      rcases List.mem_singleton.mp member with rfl
      exact ScalarHeapReady.keepsPreserveTarget

end Reads

section Calls

/-- The store of a call's result into the destination local of a `LetCallOutcome` keeps
`ScalarHeapReady` with the result written: the destination block is a local block, which no object
of the source heap maps to (`AllocationStateRelation.heapBlock_not_reserved` of the relation after
the store), so the assignment keeps the scalar areas
(`EmbeddedConstructorScalarHeapRelation.assignOther`). -/
theorem ScalarHeapReady.afterCallStore {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {sourceState evaluatedState : Runtime.State}
    {memory : Memory.State} {directContext : Direct.Context} {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
    {result : Runtime.Value}
    (outcome :
      LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
        evaluatedState memory destination result)
    (ready : ScalarHeapReady outcome.laterAllocation evaluatedState outcome.callMemory) :
    ScalarHeapReady outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
      outcome.finalMemory :=
  EmbeddedConstructorScalarHeapRelation.assignOther ready
    (fun _ _ lookup same =>
      outcome.finalRelation.runtime.heapBlock_not_reserved lookup
        (same ▸ ⟨_, _, outcome.destinationLookup⟩))
    outcome.assignment

/--
**The step of every call `let` in a body with join points, under an entry premise `good`**, in
the form of the `stepRecursive` premise of `JoinBodyReady.premisedRecursive` at
`premises := [good]`: when the argument setup of a call keeps `good` (`setupKeeps`) and so does
the store of its result (`storeKeeps`), in the forms that
`LocatedRecursiveWith.callLetAt_of_lowering` takes, for every call relation `R` contained in the
closed calls of `P` (`closed`) whose typed calls refine under `good` (`calls`), a `let` with
`JoinCallStep` has the simulation at the entry premise `good` under every join environment,
execution continuation and Clight tail, from that of its continuation, at every result relation.
Both an ordinary and an extern call are `LocatedRecursiveWith.callLetAt_of_lowering` at `good`,
neither a self tail call. For every program, body and entry premise with those two facts.
-/
theorem JoinCallStep.stepRecursiveAt
    {invariant : Runtime.State → Prop} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {root : Option LexicalRoot}
    {functions : Name → Option Clight.Function} {P : List (Decl .impure)}
    {R : Source.CallRel (Runtime.model primitives)}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {resultRelation :
      ExecResult (Runtime.model { primitives with call := R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          rootAllocation.Extends allocation → InvariantHolds (some invariant) sourceState →
          allocation.Extends laterAllocation →
          laterAllocation.sourceNext = allocation.sourceNext →
          memory.PreservesExistingBlocks laterMemory →
          good allocation sourceState memory → good laterAllocation sourceState laterMemory)
    (storeKeeps :
      ∀ ⦃declaration : LetDecl .impure⦄ ⦃allocation : BlockAllocation⦄
        ⦃sourceState evaluatedState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds (some invariant) (evaluatedState.write declaration.fvarId result) →
          good outcome.laterAllocation evaluatedState outcome.callMemory →
          good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls : CallsRefineAt good program runtime projectionIds P functions R) :
    ∀ ⦃declaration : LetDecl .impure⦄,
      JoinCallStep program primitives directContext lowered.function functions P declaration →
      LetPreserves invariant { primitives with call := R } declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement),
          (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime { primitives with call := R } projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation next clightTail root
                (entryPremises := [good])) →
          ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime { primitives with call := R } projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
                (entryPremises := [good]) := by
  intro declaration step preserves env next executionContinuation _ clightTail nextRecursive
    _ sourceExtends sourceResult
  cases step with
  | ordinary call notCurrent parameterTypes variables resultType =>
      exact LocatedRecursiveWith.callLetAt_of_lowering
        setupKeeps (storeKeeps (declaration := declaration))
        call.toCallLetTarget (calls.callLetRefinesAt _)
        (isTailCall_let_fap call.value_eq notCurrent)
        (CallParameterTypes.of_checkModule parameterTypes)
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
          variables)
        (by
          intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
          exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
            argumentsLowering fresh⟩)
        (fun _ _ _ result _ => CallResultType.of_checkModule resultType result) preserves
        (nextRecursive sourceExtends sourceResult)
  | extern call notCurrent parameterTypes variables externCalls resultType =>
      exact LocatedRecursiveWith.callLetAt_of_lowering
        setupKeeps (storeKeeps (declaration := declaration))
        call.toCallLetTarget (calls.callLetRefinesAt _)
        (isTailCall_let_fap call.value_eq notCurrent)
        (CallParameterTypes.of_checkModule parameterTypes)
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
          variables)
        (by
          intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
            argumentsLowering fresh
          obtain rfl : surfaceArguments = call.surfaceArguments :=
            Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
          exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
        (fun _ _ _ _ called _ =>
          CallResultType.of_checkExtern resultType externCalls (closed _ _ _ _ _ called))
        preserves (nextRecursive sourceExtends sourceResult)

/--
**The step of every call `let` in a body with join points, under the entry premise
`ScalarHeapReady`**: `JoinCallStep.stepRecursiveAt` at `good := ScalarHeapReady`, whose argument
setup keeps it (`ScalarHeapReady.keepsPreserveTarget`) and so does the store of the result
(`ScalarHeapReady.afterCallStore`). For every program and body.
-/
theorem JoinCallStep.scalarHeapStepRecursive
    {invariant : Runtime.State → Prop} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {root : Option LexicalRoot}
    {functions : Name → Option Clight.Function} {P : List (Decl .impure)}
    {R : Source.CallRel (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model { primitives with call := R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls : CallsRefineAt ScalarHeapReady program runtime projectionIds P functions R) :
    ∀ ⦃declaration : LetDecl .impure⦄,
      JoinCallStep program primitives directContext lowered.function functions P declaration →
      LetPreserves invariant { primitives with call := R } declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement),
          (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime { primitives with call := R } projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation next clightTail root
                (entryPremises := [ScalarHeapReady])) →
          ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model { primitives with call := R }),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime { primitives with call := R } projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
                (entryPremises := [ScalarHeapReady]) :=
  JoinCallStep.stepRecursiveAt
    (fun _ _ _ _ _ relation _ _ extension _ preservation ready =>
      ScalarHeapReady.keepsPreserveTarget relation.runtime extension preservation ready)
    (fun _ _ _ _ _ _ _ _ outcome _ _ ready => ScalarHeapReady.afterCallStore outcome ready)
    closed calls

/- The premise `calls` of `JoinCallStep.scalarHeapStepRecursive` at the linked header
externs: `Header.callsRefineAt_externLinks` at `good := ScalarHeapReady`, which survives every
world extension and memory that keeps the existing blocks
(`ScalarHeapReady.keepsPreserveTarget`). -/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Decl .impure)}
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) :
    CallsRefineAt ScalarHeapReady program runtime projectionIds P (fun name => links.lookup name)
      Source.Model.prim :=
  Header.callsRefineAt_externLinks certified program checkedProgramInput header runtime
    projectionIds linked undeclared
    (fun _ _ _ _ _ _ relation ready extension preservation =>
      ScalarHeapReady.keepsPreserveTarget relation extension preservation ready)

/- The premise `closed` of `JoinCallStep.scalarHeapStepRecursive` at the primitives of the source
model with their own call relation: every primitive step is a closed call
(`Source.closedCall_prim`). With the `example` above, both premises of the step hold for the
linked header externs. -/
example {P : List (Decl .impure)} :
    ∀ name arguments state finalState result,
      Source.Model.prim name arguments state finalState result →
        Source.closedCall (rt := Runtime.model Source.Model.prims) P Source.Model.prims.call
          Source.Model.enter Source.Model.leave name arguments state finalState result :=
  fun _ _ _ _ _ call => Source.closedCall_prim call

end Calls

end CertiLean.CompCert.V318.Concrete.Runtime
