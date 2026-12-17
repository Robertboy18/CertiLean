/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Cases.Arm
import CertiLean.Simulation.Concrete.StraightLine
import CertiLean.Simulation.Cases.Tag

/-!
# Optimized `if` on a `uint8` discriminant

The emitter lowers a `cases` block with exactly the alternatives
`[ctor, ctor]` or `[ctor, default]` to a C `if` that compares the tag of the
discriminant with the index of the first constructor. For a discriminant of
LCNF type `UInt8` the tag is the byte itself, read from its generated
`unsigned char` local, and case dispatch leaves the target state unchanged.

`uint8Condition` evaluates the lowered condition `tag == pivot` in the
concrete Clight model and computes its truth value from the CompCert LP64
equality law for `unsigned char` (`CaseOperators.laws`).
`LocatedEntryRelation.uint8Tag` reads the tag from the
located entry of the block. `OptimizedIfAlternatives` names the two
alternative lists of the `if` route (`of_route` from `caseAlternativesUseSwitch`),
with the optimized case lowering (`lowering`) and the basic-block simulation
(`basicBlockSimulation`) of both.

`LocatedEntryRelation.scalarIfJoinsSimulationSelected` is the step for the block, proved once
for every result relation, Clight tail and lexical root: if every located entry of the selected
arm, followed by the join points of the arm's lowering, has a recursive simulation under the
continuation of the `if` followed by the tail, so does every located entry of the block; the arm
hypothesis sees the byte that selects the arm. `LocatedEntryRelation.scalarIfSimulation` is its
case where every arm emits no nested join point and the arm hypothesis does not read the
selection. The recursion steps of the located relations are its
instances: `LocatedRecursiveWith.scalarIf` (with `scalarTwoConstructor` at `[ctor, ctor]`) at every
root frame, invariant, result relation and Clight tail, and `scalarIfScalarRecursive`
(Data/ScalarRecursive.lean).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A generated value of LCNF type `UInt8` is an unboxed byte. -/
theorem GeneratedValueType.exists_eq_uint8
    {value : Runtime.Value}
    {sourceType : Expr}
    (typed : GeneratedValueType value sourceType)
    (typeEq : sourceType = ImpureType.uint8) :
    ∃ byte, value = .scalar (.uint8 byte) := by
  cases typed with
  | tagged _ _ emission =>
      subst typeEq
      cases emission.symm.trans
        (rfl : Direct.ofImpureType ImpureType.uint8 = .ok .uint8)
  | heap _ _ emission =>
      subst typeEq
      cases emission.symm.trans
        (rfl : Direct.ofImpureType ImpureType.uint8 = .ok .uint8)
  | scalar scalar =>
      cases scalar with
      | uint8 byte => exact ⟨byte, rfl⟩
      | _ => cases congrArg Direct.ofImpureType? typeEq

/-- The concrete representation of an unboxed byte is its zero-extended word. -/
theorem ValueRelation.eq_int_of_uint8
    {blocks}
    {byte : UInt8}
    {target}
    (related : ValueRelation blocks (.scalar (.uint8 byte)) target) :
    target = .int byte.toUInt32 := by
  cases related
  rfl

/-- Inversion of a source execution of a `cases` block. -/
theorem exists_selected_of_exec_cases
    {rt : RuntimeModel}
    {joins : JoinEnv}
    {state : rt.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {result : ExecResult rt}
    (execution :
      Exec rt joins state
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        result) :
    ∃ discriminantValue tag body,
      rt.read state discriminant = some discriminantValue ∧
        rt.tag discriminantValue state = some tag ∧
        selectAlt? tag alternatives = some body ∧
        Exec rt joins state body result := by
  cases execution with
  | cases hdiscr htag hselect hbody =>
      exact ⟨_, _, _, hdiscr, htag, hselect, hbody⟩

/--
An emitted code body without nested join points lowers to an empty Clight
join-point suffix.
-/
theorem _root_.CertiLean.EmitC.Simulation.EmittedCodeLowering.clightJoins_eq_nil
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {bodyInitialState bodyFinalState : ToClight.State}
    {clightBody : Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        bodyInitialState bodyFinalState clightBody)
    (joins : Direct.emitJoinPoints directContext code = .ok []) :
    lowering.clightJoins = [] := by
  have surfaceJoins_eq : lowering.surfaceJoins = [] :=
    Except.ok.inj (lowering.joinsEmission.symm.trans joins)
  have joinsLowering := lowering.joinsLowering
  rw [surfaceJoins_eq, ToClight.lowerStatements] at joinsLowering
  exact
    (congrArg Prod.fst
      (Except.ok.inj
        (show Except.ok ([], lowering.basicFinalState) = _
          from joinsLowering))).symm

/-- The LP64 Clight type of the surface type `uint8_t` is `unsigned char`. -/
theorem ofType_uint8_lp64 :
    ToClight.ofType LP64ClightContext.context .uint8 =
      .ok (.int .i8 .unsigned Clight.noAttr) := by
  simp [ToClight.ofType, Pure.pure, Except.pure]

/-- The LP64 Clight type of the surface type `int` is `int`. -/
theorem ofType_signedInt_lp64 :
    ToClight.ofType LP64ClightContext.context (.int .signed) =
      .ok (ToClight.intType .signed) := by
  simp [ToClight.ofType, ToClight.intType,
    Pure.pure, Except.pure]

/--
In the concrete Clight model, `==` of an `unsigned char` byte with an
LP64-supported natural literal is defined.
-/
theorem exists_binary_equal_uint8_emittedNatLiteral
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (byte : UInt8)
    {pivot : Nat}
    (supported :
      EmittedNatLiteralSupported LP64ClightContext.context pivot) :
    ∃ condition,
      (clightModel program runtime).binary .equal
          ((clightModel program runtime).intValue byte.toUInt32)
          (.int .i8 .unsigned Clight.noAttr)
          (emittedNatLiteralValue (clightModel program runtime)
            LP64ClightContext.context pivot)
          (emittedNatLiteralClightExpr LP64ClightContext.context pivot).typeOf
          memory =
        some condition := by
  have fit :=
    emittedNatLiteralSupported_lp64_lt LP64ClightContext.context pivot rfl
      supported
  rw [emittedNatLiteralValue_lp64 _ _ pivot rfl fit,
    emittedNatLiteralClightExpr_lp64 _ pivot rfl fit]
  by_cases intFit : pivot < 2 ^ 31
  · simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.binary,
      Scalar.compare, Scalar.binaryArithmetic, Scalar.evaluateWord,
      Scalar.cast, Scalar.valueOfBool, Scalar.compareWord,
      ToClight.intType, typeConversion,
      removeAttributes, changeAttributes, classifyCompare,
      classifyBinaryArithmetic, binaryArithmeticType, classifyCast,
      Scalar.comparisonOfOperation]
  · simp [intFit, Clight.Expr.typeOf, clightModel, Scalar.binary,
      Scalar.compare, Scalar.binaryArithmetic, Scalar.cast,
      Scalar.valueOfBool, typeConversion, removeAttributes,
      changeAttributes, classifyCompare, classifyBinaryArithmetic,
      binaryArithmeticType, classifyCast, Scalar.comparisonOfOperation,
      Scalar.evaluateWord, Scalar.compareWord]

/--
**The optimized-`if` condition on a byte.** In the concrete Clight model, let
`tag` be an expression of type `unsigned char` that evaluates to the byte
`byte`, and `pivot` a natural literal supported by LP64. The lowered
condition `tag == pivot` of type `int` evaluates to a value whose truth value
is `decide (pivot = byte.toNat)`.
-/
theorem uint8Condition
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {tag : Clight.Expr}
    {pivot : Nat}
    (byte : UInt8)
    (tagType : tag.typeOf = .int .i8 .unsigned Clight.noAttr)
    (evalTag :
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps
        memory tag (.int byte.toUInt32))
    (supported :
      EmittedNatLiteralSupported LP64ClightContext.context pivot) :
    ∃ condition,
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps
          memory
          (.binary .equal tag
            (emittedNatLiteralClightExpr LP64ClightContext.context pivot)
            (ToClight.intType .signed))
          condition ∧
        (clightModel program runtime).boolValue condition
            (ToClight.intType .signed) memory =
          some (decide (pivot = byte.toNat)) := by
  obtain ⟨condition, binary⟩ :=
    exists_binary_equal_uint8_emittedNatLiteral program runtime memory byte
      supported
  refine ⟨condition, ?_, ?_⟩
  · refine
      .binary evalTag
        (evalEmittedNatLiteral _ LP64ClightContext.context locals temps
          memory pivot) ?_
    rw [tagType]
    exact binary
  · rw [← natBEq_eq_decide]
    exact
      (CertiLean.CompCert.V318.Concrete.Laws.CaseOperators.laws
        program runtime).toUnsignedCaseOperatorLaws.equal_uint8 byte
        supported binary

/--
The optimized-`if` condition on a tag that lowers to `tag` without setup or
state change lowers to `tag == pivot` of type `int`, without setup or state
change, when the surface literal is the emitted natural literal `pivot`.
-/
theorem lowerExpr_uint8Condition
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {surfaceTag literal : Surface.Expr}
    {tag : Clight.Expr}
    {pivot : Nat}
    {state : ToClight.State}
    (tagLowering :
      (ToClight.lowerExpr LP64ClightContext.context surfaceTag).run state =
        .ok ({ setup := [], value := tag }, state))
    (literalEmission :
      Direct.natLiteral directContext pivot = .ok literal) :
    (ToClight.lowerExpr LP64ClightContext.context
        (.binary .equal surfaceTag literal (.int .signed))).run state =
      .ok
        ({ setup := []
           value :=
            .binary .equal tag
              (emittedNatLiteralClightExpr LP64ClightContext.context pivot)
              (ToClight.intType .signed) },
          state) :=
  lowerTagEquality (tagResult := { setup := [], value := tag }) tagLowering
    (lowerEmittedNatLiteral directContext LP64ClightContext.context
      compatibility pivot literal state literalEmission)
    ofType_signedInt_lp64

/--
`OptimizedIfAlternatives alternatives info thenCode elseCode`: the alternatives of a `cases` block
are one of the two lists the emitter lowers to a C `if` on the tag (`caseAlternativesUseSwitch`
is `false`): `[.ctorAlt info thenCode, .ctorAlt secondInfo elseCode]` (`twoConstructors`) or
`[.ctorAlt info thenCode, .default elseCode]` (`constructorDefault`). The `if` compares the tag
with `info.cidx` and runs `thenCode` on equality and `elseCode` otherwise.
-/
inductive OptimizedIfAlternatives :
    List (Alt .impure) → CtorInfo → Code .impure → Code .impure → Prop
  /-- Two constructor arms. -/
  | twoConstructors (firstInfo secondInfo : CtorInfo) (firstBody secondBody : Code .impure) :
      OptimizedIfAlternatives [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]
        firstInfo firstBody secondBody
  /-- A constructor arm and a default arm. -/
  | constructorDefault (info : CtorInfo) (thenCode elseCode : Code .impure) :
      OptimizedIfAlternatives [.ctorAlt info thenCode, .default elseCode] info thenCode elseCode

namespace OptimizedIfAlternatives

/-- Alternatives that `caseAlternativesUseSwitch` sends to the `if` route are optimized-`if`
alternatives. -/
theorem of_route {alternatives : List (Alt .impure)}
    (route : caseAlternativesUseSwitch alternatives = false) :
    ∃ info thenCode elseCode, OptimizedIfAlternatives alternatives info thenCode elseCode := by
  match alternatives, route with
  | [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody], _ =>
      exact ⟨_, _, _, .twoConstructors firstInfo secondInfo firstBody secondBody⟩
  | [.ctorAlt info thenCode, .default elseCode], _ =>
      exact ⟨_, _, _, .constructorDefault info thenCode elseCode⟩
  | [], route | [.default _], route | [.ctorAlt _ _], route
  | .default _ :: _ :: _, route | _ :: _ :: _ :: _, route =>
      simp [caseAlternativesUseSwitch] at route

/-- The checked lowering of a `cases` block with optimized-`if` alternatives is the optimized
case lowering at the pivot `info.cidx` (`CasesLowering.twoConstructors`,
`CasesLowering.constructorDefault`). -/
theorem lowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {info : CtorInfo}
    {thenCode elseCode selectedBody : Code .impure}
    {runtimeTag : Nat}
    (shape : OptimizedIfAlternatives alternatives info thenCode elseCode)
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩))
    (selection : selectAlt? runtimeTag alternatives = some selectedBody) :
    Nonempty
      (OptimizedCaseLowering directContext clightContext
        initialState parent.finalState runtimeTag info.cidx
        parent.tagExpression thenCode elseCode selectedBody
        parent.surfaceStatement parent.clightStatement) := by
  cases shape
  · exact parent.twoConstructors selection
  · exact parent.constructorDefault selection

/-- **The optimized-`if` basic block.** From an optimized case lowering of optimized-`if`
alternatives, the generated simulation of the selected body, the source read of the
discriminant and its tag, the condition setup steps and the condition value with truth value
`decide (info.cidx = sourceTag)`, the `cases` block has a basic-block simulation
(`BasicBlockSimulation.optimizedTwoConstructorCases`,
`BasicBlockSimulation.optimizedConstructorDefaultCases`). -/
theorem basicBlockSimulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation : ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals branchLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps branchTemps : ClightSemantics.TempEnvironment model}
    {initialMemory branchMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {sourceDiscriminant : rt.Value}
    {sourceTag : Nat}
    {typeName : Name}
    {resultType : Lean.Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {info : CtorInfo}
    {thenCode elseCode selectedBody : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        branchLocals branchTemps branchMemory
        sourceJoins sourceState selectedBody sourceResult bodyTail}
    {tagExpression : Surface.Expr}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {conditionValue : model.Value}
    {setupTraces : List model.Trace}
    (shape : OptimizedIfAlternatives alternatives info thenCode elseCode)
    (generated : GeneratedCodeBodySimulation simulation)
    (tagEmission : Direct.emitTag directContext discriminant = .ok tagExpression)
    (optimized :
      OptimizedCaseLowering directContext clightContext initialLoweringState
        finalLoweringState sourceTag info.cidx tagExpression thenCode elseCode selectedBody
        surfaceStatement clightStatement)
    (bodyInitial :
      if info.cidx = sourceTag then
        generated.bodyInitialLoweringState = optimized.conditionState
      else
        generated.bodyInitialLoweringState = optimized.thenState)
    (sourceRead : rt.read sourceState discriminant = some sourceDiscriminant)
    (sourceTagRead : rt.tag sourceDiscriminant sourceState = some sourceTag)
    (selection : selectAlt? sourceTag alternatives = some selectedBody)
    (setup :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.makeSeq optimized.conditionResult.setup)
          (.sequence
            (.ifThenElse optimized.conditionResult.value
              optimized.thenStatement optimized.elseStatement)
            continuation)
          initialLocals initialTemps initialMemory)
        setupTraces
        (.executing function .skip
          (.sequence
            (.ifThenElse optimized.conditionResult.value
              optimized.thenStatement optimized.elseStatement)
            continuation)
          branchLocals branchTemps branchMemory))
    (evaluation :
      ClightSemantics.EvalExpr model branchLocals branchTemps branchMemory
        optimized.conditionResult.value conditionValue)
    (comparison :
      model.boolValue conditionValue optimized.conditionResult.value.typeOf branchMemory =
        some (decide (info.cidx = sourceTag))) :
    Nonempty
      (BasicBlockSimulation resultRelation directContext clightContext
        initialLoweringState functionEntry function continuation
        initialLocals initialTemps initialMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) sourceResult) := by
  cases shape
  · exact ⟨.optimizedTwoConstructorCases generated tagEmission optimized.thenEmission
      optimized.elseEmission optimized.literalEmission optimized.conditionLowering
      optimized.thenLowering optimized.elseLowering bodyInitial sourceRead sourceTagRead
      selection setup evaluation comparison⟩
  · exact ⟨.optimizedConstructorDefaultCases generated tagEmission optimized.thenEmission
      optimized.elseEmission optimized.literalEmission optimized.conditionLowering
      optimized.thenLowering optimized.elseLowering bodyInitial sourceRead sourceTagRead
      selection setup evaluation comparison⟩

end OptimizedIfAlternatives

namespace LocatedEntryRelation

/--
**The tag of a byte discriminant.** At a located entry of a `cases` block on
a discriminant of LCNF type `UInt8` that holds the byte `byte`, the emitted
tag expression lowers without setup or state change to a Clight expression of
type `unsigned char` that evaluates to `byte` zero-extended to an `int` word.
-/
theorem uint8Tag
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {tagExpression : Surface.Expr}
    {byte : UInt8}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail root)
    (tagEmission :
      Direct.emitTag directContext discriminant = .ok tagExpression)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (sourceRead :
      sourceState.read discriminant = some (.scalar (.uint8 byte))) :
    ∃ tag : Clight.Expr,
      (ToClight.lowerExpr LP64ClightContext.context tagExpression).run
            loweringState =
          .ok ({ setup := [], value := tag }, loweringState) ∧
        tag.typeOf = .int .i8 .unsigned Clight.noAttr ∧
        ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
          targetTemps targetMemory tag (.int byte.toUInt32) := by
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables discriminant := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have surfaceType_eq : read.sourceSurfaceType = .uint8 :=
    Except.ok.inj
      ((Direct.Context.local_type read.argumentEmission
        discriminantType).symm.trans
        (rfl : Direct.ofImpureType ImpureType.uint8 = .ok .uint8))
  have bindingType :
      read.sourceBinding.type = .int .i8 .unsigned Clight.noAttr := by
    have translation := read.sourceTypeTranslation
    rw [surfaceType_eq, ofType_uint8_lp64] at translation
    exact (Except.ok.inj translation).symm
  have emission :
      Direct.emitTag directContext discriminant =
        .ok (.local read.sourceName read.sourceSurfaceType) :=
    emitTag_scalar directContext discriminant _ ImpureType.uint8
      read.argumentEmission discriminantType rfl
  have tagExpression_eq :
      tagExpression = .local read.sourceName read.sourceSurfaceType :=
    Except.ok.inj (tagEmission.symm.trans emission)
  have targetValue_eq : read.targetValue = .int byte.toUInt32 :=
    ValueRelation.eq_int_of_uint8 read.valueRelated.representation
  refine
    ⟨ToClight.decayArray (ToClight.localExpr read.sourceBinding), ?_, ?_,
      ?_⟩
  · rw [tagExpression_eq]
    exact read.toTargetRead.lowerExpression
  · simp [ToClight.decayArray, ToClight.localExpr, read.sourceKind,
      bindingType, Clight.Expr.typeOf]
  · rw [← targetValue_eq]
    exact read.evaluation

/--
**The optimized `if` on a byte, with arms at their join points.** Let a `cases` block on a
discriminant of LCNF type `UInt8` have optimized-`if` alternatives (`OptimizedIfAlternatives`,
that is `[ctor, ctor]` or `[ctor, default]`), followed by the Clight statements `clightTail` at a
located entry anchored at `root`. If, for every arm that the byte of the discriminant selects
(`selectAlt?`) and every lowering of the arm, every located entry of the arm followed by the join
points of that lowering (`EmittedCodeLowering.clightJoins`), at the same root, target
temporaries, world and memory, with an execution of the arm from the same source state, has a
recursive simulation for `resultRelation` followed by those join points under the continuation of
the `if` followed by `clightTail`, then every execution of the block has a recursive simulation
for `resultRelation` followed by `clightTail` under `executionContinuation`. The dispatch
evaluates the condition without changing the target state.
-/
theorem scalarIfJoinsSimulationSelected
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {info : CtorInfo}
    {thenCode elseCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (shape : OptimizedIfAlternatives alternatives info thenCode elseCode)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (execution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) sourceResult)
    (arms :
      ∀ alt ∈ alternatives,
        (∃ byte : UInt8,
          (Runtime.model primitives).read sourceState discriminant =
              some (.scalar (.uint8 byte)) ∧
            selectAlt? byte.toNat alternatives = some alt.getCode) →
        ∀ {armState : ToClight.State} {surfaceBody : Surface.Statement}
          {initialState finalState : ToClight.State} {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody),
        LocatedEntryRelation program runtime projectionIds
            directContext lowered.function lowered.stringTable
            functionContinuation armState targetLocals targetTemps allocation
            targetMemory sourceJoins sourceState alt.getCode lowering.clightJoins root →
        Exec (Runtime.model primitives) sourceJoins sourceState alt.getCode
            sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
            directContext LP64ClightContext.context armState
            (Clight1FunctionEntry program runtime) lowered.function
            (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
            targetLocals targetTemps targetMemory
            sourceJoins sourceState alt.getCode sourceResult lowering.clightJoins)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) sourceResult
        clightTail) := by
  obtain ⟨sourceDiscriminant, sourceTag, selectedBody, discriminantRead,
      tagRead, selection, bodyExecution⟩ :=
    exists_selected_of_exec_cases execution
  obtain ⟨byte, rfl⟩ :=
    GeneratedValueType.exists_eq_uint8
      (sourceTyped.generatedAt discriminantRead discriminantType) rfl
  have tag_eq : sourceTag = byte.toNat :=
    (Option.some.inj
      (tagRead.symm.trans
        (rfl :
          (Runtime.model primitives).tag (.scalar (.uint8 byte))
              sourceState =
            some byte.toNat)))
  subst tag_eq
  rcases CasesLowering.ofChecked located.entry.checkedLowering with
    ⟨parentLowering⟩
  obtain ⟨tag, tagLowering, tagType, tagEvaluation⟩ :=
    located.uint8Tag parentLowering.tagEmission discriminantType
      discriminantRead
  rcases shape.lowering parentLowering selection with ⟨optimized⟩
  let caseRoute :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant alternatives
        byte.toNat selectedBody parentLowering :=
    .optimized
      (optimized.toSelectedCaseLowering alternatives selection
        parentLowering.alternativesEmission)
  have supported :
      EmittedNatLiteralSupported LP64ClightContext.context info.cidx :=
    emittedNatLiteralSupported_of_emission compatibility _ _
      optimized.literalEmission
  have conditionOutput_eq :=
    Except.ok.inj
      ((lowerExpr_uint8Condition compatibility tagLowering
        optimized.literalEmission).symm.trans optimized.conditionLowering)
  have conditionResult_eq :
      optimized.conditionResult =
        { setup := []
          value :=
            .binary .equal tag
              (emittedNatLiteralClightExpr LP64ClightContext.context info.cidx)
              (ToClight.intType .signed) } :=
    (congrArg Prod.fst conditionOutput_eq).symm
  have setup_eq : optimized.conditionResult.setup = [] := by
    rw [conditionResult_eq]
  have value_eq :
      optimized.conditionResult.value =
        .binary .equal tag
          (emittedNatLiteralClightExpr LP64ClightContext.context info.cidx)
          (ToClight.intType .signed) := by
    rw [conditionResult_eq]
  obtain ⟨conditionValue, conditionEvaluation, conditionTruth⟩ :=
    uint8Condition byte tagType tagEvaluation supported
  have selectedInitialShape :
      if info.cidx = byte.toNat then
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.conditionState
      else
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.thenState := by
    by_cases selectedThen : info.cidx = byte.toNat
    · have codeShape : selectedBody = thenCode := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering,
        selectedThen]
    · have codeShape : selectedBody = elseCode := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering,
        selectedThen]
  rcases located.selectedCase parentLowering caseRoute selection with
    ⟨armLowering, armLocated⟩
  obtain ⟨alt, mem, getCode_eq⟩ := selectAlt?_mem selection
  have armSelected :
      selectAlt? byte.toNat alternatives = some alt.getCode := by
    rw [getCode_eq]
    exact selection
  have armRecursive := @arms alt mem ⟨byte, discriminantRead, armSelected⟩
  rw [getCode_eq] at armRecursive
  obtain ⟨armSimulation⟩ := armRecursive armLowering armLocated bodyExecution
  let generated :=
    armLowering.generated (simulation := armSimulation.simulation)
  have generatedInitial :
      generated.bodyInitialLoweringState =
        caseRoute.bodyData.selected.bodyInitialState :=
    rfl
  have bodyInitial :
      if info.cidx = byte.toNat then
        generated.bodyInitialLoweringState = optimized.conditionState
      else
        generated.bodyInitialLoweringState = optimized.thenState := by
    rw [generatedInitial]
    exact selectedInitialShape
  have setupSteps :
      ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.executing lowered.function
          (Clight.Statement.makeSeq optimized.conditionResult.setup)
          (.sequence
            (.ifThenElse optimized.conditionResult.value
              optimized.thenStatement optimized.elseStatement)
            (ClightSemantics.Continuation.afterSourceSeq clightTail
              executionContinuation))
          targetLocals targetTemps targetMemory)
        []
        (.executing lowered.function .skip
          (.sequence
            (.ifThenElse optimized.conditionResult.value
              optimized.thenStatement optimized.elseStatement)
            (ClightSemantics.Continuation.afterSourceSeq clightTail
              executionContinuation))
          targetLocals targetTemps targetMemory) := by
    rw [setup_eq]
    exact .refl _
  have conditionEvaluation' :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals
        targetTemps targetMemory optimized.conditionResult.value
        conditionValue := by
    rw [value_eq]
    exact conditionEvaluation
  have conditionComparison :
      (clightModel program runtime).boolValue conditionValue
          optimized.conditionResult.value.typeOf targetMemory =
        some (decide (info.cidx = byte.toNat)) := by
    rw [value_eq]
    exact conditionTruth
  obtain ⟨parent⟩ :=
    shape.basicBlockSimulation (typeName := typeName) (resultType := resultType)
      generated parentLowering.tagEmission optimized bodyInitial discriminantRead tagRead
      selection setupSteps conditionEvaluation' conditionComparison
  exact
    ⟨CertiLean.EmitC.Simulation.RecursiveBasicBlockSimulation.casesWithSingletonTail
      (clightTail := clightTail) (continuation := executionContinuation)
      armSimulation parent (parentLowering.simulationStatements parent)
      parentLowering.statement_ne_skip⟩

/--
**The optimized `if` on a byte, for every result relation.** Let a `cases` block on a
discriminant of LCNF type `UInt8` have optimized-`if` alternatives
(`OptimizedIfAlternatives`, that is `[ctor, ctor]` or `[ctor, default]`), with arms that emit no
nested join point, and let it be followed by the Clight statements `clightTail` at a located
entry anchored at `root`. If, for every arm, every located entry of the arm at the empty tail
and the same root, same target temporaries, world and memory, with an execution of the arm from
the same source state, has a recursive simulation for `resultRelation` under the continuation of
the `if` followed by `clightTail`, then every execution of the block has a recursive simulation
for `resultRelation` followed by `clightTail` under `executionContinuation`. The dispatch
evaluates the condition without changing the target state. `LocatedRecursiveWith.scalarIf` and
`scalarIfScalarRecursive` are this theorem at their result relations. It is
`scalarIfJoinsSimulationSelected`, whose arm lowerings declare no join point here
(`EmittedCodeLowering.clightJoins_eq_nil`), with an arm hypothesis that does not read the
selection.
-/
theorem scalarIfSimulation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {info : CtorInfo}
    {thenCode elseCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (shape : OptimizedIfAlternatives alternatives info thenCode elseCode)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (execution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) sourceResult)
    (arms :
      ∀ alt ∈ alternatives, ∀ {armState : ToClight.State},
        LocatedEntryRelation program runtime projectionIds
            directContext lowered.function lowered.stringTable
            functionContinuation armState targetLocals targetTemps allocation
            targetMemory sourceJoins sourceState alt.getCode [] root →
        Exec (Runtime.model primitives) sourceJoins sourceState alt.getCode
            sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
            directContext LP64ClightContext.context armState
            (Clight1FunctionEntry program runtime) lowered.function
            (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
            targetLocals targetTemps targetMemory
            sourceJoins sourceState alt.getCode sourceResult [])) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) sourceResult
        clightTail) := by
  refine scalarIfJoinsSimulationSelected shape compatibility discriminantType located sourceTyped
    execution fun alt mem _ _ _ _ _ _ lowering armLocated armExecution => ?_
  have joins_eq : lowering.clightJoins = [] := lowering.clightJoins_eq_nil (armsJoins alt mem)
  rw [joins_eq] at armLocated ⊢
  exact arms alt mem armLocated armExecution

end LocatedEntryRelation

namespace LocatedRecursiveWith

/--
**Optimized `if` on a byte, followed by a Clight tail.** A `cases` block on a discriminant of
LCNF type `UInt8` whose alternatives the emitter lowers to a C `if`
(`caseAlternativesUseSwitch alternatives = false`, that is `[ctor, ctor]` or
`[ctor, default]`), followed by the Clight statements `clightTail`, has the recursive simulation
property `LocatedRecursiveWith` at every root frame `frame`, invariant `invariant`, result
relation `resultRelation` and lexical root `root` when every arm emits no nested join point and
has it at the empty tail and the same frame, invariant, result relation and root, under the
continuation of the `if` followed by `clightTail`,
`afterSourceSeq clightTail executionContinuation` (`scalarIfSimulation`). At `clightTail = []`
that continuation is `executionContinuation`. At the result relations of `LocatedRecursive` and
`FramedLocatedRecursiveOn`, which name the call continuation, an arm under
`afterSourceSeq clightTail executionContinuation` has the call continuation of
`executionContinuation` (`Continuation.callContinuation_afterSourceSeq`).
-/
theorem scalarIf
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        LocatedRecursiveWith frame invariant program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode [] root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root :=
  intro fun premises located sourceTyped holds rootExtension preserved execution => by
    obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
    exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType armsJoins
      located sourceTyped execution fun alt mem _ armLocated armExecution =>
        (armsRecursive alt mem).elim premises armLocated sourceTyped holds rootExtension preserved
          armExecution

/--
**Optimized two-constructor `if` on a byte, followed by a Clight tail.** A `cases` block on a
discriminant of LCNF type `UInt8` with alternatives
`[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]`, followed by the Clight
statements `clightTail`, has the recursive simulation property `LocatedRecursiveWith` at every
root frame, invariant, result relation and lexical root when both arms emit no nested join point
and have it at the empty tail and the same frame, invariant, result relation and root, under
`afterSourceSeq clightTail executionContinuation`: `scalarIf` at these alternatives.
-/
theorem scalarTwoConstructor
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        LocatedRecursiveWith frame invariant program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode [] root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
      clightTail root :=
  scalarIf compatibility discriminantType rfl armsJoins armsRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
