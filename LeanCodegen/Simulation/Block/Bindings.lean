/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.Locals

/-!
# Generated-local bindings

Facts about generated locals between function entry and the recursively simulated basic
block. The outer and code prefixes of a generated function compose into value evolution
from function entry to the basic-block state
(`GeneratedFunctionPrefixExecution.targetValueEvolution`). Generated-local value
certificates evaluate singleton argument lists and boxed-argument right-hand sides
through the `_args` stack slot, and are built for parameters directly from CompCert
`function_entry1`; `BoxedArgumentListExecution.consParameterStore` prepends one
boxed-argument store.

Local-binding certificates are constructed from named parameters, the boxed `_args`
parameter, automatic declarations in the outer and code prefixes, and declarations
collected by `declareVariables`. Every local selected by a join parameter occurs in the
automatic-variable list of the generated Clight function, and the exact jump-label
placement is extracted from the lowering certificate of the generated function
(`toJumpLabelPlacement`).
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
Construct the exact generated-local value certificate for a generated
parameter directly from CompCert `function_entry1`.

The remaining premises are named semantic properties of the CompCert memory
model: distinct local blocks, separation of stores to those blocks, scalar
readback for this parameter value, and stability of its same-type cast in the
post-entry memory.
-/
theorem GeneratedLocalBindingCertificate.parameterValueCertificate
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        initialLoweringState surfaceType name)
    {allocator : ClightSemantics.LocalAllocator model}
    {function : Clight.Function}
    {arguments : List model.Value}
    {initialMemory targetMemory : model.Memory}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetValue : model.Value}
    (entry :
      ClightSemantics.FunctionEntry1 model allocator function arguments
        initialMemory targetLocals targetTemps targetMemory)
    (separation :
      ClightSemantics.AssignmentSeparation model)
    (blocksInjective :
      targetLocals.BlocksInjective)
    (member :
      ClightSemantics.ParameterValueMember
        generatedLocal.binding.identifier generatedLocal.binding.type
        targetValue function.parameters arguments)
    (readback :
      ClightSemantics.AssignmentReadback model
        generatedLocal.binding.type targetValue)
    (sameTypeCast :
      model.cast targetValue generatedLocal.binding.type
          generatedLocal.binding.type targetMemory =
        some targetValue) :
    GeneratedLocalValueCertificate model generatedLocal
      targetLocals targetMemory targetValue := by
  obtain ⟨block, localLookup, dereference⟩ :=
    entry.parameterDereference separation blocksInjective member readback
  exact {
    evidence :=
      ⟨block, localLookup, dereference, sameTypeCast⟩
  }

/--
A generated parameter value certificate supplies the exact `_args` stack-slot
lookup and pointer read needed to evaluate one boxed-argument right-hand side.
-/
theorem GeneratedLocalValueCertificate.evalBoxedArgumentRight
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        initialLoweringState surfaceType name}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    {elementOffset : model.Offset}
    {indexValue rightValue : model.Value}
    (certificate :
      GeneratedLocalValueCertificate model generatedLocal
        locals memory (model.pointerValue arrayBlock arrayOffset))
    (argumentType :
      generatedLocal.binding.type =
        ToClight.pointerType elementType)
    (indexEvaluation :
      ClightSemantics.EvalExpr model locals temps memory
        indexExpression indexValue)
    (pointerAddition :
      model.binary .add
          (model.pointerValue arrayBlock arrayOffset)
          (ToClight.pointerType elementType)
          indexValue indexExpression.typeOf memory =
        some (model.pointerValue arrayBlock elementOffset))
    (elementDereference :
      model.dereference elementType memory arrayBlock elementOffset
        model.fullBitfield rightValue) :
    ClightSemantics.EvalExpr model locals temps memory
      (.dereference
        (.binary .add
          (ToClight.decayArray
            (ToClight.localExpr generatedLocal.binding))
          indexExpression
          (ToClight.pointerType elementType))
        elementType)
      rightValue := by
  obtain ⟨argumentSlotBlock, argumentLookup,
    argumentDereference, _sameTypeCast⟩ :=
    certificate.evidence
  have argumentEvaluation :
      ClightSemantics.EvalExpr model locals temps memory
        (ToClight.decayArray
          (ToClight.localExpr generatedLocal.binding))
        (model.pointerValue arrayBlock arrayOffset) := by
    simpa [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, argumentType,
      ToClight.pointerType, Clight.Expr.typeOf] using
      ClightSemantics.EvalExpr.lvalue
        (ClightSemantics.EvalLValue.local argumentLookup)
        argumentDereference
  have pointerAddition' :
      model.binary .add
          (model.pointerValue arrayBlock arrayOffset)
          (ToClight.decayArray
            (ToClight.localExpr generatedLocal.binding)).typeOf
          indexValue indexExpression.typeOf memory =
        some (model.pointerValue arrayBlock elementOffset) := by
    simpa [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, argumentType,
      ToClight.pointerType, Clight.Expr.typeOf] using
      pointerAddition
  have pointerEvaluation :
      ClightSemantics.EvalExpr model locals temps memory
        (.binary .add
          (ToClight.decayArray
            (ToClight.localExpr generatedLocal.binding))
          indexExpression
          (ToClight.pointerType elementType))
        (model.pointerValue arrayBlock elementOffset) :=
    ClightSemantics.EvalExpr.binary argumentEvaluation
      indexEvaluation pointerAddition'
  exact
    ClightSemantics.EvalExpr.lvalue
      (ClightSemantics.EvalLValue.dereference pointerEvaluation)
      elementDereference

/--
Prepend one generated boxed-argument store using the `_args` pointer recovered
from a generated parameter's function-entry value certificate.
-/
def BoxedArgumentListExecution.consParameterStore
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        bindingLoweringState surfaceType name}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {entry : Param .impure × Nat}
    {entries : List (Param .impure × Nat)}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {destinationIdentifier : Clight.Ident}
    {destinationBlock arrayBlock : model.Block}
    {arrayOffset elementOffset : model.Offset}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    {indexValue rightValue converted : model.Value}
    {clightSuffix : List Clight.Statement}
    (tail :
      BoxedArgumentListExecution directContext model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation locals temps
        middleMemory finalMemory entries surfaceStatements
        clightSuffix)
    (head :
      BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialLoweringState
        middleLoweringState
        (.sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr generatedLocal.binding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType))))
    (hlowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialLoweringState =
        .ok
          (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)),
            middleLoweringState))
    (argumentCertificate :
      GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset))
    (argumentType :
      generatedLocal.binding.type =
        ToClight.pointerType elementType)
    (destinationLookup :
      locals destinationIdentifier =
        some (destinationBlock, elementType))
    (indexEvaluation :
      ClightSemantics.EvalExpr model locals temps initialMemory
        indexExpression indexValue)
    (pointerAddition :
      model.binary .add
          (model.pointerValue arrayBlock arrayOffset)
          (ToClight.pointerType elementType)
          indexValue indexExpression.typeOf initialMemory =
        some (model.pointerValue arrayBlock elementOffset))
    (elementDereference :
      model.dereference elementType initialMemory arrayBlock
        elementOffset model.fullBitfield rightValue)
    (hcast :
      model.cast rightValue elementType elementType initialMemory =
        some converted)
    (hassign :
      model.assign elementType initialMemory destinationBlock
        model.zeroOffset model.fullBitfield converted middleMemory)
    (htail :
      Clight.Statement.sourceSeq
        (tail.statementPrefix.clightStatements ++ clightSuffix) ≠
          .skip) :
    BoxedArgumentListExecution directContext model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation locals temps
      initialMemory finalMemory (entry :: entries)
      (surfaceStatement :: surfaceStatements) clightSuffix :=
  BoxedArgumentListExecution.cons tail head hlowering
    (ClightSemantics.EvalLValue.local destinationLookup)
    (argumentCertificate.evalBoxedArgumentRight argumentType
      indexEvaluation pointerAddition elementDereference)
    (by simpa [Clight.Expr.typeOf] using hcast)
    (by simpa [Clight.Expr.typeOf] using hassign)
    htail

section GeneratedLocalBindingCertificates

variable {rt : RuntimeModel}

variable {model : ClightSemantics.Model}

variable
  {resultRelation :
    ExecResult rt → ClightSemantics.State model → Prop}

variable {directContext : Direct.Context}

variable {clightContext : ToClight.Context}

variable {basicInitialLoweringState : ToClight.State}

variable {functionEntry : ClightSemantics.FunctionEntry model}

variable {lowered : ToClight.LoweredFunction}

variable
  {bodyContinuation :
    ClightSemantics.Continuation model}

variable {targetLocals : ClightSemantics.LocalEnvironment model}

variable {targetTemps : ClightSemantics.TempEnvironment model}

variable {targetMemory : model.Memory}

variable {sourceJoins : JoinEnv}

variable {sourceState : rt.State}

variable {target : FunDecl .impure}

variable {sourceResult : ExecResult rt}

variable {bodyTail : List Clight.Statement}

variable
  {simulation :
    BasicBlockSimulation resultRelation directContext clightContext
      basicInitialLoweringState functionEntry lowered.function
      bodyContinuation targetLocals targetTemps targetMemory
      sourceJoins sourceState target.value sourceResult bodyTail}

variable
  {generated :
    GeneratedCodeBodySimulation simulation}

variable {label : Clight.Ident}

/--
Construct the generated-local certificate for the actual `_args` parameter
emitted on Lean's boxed path.
-/
def GeneratedFunctionJoinPlacement.boxedParameterLocalBindingCertificate
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext
          (.pointer .leanObjectPointer) =
        .ok clightType) :
    GeneratedLocalBindingCertificate clightContext
      basicInitialLoweringState (.pointer .leanObjectPointer)
      "_args" := by
  let parameter : Surface.Parameter := {
    type := .pointer .leanObjectPointer
    name := some "_args"
  }
  have parameterList :
      placement.definition.parameters = [parameter] := by
    simpa [parameter] using
      emitFunctionDefinition_boxed_parameters
        hinfo hactive hvalue hboxed hemission
  exact
    placement.parameterLocalBindingCertificate
      (parameter := parameter)
      (surfaceType := .pointer .leanObjectPointer)
      (name := "_args") (identifier := identifier)
      (clightType := clightType)
      (by rw [parameterList]; simp)
      rfl rfl hidentifier htype

/--
The actual boxed `_args` parameter and a CompCert `function_entry1` derivation
produce its exact post-entry local-memory value certificate.
-/
theorem GeneratedFunctionJoinPlacement.boxedParameterValueCertificate
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {code : Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {allocator : ClightSemantics.LocalAllocator model}
    {arguments : List model.Value}
    {initialMemory entryMemory : model.Memory}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hactive :
      ¬(info.hasInitAttribute ||
        info.declarationMode = .simpleGround))
    (hvalue :
      declaration.value = .code code)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (hemission :
      Direct.emitFunctionDefinition baseContext declaration =
        .ok (some placement.definition))
    (hidentifier :
      clightContext.identifier "_args" = some identifier)
    (htype :
      ToClight.ofType clightContext
          (.pointer .leanObjectPointer) =
        .ok clightType)
    (entry :
      ClightSemantics.FunctionEntry1 model allocator
        lowered.function arguments initialMemory
        entryLocals entryTemps entryMemory)
    (arguments_eq :
      arguments =
        [model.pointerValue arrayBlock arrayOffset])
    (separation :
      ClightSemantics.AssignmentSeparation model)
    (blocksInjective :
      entryLocals.BlocksInjective)
    (readback :
      ClightSemantics.AssignmentReadback model clightType
        (model.pointerValue arrayBlock arrayOffset))
    (sameTypeCast :
      model.cast
          (model.pointerValue arrayBlock arrayOffset)
          clightType clightType entryMemory =
        some (model.pointerValue arrayBlock arrayOffset)) :
    let generatedLocal :=
      placement.boxedParameterLocalBindingCertificate
        hinfo hactive hvalue hboxed hemission hidentifier htype
    GeneratedLocalValueCertificate model generatedLocal
      entryLocals entryMemory
      (model.pointerValue arrayBlock arrayOffset) := by
  let generatedLocal :=
    placement.boxedParameterLocalBindingCertificate
      hinfo hactive hvalue hboxed hemission hidentifier htype
  have generatedBinding :
      generatedLocal.binding = {
        sourceName := "_args"
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
    rfl
  have parametersEq :
      lowered.function.parameters = [(identifier, clightType)] :=
    placement.boxedFunctionParameters
      hinfo hactive hvalue hboxed hemission hidentifier htype
  have member :
      ClightSemantics.ParameterValueMember
        identifier clightType
        (model.pointerValue arrayBlock arrayOffset)
        lowered.function.parameters arguments := by
    rw [parametersEq, arguments_eq]
    exact .head [] []
  have generatedMember :
      ClightSemantics.ParameterValueMember
        generatedLocal.binding.identifier
        generatedLocal.binding.type
        (model.pointerValue arrayBlock arrayOffset)
        lowered.function.parameters arguments := by
    rw [generatedBinding]
    exact member
  have generatedReadback :
      ClightSemantics.AssignmentReadback model
        generatedLocal.binding.type
        (model.pointerValue arrayBlock arrayOffset) := by
    rw [generatedBinding]
    exact readback
  have generatedSameTypeCast :
      model.cast
          (model.pointerValue arrayBlock arrayOffset)
          generatedLocal.binding.type generatedLocal.binding.type
          entryMemory =
        some (model.pointerValue arrayBlock arrayOffset) := by
    rw [generatedBinding]
    exact sameTypeCast
  exact generatedLocal.parameterValueCertificate
    entry separation blocksInjective generatedMember
    generatedReadback generatedSameTypeCast

/--
Every exact generated local selected by one join parameter occurs as its
checked identifier/type pair in the automatic-variable list of the complete
generated Clight function.
-/
theorem LoweredFunctionDeclaredJoinPlacement.parameterLocalMemberInFunction
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {lowered : ToClight.LoweredFunction}
    {target : FunDecl .impure}
    {label : Clight.Ident}
    {placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label}
    (declared :
      LoweredFunctionDeclaredJoinPlacement placement)
    {parameter : Param .impure}
    (parameterMember :
      parameter ∈ target.params.toList)
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType))
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        basicInitialLoweringState destinationSurfaceType destinationName)
    (loweringIdentifiers :
      basicInitialLoweringState.SourceIdentifiersAgree clightContext) :
    (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
      lowered.function.variables := by
  obtain ⟨surfaceType, typeEmission, declarationMember⟩ :=
    declared.parameterDeclaration parameterMember
  have destinationName_eq :
      destinationName = Direct.binderName parameter.binderName :=
    Direct.parameterExpression_name parameterEmission
  have destinationSurfaceType_eq :
      destinationSurfaceType = surfaceType := by
    apply Except.ok.inj
    exact
      (Direct.parameterExpression_type parameterEmission).symm.trans
        typeEmission
  apply placement.codeDeclarationMemberInFunction declarationMember
  · rw [← destinationName_eq]
    exact loweringIdentifiers generatedLocal.resolves
  · rw [← destinationSurfaceType_eq]
    exact generatedLocal.typeTranslation

end GeneratedLocalBindingCertificates

/--
Extract the exact Clight label placement from the complete generated-function
lowering certificate.
-/
def LoweredFunctionJoinPlacement.toJumpLabelPlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {jumpContinuation : ClightSemantics.Continuation model}
    {target : FunDecl .impure}
    {label : Clight.Ident}
    (placement :
      LoweredFunctionJoinPlacement (model := model) directContext
        clightContext target lowered label) :
    JumpLabelPlacement model lowered.function jumpContinuation label
      placement.labelBodyStatements :=
  JumpLabelPlacement.ofLoweredGeneratedFunction
    placement.surfacePlacement placement.definitionBody
    placement.parametersLowering placement.entryIdentifier
    placement.targetIdentifier placement.outerBeforeLowering
    placement.codeBeforeLowering placement.bodyLowering
    placement.codeAfterLowering placement.functionLowering
    placement.entryLabel_ne placement.outerLabelsAbsent
    placement.codeLabelsAbsent

/--
The executable label placement remains available on a recursive-execution
placement by forgetting its execution index.
-/
def GeneratedFunctionJoinPlacement.toJumpLabelPlacement
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation jumpContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry lowered.function
        bodyContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState target.value sourceResult bodyTail}
    {generated :
      GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    (placement :
      GeneratedFunctionJoinPlacement generated label) :
    JumpLabelPlacement model lowered.function jumpContinuation label
      generated.labelBodyStatements :=
  JumpLabelPlacement.ofLoweredGeneratedFunction
    placement.surfacePlacement placement.definitionBody
    placement.parametersLowering placement.entryIdentifier
    placement.targetIdentifier placement.outerBeforeLowering
    placement.codeBeforeLowering generated.bodyLowering
    placement.codeAfterLowering placement.functionLowering
    placement.entryLabel_ne placement.outerLabelsAbsent
    placement.codeLabelsAbsent

end LeanCodegen.EmitC.SemanticBridge
