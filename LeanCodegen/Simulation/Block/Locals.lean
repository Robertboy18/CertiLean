/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.Function

/-!
# Generated stack locals across statement prefixes

Target-side facts about the stack locals that generated code declares.
`GeneratedLocalBindingCertificate` records a local binding together with the
Surface-to-Clight type translation that produced it, and is constructed only from
lowering evidence (`ofResolution`, `ofDeclarationLowering`). `GeneratedLocalRead`
describes reading a generated local without any source-state relation, so it can be used
in the middle of a multi-statement runtime operation. `GeneratedLocalValueCertificate`
gives the memory evidence for its value; it survives memory transitions that keep the
local's location and assignments to other blocks, and an assignment to the local itself
replaces it.

`GeneratedLocalValueEvolution` relates a local's values across a target-state interval,
and `StatementPrefixLocalValueEvolution` indexes such an evolution by a checked
statement-prefix execution. Its lemmas carry the selected value through erased
statements, code declarations and `declareVariables` output, and through scalar stores,
assignments and void or result-storing external calls, each in a preserving and an
updating form where both apply.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
A local binding at a basic-block boundary, together with the exact
Surface-to-Clight type translation that produced it. The constructor is
private; the public constructors below derive certificates only from actual
generated-function lowering evidence.
-/
structure GeneratedLocalBindingCertificate
    (clightContext : ToClight.Context)
    (initialLoweringState : ToClight.State)
    (surfaceType : Surface.CType)
    (name : String) : Type where
  private mk ::
  binding : ToClight.LocalBinding
  typeTranslation :
    ToClight.ofType clightContext surfaceType =
      .ok binding.type
  kind :
    binding.kind = .variable
  resolves :
    ToClight.findLocal? name initialLoweringState.locals =
      some binding

/--
Construct a generated-local certificate from its exact checked binding facts.
This keeps the structure constructor private while allowing later
placement modules to package already proved lowering equalities.
-/
def GeneratedLocalBindingCertificate.ofResolution
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (binding : ToClight.LocalBinding)
    (typeTranslation :
      ToClight.ofType clightContext surfaceType = .ok binding.type)
    (kind : binding.kind = .variable)
    (resolves :
      ToClight.findLocal? name initialLoweringState.locals =
        some binding) :
    GeneratedLocalBindingCertificate clightContext
      initialLoweringState surfaceType name where
  binding := binding
  typeTranslation := typeTranslation
  kind := kind
  resolves := resolves

/--
Construct a generated-local certificate directly from the checked lowering of
one automatic declaration. The certificate is indexed by the exact lowering
state returned after the initializer has been lowered.
-/
def GeneratedLocalBindingCertificate.ofDeclarationLowering
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {surfaceType completeType : Surface.CType}
    {initializer : Option Surface.Initializer}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {kind : ToClight.LocalKind}
    {statement : Clight.Statement}
    (hdeclarationType :
      ToClight.declarationType clightContext surfaceType initializer =
        .ok (completeType, clightType, kind))
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext surfaceType = .ok clightType)
    (hlowering :
      (ToClight.lowerStatement clightContext
        (.declare .automatic surfaceType name initializer)).run
          initialLoweringState =
        .ok (statement, finalLoweringState)) :
    GeneratedLocalBindingCertificate clightContext
      finalLoweringState surfaceType name :=
  {
    binding := {
      sourceName := name
      identifier := identifier
      type := clightType
      kind := kind
    }
    typeTranslation := htype
    kind :=
      ToClight.declarationType_kind_variable clightContext
        surfaceType completeType initializer clightType kind
        hdeclarationType
    resolves :=
      ToClight.lower_declaration_resolves_eq
        hdeclarationType hidentifier hlowering
  }

/--
The target-only facts for reading one generated stack local.

Unlike `RuntimeRefinement.CapturedLocalRead`, this certificate carries no
source state or source-value relation. It can therefore describe a generated
destination local while a multi-statement runtime operation is still in an
intermediate state.
-/
structure GeneratedLocalRead
    (model : ClightSemantics.Model)
    {clightContext : ToClight.Context}
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory) : Type where
  surfaceType : Surface.CType
  name : String
  generatedLocal :
    GeneratedLocalBindingCertificate clightContext loweringState
      surfaceType name
  readBlock : model.Block
  targetValue : model.Value
  localLookup :
    targetLocals generatedLocal.binding.identifier =
      some (readBlock, generatedLocal.binding.type)
  evaluation :
    ClightSemantics.EvalExpr model targetLocals targetTemps targetMemory
      (ToClight.decayArray
        (ToClight.localExpr generatedLocal.binding))
      targetValue

/-- The checked binding selected by a target-only generated-local read. -/
abbrev GeneratedLocalRead.binding
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    (read :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps targetMemory) :
    ToClight.LocalBinding :=
  read.generatedLocal.binding

/-- The prepared read lowers to its exact generated Clight local expression. -/
theorem GeneratedLocalRead.lowerExpression
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    (read :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps targetMemory) :
    (ToClight.lowerExpr clightContext
        (.local read.name read.surfaceType)).run loweringState =
      .ok
        ({ setup := []
           value :=
             ToClight.decayArray
               (ToClight.localExpr read.binding) },
          loweringState) :=
  lower_local_expression clightContext loweringState read.binding
    read.name read.surfaceType read.generatedLocal.resolves

/--
Changing only the temporary environment preserves a generated-local read.
The generated expression is an ordinary local l-value, or the address of an
array local, so its evaluation depends only on the local environment and
memory.
-/
def GeneratedLocalRead.rebaseTargetTemps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    (read :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals initialTemps targetMemory) :
    GeneratedLocalRead (clightContext := clightContext) model
      loweringState targetLocals finalTemps targetMemory := by
  exact {
    surfaceType := read.surfaceType
    name := read.name
    generatedLocal := read.generatedLocal
    readBlock := read.readBlock
    targetValue := read.targetValue
    localLookup := read.localLookup
    evaluation := by
      have readEvaluation := read.evaluation
      have localLookup := read.localLookup
      generalize hreadType : read.binding.type = readType at localLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.generatedLocal.kind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            localLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.generatedLocal.kind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact .lvalue
          (.local localLookup)
          (ClightSemantics.EvalExpr.local_variable_dereference
            localLookup readEvaluation)
  }

/--
The target function-entry facts for reading one generated stack
local. This is the concrete boundary later supplied by CompCert local
allocation, parameter initialization, and memory-load lemmas.
-/
structure GeneratedLocalValueCertificate
    (model : ClightSemantics.Model)
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        initialLoweringState surfaceType name)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetMemory : model.Memory)
    (targetValue : model.Value) : Prop where
  evidence :
    ∃ block,
      targetLocals generatedLocal.binding.identifier =
          some (block, generatedLocal.binding.type) ∧
        model.dereference generatedLocal.binding.type targetMemory
          block model.zeroOffset model.fullBitfield targetValue ∧
        model.cast targetValue generatedLocal.binding.type
            generatedLocal.binding.type targetMemory =
          some targetValue

/--
Transport one generated-local value through a memory transition that preserves
its exact stack location. The local environment may change representation as
long as it retains the same binding.
-/
theorem GeneratedLocalValueCertificate.transport
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        initialLoweringState surfaceType name}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {targetValue : model.Value}
    (certificate :
      GeneratedLocalValueCertificate model generatedLocal
        initialLocals initialMemory targetValue)
    (lookupPreserved :
      ∀ {block},
        initialLocals generatedLocal.binding.identifier =
            some (block, generatedLocal.binding.type) →
        finalLocals generatedLocal.binding.identifier =
          some (block, generatedLocal.binding.type))
    (memoryPreserved :
      ∀ {block},
        initialLocals generatedLocal.binding.identifier =
            some (block, generatedLocal.binding.type) →
        ClightSemantics.DereferencePreservation model
          generatedLocal.binding.type block model.zeroOffset
          model.fullBitfield initialMemory finalMemory)
    (sameTypeCast :
      model.cast targetValue generatedLocal.binding.type
          generatedLocal.binding.type finalMemory =
        some targetValue) :
    GeneratedLocalValueCertificate model generatedLocal
      finalLocals finalMemory targetValue := by
  obtain ⟨block, lookup, dereference, _⟩ := certificate.evidence
  exact
    ⟨block, lookupPreserved lookup,
      memoryPreserved lookup dereference, sameTypeCast⟩

/--
An assignment to another generated stack block preserves this local value.
-/
theorem GeneratedLocalValueCertificate.preservedByOtherAssignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        initialLoweringState surfaceType name}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {memory memory' : model.Memory}
    {targetValue assignedValue : model.Value}
    {assignedType : Clight.CType}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    (certificate :
      GeneratedLocalValueCertificate model generatedLocal
        targetLocals memory targetValue)
    (separation :
      ClightSemantics.AssignmentSeparation model)
    (blocksDistinct :
      ∀ {readBlock},
        targetLocals generatedLocal.binding.identifier =
            some (readBlock, generatedLocal.binding.type) →
        assignedBlock ≠ readBlock)
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (sameTypeCast :
      model.cast targetValue generatedLocal.binding.type
          generatedLocal.binding.type memory' =
        some targetValue) :
    GeneratedLocalValueCertificate model generatedLocal
      targetLocals memory' targetValue :=
  certificate.transport
    (fun lookup => lookup)
    (fun lookup =>
      separation.dereferencePreservation
        (blocksDistinct lookup) assignment)
    sameTypeCast

/--
An exact scalar assignment to this generated local constructs its updated
value certificate.
-/
theorem GeneratedLocalValueCertificate.ofAssignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        initialLoweringState surfaceType name)
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {memory memory' : model.Memory}
    {block : model.Block}
    {targetValue : model.Value}
    (lookup :
      targetLocals generatedLocal.binding.identifier =
        some (block, generatedLocal.binding.type))
    (assignment :
      model.assign generatedLocal.binding.type memory block
        model.zeroOffset model.fullBitfield targetValue memory')
    (readback :
      ClightSemantics.AssignmentReadback model
        generatedLocal.binding.type targetValue)
    (sameTypeCast :
      model.cast targetValue generatedLocal.binding.type
          generatedLocal.binding.type memory' =
        some targetValue) :
    GeneratedLocalValueCertificate model generatedLocal
      targetLocals memory' targetValue :=
  ⟨block, lookup, readback assignment, sameTypeCast⟩

/--
Value evolution for one generated local across a target-state interval.

The source and target values may differ, which lets the same relation describe
both preservation and an intentional assignment to the selected local.
-/
def GeneratedLocalValueEvolution
    (model : ClightSemantics.Model)
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        bindingLoweringState surfaceType name)
    (initialLocals : ClightSemantics.LocalEnvironment model)
    (initialMemory : model.Memory)
    (initialValue : model.Value)
    (finalLocals : ClightSemantics.LocalEnvironment model)
    (finalMemory : model.Memory)
    (finalValue : model.Value) : Prop :=
  GeneratedLocalValueCertificate model generatedLocal
      initialLocals initialMemory initialValue →
    GeneratedLocalValueCertificate model generatedLocal
      finalLocals finalMemory finalValue

/--
A generated-local evolution indexed by the exact checked statement-prefix
execution that realizes it.
-/
structure StatementPrefixLocalValueEvolution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    {clightSuffix : List Clight.Statement}
    (execution :
      StatementPrefixExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation
        initialLocals initialTemps initialMemory
        finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    {bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext
        bindingLoweringState surfaceType name)
    (initialValue finalValue : model.Value) : Prop where
  evolves :
    GeneratedLocalValueEvolution model generatedLocal
      initialLocals initialMemory initialValue
      finalLocals finalMemory finalValue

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
Construct a generated-local certificate from an actual named function
parameter and the complete generated-prefix placement.
-/
def GeneratedFunctionJoinPlacement.parameterLocalBindingCertificate
    (placement :
      GeneratedFunctionJoinPlacement generated label)
    {parameter : Surface.Parameter}
    {surfaceType : Surface.CType}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member :
      parameter ∈ placement.definition.parameters)
    (hname :
      parameter.name = some name)
    (htype_eq :
      parameter.type = surfaceType)
    (hidentifier :
      clightContext.identifier name = some identifier)
    (htype :
      ToClight.ofType clightContext surfaceType = .ok clightType) :
    GeneratedLocalBindingCertificate clightContext
      basicInitialLoweringState surfaceType name := by
  subst surfaceType
  exact {
    binding := {
      sourceName := name
      identifier := identifier
      type := clightType
      kind := .variable
    }
    typeTranslation := htype
    kind := rfl
    resolves :=
      placement.parameterMemberResolvesAtBasicBlock_eq
        member hname hidentifier htype
  }

end GeneratedLocalBindingCertificates

end LeanCodegen.EmitC.SemanticBridge
