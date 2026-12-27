/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Basic
public import CertiLean.Simulation.Block.Locals
public import CertiLean.Simulation.Jump.Relation
public import CertiLean.Simulation.Locals.Reads

import Std.Data.String.ToNat

import all CertiLean.Simulation.Block.Locals

/-!
# Captured local reads and buffered self-tail temporaries

`CapturedLocalRead` is the exact target-side read prepared for one captured LCNF
variable argument, and `JumpCapturedReadBoundary` is the function-entry correspondence
that supplies it. A captured read lowers to its generated Clight expression and exposes
its generated-local binding and value certificates. Locals typed by
`Direct.ofImpureType` never undergo array decay, and captured reads also package
self-tail assignments as checked steps.

For the buffered self-tail pass, `TailCallReadinessCertificate` records representation
readiness of a self-tail decomposition. It is derived from the call
arguments, basic-block emission, whole-body self-call readiness or the declaration
certificate. `BufferedTemporaryRead` and the list family `BufferedTemporaryReads` give
the exact reads of the `_tmp_i` temporaries. These reads are preserved across lowering
bookkeeping, parameter assignments, fresh declarations and `lean_box(0)`, and they yield
the temporary declaration and copy steps.

The module ends with the target-only `CapturedLocalTargetRead` that remains once a captured
read's value relation is dropped (`CapturedLocalReadWith.toTargetRead`, at every value relation),
with the pinned `lean_object *` type and conversion of its object-typed reads.

`ArgumentListExecution` is the Clight evaluation of the lowered argument list of one runtime call
at its parameter types, with the call's argument predicate on the values; the runtime-call
argument executions of the setter, tag, deletion and decrement calls are this structure.
-/

@[expose] public section

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
`CapturedLocalReadWith clightContext ValueRelation directContext loweringState targetLocals
targetTemps memory argumentId sourceValue` is the exact target-side read prepared for one captured
LCNF variable argument, whose read value is related to `sourceValue` by `ValueRelation`.
`CapturedLocalRead` takes the relation of a jump runtime refinement, and
`Concrete.Runtime.AllocationCapturedLocalRead` the value relation of a block allocation.
-/
structure CapturedLocalReadWith
    {Source : Type}
    {model : ClightSemantics.Model}
    (clightContext : ToClight.Context)
    (ValueRelation : Source → model.Value → Prop)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentId : Lean.FVarId)
    (sourceValue : Source) : Type where
  sourceName : String
  sourceSurfaceType : Surface.CType
  sourceBinding : ToClight.LocalBinding
  readBlock : model.Block
  targetValue : model.Value
  argumentEmission :
    directContext.local argumentId =
      .ok (.local sourceName sourceSurfaceType)
  sourceBindingLookup :
    ToClight.findLocal? sourceName loweringState.locals =
      some sourceBinding
  sourceTypeTranslation :
    ToClight.ofType clightContext sourceSurfaceType =
      .ok sourceBinding.type
  sourceKind :
    sourceBinding.kind = .variable
  sourceLocalLookup :
    targetLocals sourceBinding.identifier =
      some (readBlock, sourceBinding.type)
  valueRelated :
    ValueRelation sourceValue targetValue
  targetObjectCasted :
    sourceSurfaceType = .leanObjectPointer →
      ClightSemantics.CastedValue model
        sourceBinding.type targetValue
  evaluation :
    ClightSemantics.EvalExpr model targetLocals targetTemps memory
      (ToClight.decayArray (ToClight.localExpr sourceBinding))
      targetValue

/--
The exact target-side read prepared for one captured LCNF variable argument: the read related by
the value relation of `refinement`.
-/
abbrev CapturedLocalRead
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentId : Lean.FVarId)
    (sourceValue : rt.Value) : Type :=
  CapturedLocalReadWith clightContext refinement.ValueRelation directContext loweringState
    targetLocals targetTemps memory argumentId sourceValue

namespace CapturedLocalReadWith

/--
Relocate one captured read to another lowering state once its exact generated-local binding is
known to resolve there.

Unlike `rebaseLoweringStatePreserving`, this asks only for the single lookup needed by the read.
That is the boundary for a transfer to an enclosing generated label, where unrelated inner-block
locals leave scope while every captured variable keeps its exact generated binding.
-/
def relocateLoweringState
    {Source : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : Source}
    (read :
      CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
        targetLocals targetTemps memory argumentId sourceValue)
    (finalLookup :
      ToClight.findLocal? read.sourceName finalLoweringState.locals =
        some read.sourceBinding) :
    CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
      targetLocals targetTemps memory argumentId sourceValue :=
  { read with
    sourceBindingLookup := finalLookup }

/--
Re-index a captured read after lowering preserves every exact generated-local binding, for
example when lowering extends the local stack.
-/
def rebaseLoweringStatePreserving
    {Source : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : Source}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (read :
      CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
        targetLocals targetTemps memory argumentId sourceValue) :
    CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
      targetLocals targetTemps memory argumentId sourceValue :=
  read.relocateLoweringState (preserves read.sourceBindingLookup)

/--
Reuse one captured read after lowering changes temporary or string-bookkeeping state while
leaving the local-binding list unchanged.
-/
def rebaseLoweringState
    {Source : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : Source}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (read :
      CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
        targetLocals targetTemps memory argumentId sourceValue) :
    CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
      targetLocals targetTemps memory argumentId sourceValue :=
  read.relocateLoweringState (by simpa only [localsEqual] using read.sourceBindingLookup)

end CapturedLocalReadWith

/--
Re-index every aligned prepared captured read after lowering preserves every exact
generated-local binding.
-/
noncomputable def _root_.CertiLean.EmitC.Simulation.ArgReads.rebaseLoweringStatePreserving
    {Source : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List Source}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (reads :
      Simulation.ArgReads
        (CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
          targetLocals targetTemps memory)
        arguments sourceValues) :
    Simulation.ArgReads
      (CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
        targetLocals targetTemps memory)
      arguments sourceValues :=
  reads.map fun _ read => CapturedLocalReadWith.rebaseLoweringStatePreserving preserves read

/-- Transport every aligned prepared captured read across an unchanged local list. -/
noncomputable def _root_.CertiLean.EmitC.Simulation.ArgReads.rebaseLoweringState
    {Source : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)}
    {sourceValues : List Source}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (reads :
      Simulation.ArgReads
        (CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
          targetLocals targetTemps memory)
        arguments sourceValues) :
    Simulation.ArgReads
      (CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
        targetLocals targetTemps memory)
      arguments sourceValues :=
  reads.map fun _ read => CapturedLocalReadWith.rebaseLoweringState localsEqual read

/--
`ArgumentListExecution model targetLocals targetTemps memory clightArguments parameterTypes
CallArgumentsHold` is the Clight evaluation of the lowered argument list `clightArguments` of one
runtime call: the values it evaluates to at `parameterTypes` (`EvalExprList`), for which
`CallArgumentsHold` states the call's exact argument values. Every runtime-call argument execution
whose argument list is evaluated as a whole is this structure at its temps, parameter list and
argument predicate.
-/
structure ArgumentListExecution
    (model : ClightSemantics.Model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightArguments : List Clight.Expr)
    (parameterTypes : List Clight.CType)
    (CallArgumentsHold : List model.Value → Prop) : Type where
  values : List model.Value
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      clightArguments parameterTypes values
  callArguments : CallArgumentsHold values

/--
The function-entry correspondence needed to turn one successful LCNF local
read into the exact generated-Clight local read used by emitted arguments.
-/
structure JumpCapturedReadBoundary
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (sourceState : rt.State) : Type where
  capture :
    ∀ {argumentId : Lean.FVarId} {sourceValue : rt.Value},
      rt.read sourceState argumentId = some sourceValue →
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory argumentId sourceValue

/-- The prepared read carries the exact Clight expression produced by lowering. -/
theorem CapturedLocalRead.lowerExpression
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : Lean.FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory argumentId sourceValue) :
    (ToClight.lowerExpr clightContext
        (.local read.sourceName read.sourceSurfaceType)).run
          loweringState =
      .ok
        ({ setup := []
           value :=
             ToClight.decayArray
               (ToClight.localExpr read.sourceBinding) },
          loweringState) :=
  CertiLean.EmitC.SemanticBridge.lower_local_expression
    clightContext loweringState read.sourceBinding
    read.sourceName read.sourceSurfaceType
    read.sourceBindingLookup

/--
The exact target-side read of one temporary created by the buffered
self-tail declaration pass.
-/
structure BufferedTemporaryRead
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (index : Nat)
    (surfaceType : Surface.CType)
    (sourceValue : rt.Value) where
  binding : ToClight.LocalBinding
  readBlock : model.Block
  targetValue : model.Value
  bindingLookup :
    ToClight.findLocal? ("_tmp_" ++ toString index)
        loweringState.locals =
      some binding
  bindingKind :
    binding.kind = .variable
  localLookup :
    targetLocals binding.identifier =
      some (readBlock, binding.type)
  valueRelated :
    refinement.ValueRelation sourceValue targetValue
  evaluation :
    ClightSemantics.EvalExpr model targetLocals targetTemps memory
      (ToClight.decayArray (ToClight.localExpr binding))
      targetValue

/--
Locals whose Surface type came from `Direct.ofImpureType` never undergo array
decay in checked Clight. This covers every scalar and Lean-object-pointer case
selected by the emitter.
-/
theorem generatedLocal_decay_of_impureType
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {leanType : Lean.Expr}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      CertiLean.EmitC.SemanticBridge.GeneratedLocalBindingCertificate
        clightContext loweringState surfaceType name)
    (typeEmission :
      Direct.ofImpureType leanType = .ok surfaceType) :
    ToClight.decayArray
        (ToClight.localExpr generatedLocal.binding) =
      ToClight.localExpr generatedLocal.binding := by
  rcases Direct.ofImpureType_result_cases typeEmission with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    simp [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, Clight.Expr.typeOf, ← type_eq]

  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    simp [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, Clight.Expr.typeOf, ← type_eq]
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    simp [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, Clight.Expr.typeOf, ← type_eq]
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    simp [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, Clight.Expr.typeOf, ← type_eq]
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    simp [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, Clight.Expr.typeOf, ToClight.intType,
      ← type_eq]
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    simp [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, Clight.Expr.typeOf, ← type_eq]
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType, ToClight.sizeType] at typeTranslation
    split at typeTranslation
    · have type_eq := Except.ok.inj typeTranslation
      simp [ToClight.localExpr, generatedLocal.kind,
        ToClight.decayArray, Clight.Expr.typeOf, ToClight.intType,
        ← type_eq]
    · split at typeTranslation
      · have type_eq := Except.ok.inj typeTranslation
        simp [ToClight.localExpr, generatedLocal.kind,
          ToClight.decayArray, Clight.Expr.typeOf, ← type_eq]
      · contradiction
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType, Surface.CType.leanObjectPointer,
      Bind.bind, Pure.pure, Except.bind, Except.pure] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    simp [ToClight.localExpr, generatedLocal.kind,
      ToClight.decayArray, Clight.Expr.typeOf, ToClight.pointerType,
      ← type_eq]

/--
Turn the exact generated-local value certificate for `_tmp_i` into the
prepared expression read consumed by the buffered copy pass.
-/
noncomputable def BufferedTemporaryRead.ofGeneratedLocalValueCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {index : Nat}
    {leanType : Lean.Expr}
    {surfaceType : Surface.CType}
    {sourceValue : rt.Value}
    (generatedLocal :
      CertiLean.EmitC.SemanticBridge.GeneratedLocalBindingCertificate
        clightContext loweringState surfaceType
        ("_tmp_" ++ toString index))
    {targetValue : model.Value}
    (certificate :
      CertiLean.EmitC.SemanticBridge.GeneratedLocalValueCertificate
        model generatedLocal targetLocals memory targetValue)
    (valueRelated :
      refinement.ValueRelation sourceValue targetValue)
    (typeEmission :
      Direct.ofImpureType leanType = .ok surfaceType) :
    BufferedTemporaryRead refinement loweringState targetLocals
      targetTemps memory index surfaceType sourceValue := by
  have decay :=
    generatedLocal_decay_of_impureType generatedLocal typeEmission
  let block := Classical.choose certificate.evidence
  have localLookup :
      targetLocals generatedLocal.binding.identifier =
        some (block, generatedLocal.binding.type) :=
    (Classical.choose_spec certificate.evidence).1
  have dereference :
      model.dereference generatedLocal.binding.type memory
        block model.zeroOffset model.fullBitfield targetValue :=
    (Classical.choose_spec certificate.evidence).2.1
  exact {
    binding := generatedLocal.binding
    readBlock := block
    targetValue := targetValue
    bindingLookup := generatedLocal.resolves
    bindingKind := generatedLocal.kind
    localLookup := localLookup
    valueRelated := valueRelated
    evaluation := by
      rw [decay]
      simpa [ToClight.localExpr, generatedLocal.kind] using
        ClightSemantics.EvalExpr.lvalue
          (ClightSemantics.EvalLValue.local localLookup)
          dereference
  }

/--
The representation certificate attached to one successful
self-tail decomposition. It is checked over the retained parameter and
argument lists stored by `TailCallEmission`.
-/
structure TailCallReadinessCertificate
    {directContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {tailStatements : List Surface.Statement}
    (tailCall :
      CertiLean.EmitC.SemanticBridge.TailCallEmission
        directContext declaration tailStatements) : Prop where
  arguments :
    Readiness.TailArgumentsReady
      tailCall.parameters tailCall.arguments

/--
Lift readiness of the original impure-LCNF call arguments through the exact
zip, void filter, and projections recorded by a successful
`emitTailCall` execution.
-/
theorem TailCallReadinessCertificate.ofCallArguments
    {directContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {tailStatements : List Surface.Statement}
    {tailCall :
      CertiLean.EmitC.SemanticBridge.TailCallEmission
        directContext declaration tailStatements}
    (ready :
      Readiness.CallArgumentsReady
        directContext.currentParameters.toList
        tailCall.argumentArray.toList) :
    TailCallReadinessCertificate tailCall := by
  refine ⟨?_⟩
  rw [tailCall.parameters_eq, tailCall.arguments_eq,
    tailCall.pairs_eq]
  exact ready.filterVoid

/--
Attach pre-filter call readiness to the exact self-tail branch selected by
`emitBasicBlock`. The two independently decomposed argument arrays
are equal because both equations describe the same LCNF declaration value.
-/
theorem TailCallReadinessCertificate.ofBasicBlockEmission
    {directContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {tailStatements : List Surface.Statement}
    (emission :
      CertiLean.EmitC.SemanticBridge.SelfTailCallBasicBlockEmission
        directContext declaration next tailStatements)
    (ready :
      Readiness.CallArgumentsReady
        directContext.currentParameters.toList
        emission.selection.argumentArray.toList) :
    TailCallReadinessCertificate emission.tailCall := by
  have argumentArrays :
      emission.tailCall.argumentArray =
        emission.selection.argumentArray := by
    have declarationValues :
        Lean.Compiler.LCNF.LetValue.fap
            emission.tailCall.functionName
            emission.tailCall.argumentArray =
          Lean.Compiler.LCNF.LetValue.fap
            directContext.currentFunction
            emission.selection.argumentArray :=
      emission.tailCall.declarationValue.symm.trans
        emission.selection.declarationValue
    injection declarationValues
  apply TailCallReadinessCertificate.ofCallArguments
  simpa only [argumentArrays] using ready

/--
Obtain the self-tail certificate from whole-body readiness. The
selected call is an exact leading full self-application, so the declaration
judgment supplies the pre-filter parameter/argument invariant directly.
-/
theorem TailCallReadinessCertificate.ofCodeSelfCallsReady
    {directContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {tailStatements : List Surface.Statement}
    (emission :
      CertiLean.EmitC.SemanticBridge.SelfTailCallBasicBlockEmission
        directContext declaration next tailStatements)
    (ready :
      Readiness.CodeSelfCallsReady
        directContext.currentFunction
        directContext.currentParameters.toList
        (.let declaration next)) :
    TailCallReadinessCertificate emission.tailCall := by
  apply TailCallReadinessCertificate.ofBasicBlockEmission emission
  exact
    ready.letValue.ofFap
      emission.selection.declarationValue

/--
Obtain the self-tail readiness certificate from validation of the
complete impure declaration emitted by `emitFunctionDefinition`. The context
equation is the exact record update performed by the emitter before
it calls `emitCode`.
-/
theorem TailCallReadinessCertificate.ofDeclarationCertificate
    {baseContext directContext : Direct.Context}
    {functionDeclaration : Lean.Compiler.LCNF.Decl .impure}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {next : Lean.Compiler.LCNF.Code .impure}
    {tailStatements : List Surface.Statement}
    (emission :
      CertiLean.EmitC.SemanticBridge.SelfTailCallBasicBlockEmission
        directContext declaration next tailStatements)
    (certificate :
      CertiLean.Passes.ToImpureReadiness.DeclarationCertificate
        functionDeclaration)
    (context_eq :
      directContext = {
        baseContext with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (value_eq :
      functionDeclaration.value = .code (.let declaration next)) :
    TailCallReadinessCertificate emission.tailCall := by
  apply TailCallReadinessCertificate.ofCodeSelfCallsReady emission
  simpa only [context_eq] using
    certificate.codeSelfCallsReady value_eq

/--
The retained-list certificate aligns with the exact triples constructed by
the successful `mapM emitArg` and stored in the decomposition.
-/
theorem TailCallReadinessCertificate.triplesReady
    {directContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {tailStatements : List Surface.Statement}
    {tailCall :
      CertiLean.EmitC.SemanticBridge.TailCallEmission
        directContext declaration tailStatements}
    (certificate : TailCallReadinessCertificate tailCall) :
    Readiness.TailCallTriplesReady tailCall.triples := by
  have surfaceLength :
      tailCall.surfaceArguments.length =
        tailCall.arguments.length :=
    Readiness.mapM_ok_length tailCall.surfaceArgumentsEmission
  rw [tailCall.triples_eq]
  exact certificate.arguments.toTailCallTriples surfaceLength

/--
The checked declaration step and the readable temporary value it establishes
for one changed buffered self-tail argument.
-/
structure BufferedTailDeclarationHeadResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (parameter : Lean.Compiler.LCNF.Param .impure)
    (argument : Lean.Compiler.LCNF.Arg .impure)
    (initialLoweringState finalLoweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (index : Nat)
    (surfaceType : Surface.CType)
    (surfaceArgument : Surface.Expr)
    (sourceValue : rt.Value) : Type where
  argumentReady :
    Readiness.TailCallTripleReady
      ((parameter, argument), surfaceArgument)
  typeEmission :
    Direct.ofImpureType parameter.type = .ok surfaceType
  step :
    CertiLean.EmitC.SemanticBridge.GeneratedStatementStep
      model clightContext initialLoweringState finalLoweringState
      targetLocals targetLocals initialTemps finalTemps
      initialMemory finalMemory
      (.declare .automatic surfaceType
        ("_tmp_" ++ toString index)
        (some (.expression surfaceArgument)))
  read :
    BufferedTemporaryRead refinement finalLoweringState targetLocals
      finalTemps finalMemory index surfaceType sourceValue
  preservesEarlier :
    ∀ {earlierIndex : Nat}
      {earlierSurfaceType : Surface.CType}
      {earlierSourceValue : rt.Value},
      earlierIndex < index →
      BufferedTemporaryRead refinement initialLoweringState
          targetLocals initialTemps initialMemory earlierIndex
          earlierSurfaceType earlierSourceValue →
        BufferedTemporaryRead refinement finalLoweringState
          targetLocals finalTemps finalMemory earlierIndex
          earlierSurfaceType earlierSourceValue

/-- The buffered temporary lowers to its exact prepared Clight local read. -/
theorem BufferedTemporaryRead.lowerExpression
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : rt.Value}
    (read :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps memory index surfaceType sourceValue) :
    (ToClight.lowerExpr clightContext
        (.local ("_tmp_" ++ toString index) surfaceType)).run
          loweringState =
      .ok
        ({ setup := []
           value :=
             ToClight.decayArray
               (ToClight.localExpr read.binding) },
          loweringState) :=
  CertiLean.EmitC.SemanticBridge.lower_local_expression
    clightContext loweringState read.binding
    ("_tmp_" ++ toString index) surfaceType
    read.bindingLookup

/--
Transport one buffered read across lowering bookkeeping that preserves every
previously successful local lookup.
-/
def BufferedTemporaryRead.rebaseLoweringState
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : rt.Value}
    (preservesLocal :
      ∀ {name : String} {binding : ToClight.LocalBinding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (read :
      BufferedTemporaryRead refinement initialLoweringState targetLocals
        targetTemps memory index surfaceType sourceValue) :
    BufferedTemporaryRead refinement finalLoweringState targetLocals
      targetTemps memory index surfaceType sourceValue :=
  { read with
    bindingLookup := preservesLocal read.bindingLookup }

/--
An assignment to a differently named generated local preserves one buffered
temporary read. Source-name injectivity and function-entry local-block
injectivity turn the C-name separation into the required memory separation.
-/
def BufferedTemporaryRead.preservedByAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : rt.Value}
    {destinationName : String}
    {destinationBinding : ToClight.LocalBinding}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    {assignedValue : model.Value}
    (read :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps memory index surfaceType sourceValue)
    (namesDistinct :
      destinationName ≠ "_tmp_" ++ toString index)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory') :
    BufferedTemporaryRead refinement loweringState targetLocals
      targetTemps memory' index surfaceType sourceValue := by
  have identifiersDistinct :
      destinationBinding.identifier ≠ read.binding.identifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      boundary.sourceIdentifiersInjective
      namesDistinct
      (loweringIdentifiers destinationBindingLookup)
      (loweringIdentifiers read.bindingLookup)
  exact {
    binding := read.binding
    readBlock := read.readBlock
    targetValue := read.targetValue
    bindingLookup := read.bindingLookup
    bindingKind := read.bindingKind
    localLookup := read.localLookup
    valueRelated := read.valueRelated
    evaluation := by
      have readEvaluation := read.evaluation
      have readLocalLookup := read.localLookup
      generalize hreadType : read.binding.type = readType at readLocalLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.bindingKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            readLocalLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.bindingKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.local_variable_preserved_by_assignment
            boundary.assignmentSeparation localBlocksInjective
            destinationLocalLookup readLocalLookup identifiersDistinct
            assignment readEvaluation
  }

/--
Two generated buffered-temporary names are distinct whenever their
indices are distinct.
-/
theorem tailTemporaryName_ne
    {leftIndex rightIndex : Nat}
    (indicesDistinct : leftIndex ≠ rightIndex) :
    "_tmp_" ++ toString leftIndex ≠
      "_tmp_" ++ toString rightIndex := by
  intro namesEqual
  have representationsEqual :
      toString leftIndex = toString rightIndex :=
    (String.append_right_inj "_tmp_").mp namesEqual
  exact indicesDistinct
    (Nat.repr_injective
      (by
        simpa [Nat.toString_eq_repr] using representationsEqual))

/--
The store that initializes a newly declared generated local preserves an
earlier buffered temporary. Unlike `preservedByAssignment`, the destination
is justified directly by the global source-name allocation because it was not
yet present in the lowering state's local stack before this declaration.
-/
def BufferedTemporaryRead.preservedByResolvedAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : rt.Value}
    {destinationName : String}
    {destinationIdentifier : Clight.Ident}
    {destinationType : Clight.CType}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    {assignedValue : model.Value}
    (read :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps memory index surfaceType sourceValue)
    (namesDistinct :
      destinationName ≠ "_tmp_" ++ toString index)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationIdentifierResolution :
      clightContext.identifier destinationName =
        some destinationIdentifier)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationIdentifier =
        some (assignedBlock, destinationType))
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory') :
    BufferedTemporaryRead refinement loweringState targetLocals
      targetTemps memory' index surfaceType sourceValue := by
  have identifiersDistinct :
      destinationIdentifier ≠ read.binding.identifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      boundary.sourceIdentifiersInjective namesDistinct
      destinationIdentifierResolution
      (loweringIdentifiers read.bindingLookup)
  exact {
    binding := read.binding
    readBlock := read.readBlock
    targetValue := read.targetValue
    bindingLookup := read.bindingLookup
    bindingKind := read.bindingKind
    localLookup := read.localLookup
    valueRelated := read.valueRelated
    evaluation := by
      have readEvaluation := read.evaluation
      have readLocalLookup := read.localLookup
      generalize hreadType : read.binding.type = readType at readLocalLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.bindingKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            readLocalLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.bindingKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.local_variable_preserved_by_assignment
            boundary.assignmentSeparation localBlocksInjective
            destinationLocalLookup readLocalLookup identifiersDistinct
            assignment readEvaluation
  }

/--
The `lean_box(0)` call preserves a buffered stack-local read while
the result temporary and memory advance.
-/
def BufferedTemporaryRead.preservedByBoxErased
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : rt.Value}
    {external : Clight.ExternalFunction}
    {zeroValue resultValue : model.Value}
    {trace : model.Trace}
    (read :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps memory index surfaceType sourceValue)
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (externalCall :
      model.externalCall external [zeroValue] memory
        trace resultValue memory') :
    BufferedTemporaryRead refinement loweringState targetLocals
      targetTemps' memory' index surfaceType sourceValue := by
  exact {
    binding := read.binding
    readBlock := read.readBlock
    targetValue := read.targetValue
    bindingLookup := read.bindingLookup
    bindingKind := read.bindingKind
    localLookup := read.localLookup
    valueRelated := read.valueRelated
    evaluation := by
      have readEvaluation := read.evaluation
      have readLocalLookup := read.localLookup
      generalize hreadType : read.binding.type = readType at readLocalLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.bindingKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            readLocalLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.bindingKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact .lvalue
          (.local readLocalLookup)
          (boundary.boxErasedPreservesDereference
            externalName externalCall
            (ClightSemantics.EvalExpr.local_variable_dereference
              readLocalLookup readEvaluation))
  }

/--
Prepared reads for every changed entry in the exact indexed triple list used
by the buffered self-tail declaration and copy passes.

This is a structurally recursive family, matching the representation used for
the direct branch's prepared reads. A same-parameter entry contributes no
read; a changed entry records the emitted type, its exact temporary read, and
the recursively prepared suffix.
-/
def BufferedTemporaryReads
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    List ConstructorCorrespondence.IndexedTailCallTriple →
      List rt.Value → Type
  | [], [] =>
      Unit
  | ((((parameter, argument), _surfaceArgument), index) :: triples),
      sourceValue :: sourceValues =>
      if Direct.parameterEqualsArgument parameter argument = true then
        BufferedTemporaryReads refinement loweringState targetLocals
          targetTemps memory triples sourceValues
      else
        PSigma fun surfaceType : Surface.CType =>
          PSigma fun _typeEmission :
              Direct.ofImpureType parameter.type = .ok surfaceType =>
            PSigma fun _head :
                BufferedTemporaryRead refinement loweringState targetLocals
                  targetTemps memory index surfaceType sourceValue =>
              BufferedTemporaryReads refinement loweringState targetLocals
                targetTemps memory triples sourceValues
  | _, _ =>
      Empty

/-- The empty indexed triple/value lists require no prepared reads. -/
def BufferedTemporaryReads.done
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory} :
    BufferedTemporaryReads refinement loweringState targetLocals
      targetTemps memory [] [] :=
  ()

/-- An entry omitted by `filterMapM` contributes no temporary. -/
def BufferedTemporaryReads.skip
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {argument : Lean.Compiler.LCNF.Arg .impure}
    {surfaceArgument : Surface.Expr}
    {index : Nat}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (same :
      Direct.parameterEqualsArgument parameter argument = true)
    (tail :
      BufferedTemporaryReads refinement loweringState targetLocals
        targetTemps memory triples sourceValues) :
    BufferedTemporaryReads refinement loweringState targetLocals
      targetTemps memory
      ((((parameter, argument), surfaceArgument), index) :: triples)
      (sourceValue :: sourceValues) := by
  simpa [BufferedTemporaryReads, same] using tail

/-- A retained entry records its exact typed temporary read. -/
def BufferedTemporaryReads.changed
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {argument : Lean.Compiler.LCNF.Arg .impure}
    {surfaceArgument : Surface.Expr}
    {index : Nat}
    {surfaceType : Surface.CType}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (changed :
      Direct.parameterEqualsArgument parameter argument = false)
    (typeEmission :
      Direct.ofImpureType parameter.type = .ok surfaceType)
    (head :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps memory index surfaceType sourceValue)
    (tail :
      BufferedTemporaryReads refinement loweringState targetLocals
        targetTemps memory triples sourceValues) :
    BufferedTemporaryReads refinement loweringState targetLocals
      targetTemps memory
      ((((parameter, argument), surfaceArgument), index) :: triples)
      (sourceValue :: sourceValues) := by
  simp only [BufferedTemporaryReads, changed, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨surfaceType, typeEmission, head, tail⟩

/-- Drop the aligned head entry from a prepared buffered-read certificate. -/
def BufferedTemporaryReads.tail
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {argument : Lean.Compiler.LCNF.Arg .impure}
    {surfaceArgument : Surface.Expr}
    {index : Nat}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (reads :
      BufferedTemporaryReads refinement loweringState targetLocals
        targetTemps memory
        ((((parameter, argument), surfaceArgument), index) :: triples)
        (sourceValue :: sourceValues)) :
    BufferedTemporaryReads refinement loweringState targetLocals
      targetTemps memory triples sourceValues := by
  cases same :
      Direct.parameterEqualsArgument parameter argument with
  | false =>
      simp only [BufferedTemporaryReads, same, Bool.false_eq_true,
        ↓reduceIte] at reads
      exact reads.2.2.2
  | true =>
      simpa only [BufferedTemporaryReads, same, ↓reduceIte] using reads

/-- The retained payload exposed without choosing its emitted type externally. -/
structure BufferedTemporaryChangedEntry
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (parameter : Lean.Compiler.LCNF.Param .impure)
    (index : Nat)
    (sourceValue : rt.Value) where
  surfaceType : Surface.CType
  typeEmission :
    Direct.ofImpureType parameter.type = .ok surfaceType
  read :
    BufferedTemporaryRead refinement loweringState targetLocals
      targetTemps memory index surfaceType sourceValue

/-- Expose the retained emitted type, proof, and temporary read together. -/
def BufferedTemporaryReads.changedEntry
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {argument : Lean.Compiler.LCNF.Arg .impure}
    {surfaceArgument : Surface.Expr}
    {index : Nat}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (changed :
      Direct.parameterEqualsArgument parameter argument = false)
    (reads :
      BufferedTemporaryReads refinement loweringState targetLocals
        targetTemps memory
        ((((parameter, argument), surfaceArgument), index) :: triples)
        (sourceValue :: sourceValues)) :
    BufferedTemporaryChangedEntry refinement loweringState targetLocals
      targetTemps memory parameter index sourceValue := by
  simp only [BufferedTemporaryReads, changed, Bool.false_eq_true,
    ↓reduceIte] at reads
  exact {
    surfaceType := reads.1
    typeEmission := reads.2.1
    read := reads.2.2.1
  }

/-- Transform every retained temporary read while preserving list alignment. -/
noncomputable def BufferedTemporaryReads.map
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {sourceValues : List rt.Value}
    (mapRead :
      ∀ {index : Nat} {surfaceType : Surface.CType}
          {sourceValue : rt.Value},
        BufferedTemporaryRead refinement initialLoweringState
            initialLocals initialTemps initialMemory
            index surfaceType sourceValue →
          BufferedTemporaryRead refinement finalLoweringState
            finalLocals finalTemps finalMemory
            index surfaceType sourceValue)
    (reads :
      BufferedTemporaryReads refinement initialLoweringState
        initialLocals initialTemps initialMemory triples sourceValues) :
    BufferedTemporaryReads refinement finalLoweringState
      finalLocals finalTemps finalMemory triples sourceValues := by
  induction triples generalizing sourceValues with
  | nil =>
      cases sourceValues with
      | nil =>
          exact ()
      | cons =>
          nomatch reads
  | cons triple triples inductionHypothesis =>
      rcases triple with ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
      cases sourceValues with
      | nil =>
          nomatch reads
      | cons sourceValue sourceValues =>
          cases same :
              Direct.parameterEqualsArgument parameter argument with
          | false =>
              simp only [BufferedTemporaryReads, same,
                Bool.false_eq_true, ↓reduceIte] at reads ⊢
              rcases reads with
                ⟨surfaceType, typeEmission, head, tail⟩
              exact
                ⟨surfaceType, typeEmission, mapRead head,
                  inductionHypothesis tail⟩
          | true =>
              simp only [BufferedTemporaryReads, same, ↓reduceIte]
                at reads ⊢
              exact inductionHypothesis reads

/--
One generated parameter assignment preserves all buffered temporary reads.
The destination name comes from `parameterExpression`, so it is separated
from every `_tmp_i` name by construction.
-/
noncomputable def BufferedTemporaryReads.preservedByParameterAssignment
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {triples :
      List ConstructorCorrespondence.IndexedTailCallTriple}
    {sourceValues : List rt.Value}
    {parameter : Lean.Compiler.LCNF.Param .impure}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    {destinationBinding : ToClight.LocalBinding}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    {assignedValue : model.Value}
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType))
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (reads :
      BufferedTemporaryReads refinement loweringState targetLocals
        targetTemps memory triples sourceValues) :
    BufferedTemporaryReads refinement loweringState targetLocals
      targetTemps memory' triples sourceValues := by
  exact BufferedTemporaryReads.map
    (fun read =>
      read.preservedByAssignment boundary
          (Direct.parameterExpression_name_ne_tailTemporary
            parameterEmission _)
          loweringIdentifiers destinationBindingLookup
          localBlocksInjective destinationLocalLookup assignment)
    reads

/--
Package one buffered temporary read and destination store as the exact
copy statement, checked lowering, and concrete memory transition.
-/
def BufferedTemporaryRead.tailCopyStep
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : rt.Value}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    {destinationBinding : ToClight.LocalBinding}
    {converted : model.Value}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (read :
      BufferedTemporaryRead refinement loweringState targetLocals
        targetTemps memory index surfaceType sourceValue)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (destinationKind :
      destinationBinding.kind = .variable)
    (evalLeft :
      ClightSemantics.EvalLValue model targetLocals targetTemps
        memory (ToClight.localExpr destinationBinding)
        block offset bitfield)
    (cast :
      model.cast read.targetValue
          (ToClight.decayArray
            (ToClight.localExpr read.binding)).typeOf
          (ToClight.localExpr destinationBinding).typeOf
          memory =
        some converted)
    (assign :
      model.assign
          (ToClight.localExpr destinationBinding).typeOf
          memory block offset bitfield converted memory') :
    CertiLean.EmitC.SemanticBridge.GeneratedStatementStep
      model clightContext loweringState loweringState
      targetLocals targetLocals targetTemps targetTemps
      memory memory'
      (.assign
        (.local destinationName destinationSurfaceType)
        (.local ("_tmp_" ++ toString index) surfaceType)) :=
  (CertiLean.EmitC.SemanticBridge.ScalarStoreStep.assignment
    (CertiLean.EmitC.SemanticBridge.lower_local_lvalue
      clightContext loweringState destinationBinding
      destinationName destinationSurfaceType
      destinationBindingLookup destinationKind)
    read.lowerExpression evalLeft read.evaluation cast assign
  ).toGeneratedStatementStep

universe u

end CertiLean.EmitC.RuntimeRefinement

/-!
### Canonical object-pointer reads

This module turns the type-indexed canonicality retained by a captured local
read into the exact `lean_object *` conversion used by generated runtime calls.
Keeping this bridge above both runtime refinement and the concrete runtime
header avoids making the foundational refinement certificate depend on one
particular header representation.
-/

namespace CertiLean.EmitC.RuntimeRefinement

open Lean
open CertiLean.CompCert.V318

/--
A variable binding whose type is the lowering of `lean_object *` has the Clight
type that the pinned runtime header selects for `lean_object *`, and so does
the expression that reads it.
-/
theorem objectPointerLocal
    {clightContext : ToClight.Context}
    {binding : ToClight.LocalBinding}
    (translation :
      ToClight.ofType clightContext .leanObjectPointer = .ok binding.type)
    (kind : binding.kind = .variable) :
    binding.type = RuntimeHeaderClight.objectPointerType clightContext ∧
      (ToClight.decayArray (ToClight.localExpr binding)).typeOf =
        RuntimeHeaderClight.objectPointerType clightContext := by
  simp only [Surface.CType.leanObjectPointer, ToClight.ofType,
    Bind.bind, Pure.pure, Except.bind, Except.pure] at translation
  have bindingType :
      binding.type = RuntimeHeaderClight.objectPointerType clightContext := by
    simpa [RuntimeHeaderClight.objectPointerType,
      InitializationHeaderClight.objectPointerType] using
      (Except.ok.inj translation).symm
  refine ⟨bindingType, ?_⟩
  simp [ToClight.localExpr, kind, bindingType,
    ToClight.decayArray, Clight.Expr.typeOf,
    RuntimeHeaderClight.objectPointerType,
    InitializationHeaderClight.objectPointerType, ToClight.pointerType]

end CertiLean.EmitC.RuntimeRefinement

/-!
### Target-only reads of captured generated locals

Lowering and Clight execution of a captured LCNF argument consume only the
generated local's emitted name, checked binding, evaluation, and canonical
target value. The source-to-target value relation belongs to the surrounding
simulation invariant and can evolve independently.

This module isolates that target-only certificate. Both the original
whole-execution refinement and the exact world-indexed refinement can forget
their semantic relation into this common boundary.
-/

namespace CertiLean.EmitC.RuntimeRefinement

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge

/-- Generated-Clight read of one emitted captured argument. -/
structure CapturedLocalTargetRead
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentId : FVarId) : Type where
  sourceName : String
  sourceSurfaceType : Surface.CType
  sourceBinding : ToClight.LocalBinding
  readBlock : model.Block
  targetValue : model.Value
  argumentEmission :
    directContext.local argumentId =
      .ok (.local sourceName sourceSurfaceType)
  sourceBindingLookup :
    ToClight.findLocal? sourceName loweringState.locals =
      some sourceBinding
  sourceTypeTranslation :
    ToClight.ofType clightContext sourceSurfaceType =
      .ok sourceBinding.type
  sourceKind :
    sourceBinding.kind = .variable
  sourceLocalLookup :
    targetLocals sourceBinding.identifier =
      some (readBlock, sourceBinding.type)
  targetObjectCasted :
    sourceSurfaceType = .leanObjectPointer →
      ClightSemantics.CastedValue model sourceBinding.type targetValue
  evaluation :
    ClightSemantics.EvalExpr model targetLocals targetTemps memory
      (ToClight.decayArray (ToClight.localExpr sourceBinding))
      targetValue

/-- Forget the value relation of a captured read, keeping its exact target emission and read. -/
def CapturedLocalReadWith.toTargetRead
    {Source : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : FVarId}
    {sourceValue : Source}
    (read :
      CapturedLocalReadWith clightContext ValueRelation directContext loweringState
        targetLocals targetTemps memory argumentId sourceValue) :
    CapturedLocalTargetRead model clightContext directContext loweringState targetLocals
      targetTemps memory argumentId :=
  { read with }

namespace CapturedLocalTargetRead

/-- Recover the checked generated-local binding certificate. -/
def generatedLocalBindingCertificate
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : FVarId}
    (read :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory argumentId) :
    GeneratedLocalBindingCertificate clightContext loweringState
      read.sourceSurfaceType read.sourceName :=
  GeneratedLocalBindingCertificate.ofResolution
    read.sourceBinding read.sourceTypeTranslation read.sourceKind
    read.sourceBindingLookup

/-- Forget argument emission while retaining the exact generated-local read. -/
@[no_expose] def toGeneratedLocalRead
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : FVarId}
    (read :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory argumentId) :
    GeneratedLocalRead (clightContext := clightContext) model loweringState
      targetLocals targetTemps memory where
  surfaceType := read.sourceSurfaceType
  name := read.sourceName
  generatedLocal := read.generatedLocalBindingCertificate
  readBlock := read.readBlock
  targetValue := read.targetValue
  localLookup := read.sourceLocalLookup
  evaluation := read.evaluation

/-- The captured argument lowers to its exact generated local expression. -/
theorem lowerExpression
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : FVarId}
    (read :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory argumentId) :
    (ToClight.lowerExpr clightContext
        (.local read.sourceName read.sourceSurfaceType)).run loweringState =
      .ok
        ({ setup := []
           value :=
             ToClight.decayArray
               (ToClight.localExpr read.sourceBinding) },
          loweringState) :=
  read.toGeneratedLocalRead.lowerExpression

/-- An emitted object argument has the pinned `lean_object *` Clight type. -/
theorem objectPointerType
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {argumentId : FVarId}
    (read :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory argumentId)
    (sourceType : read.sourceSurfaceType = .leanObjectPointer) :
    (ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)).typeOf =
      RuntimeHeaderClight.objectPointerType clightContext :=
  (objectPointerLocal (sourceType ▸ read.sourceTypeTranslation)
    read.sourceKind).2

/-- An emitted object argument supplies its exact target conversion. -/
theorem objectPointerCast
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {argumentId : FVarId}
    (read :
      CapturedLocalTargetRead model clightContext directContext loweringState
        targetLocals targetTemps memory argumentId)
    (sourceType : read.sourceSurfaceType = .leanObjectPointer) :
    model.cast read.targetValue
        (ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)).typeOf
        (RuntimeHeaderClight.objectPointerType clightContext)
        memory' =
      some read.targetValue := by
  rw [read.objectPointerType sourceType]
  simpa only [(objectPointerLocal (sourceType ▸ read.sourceTypeTranslation)
      read.sourceKind).1] using
    (read.targetObjectCasted sourceType).cast memory'

end CapturedLocalTargetRead

end CertiLean.EmitC.RuntimeRefinement
