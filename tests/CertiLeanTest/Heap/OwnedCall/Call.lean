/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.OwnedCall.Field
import CertiLean.EndToEnd.Closing.Object

/-!
# `fieldOfOwned` calls `field` and releases its owned argument

`fieldOfOwnedFunction.declaration`, the internalized declaration of `fieldOfOwned` that the
pipeline run `evaluation` records, has the body `fieldOfOwnedCode`:
`let _x.5 := field p.4; dec[ref] p.4; return _x.5` (`fieldOfOwnedValue_eq`, checked by the
kernel), with the parameter `p.4` owned (`fieldOfOwnedParams_eq`). `fieldOfOwnedPlacement` places
that body in its lowered C function `fieldOfOwnedLowered`.

`fieldDeclarations` is the module `[fieldDeclaration, fieldOfOwnedDeclaration]`, and `functions`
sends `field` and `fieldOfOwned` to their lowered C functions. `fieldOfOwnedCallee` is the
`GeneratedCallee` of `fieldOfOwned` in the checked program `checked`.
-/

namespace CertiLeanTest.Heap.OwnedCall

open Lean
open CertiLean CertiLean.EndToEnd
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-! ## The body of `fieldOfOwned` -/

/-- The internalized declaration of `fieldOfOwned`. -/
abbrev fieldOfOwnedDeclaration : Decl .impure :=
  fieldOfOwnedFunction.declaration

/-- The internalized parameter `p.4 : obj` of `fieldOfOwned`, owned. -/
abbrev fieldOfOwnedParameter : Param .impure where
  fvarId := uniqFVarId 4
  binderName := .num `p 4
  type := obj
  borrow := false

/-- The internalized call `let _x.5 := field p.4` of `fieldOfOwned`. -/
abbrev fieldCallLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := uint32
  value := .fap `CertiLeanTest.Heap.OwnedCall.field #[.fvar (uniqFVarId 4)]

/-- The impure LCNF body of `fieldOfOwned`: the call of `field`, the release of `p.4`, and the
return of the call's result. -/
abbrev fieldOfOwnedCode : Code .impure :=
  .let fieldCallLet (.dec (uniqFVarId 4) 1 false false none (.return fieldCallLet.fvarId))

certilean_certificate value_eq (name := fieldOfOwnedValue_eq) (declaration := fieldOfOwnedDeclaration)
    (code := fieldOfOwnedCode)

certilean_certificate params_eq (name := fieldOfOwnedParams_eq)
    (declaration := fieldOfOwnedDeclaration) (parameters := #[fieldOfOwnedParameter])

certilean_certificate declaration_mem (name := fieldOfOwnedDeclaration_mem)
    (declaration := fieldOfOwnedDeclaration) (function := fieldOfOwnedFunction)

/-- The emitter context inside `fieldOfOwned`. -/
certilean_certificate directContext (name := fieldOfOwnedContext)
    (declaration := fieldOfOwnedDeclaration)

/-- The C names and modes the emitter resolves for `fieldOfOwned`. -/
certilean_certificate information (name := fieldOfOwnedInformation)
    (declaration := fieldOfOwnedDeclaration)

certilean_certificate requireFunction_eq (name := fieldOfOwnedRequireFunction_eq)
    (declaration := fieldOfOwnedDeclaration) (information := fieldOfOwnedInformation)

certilean_certificate definition_eq (name := fieldOfOwnedDefinition_eq)
    (declaration := fieldOfOwnedDeclaration) (definition := fieldOfOwnedFunction.definition)

certilean_certificate lowered_eq (name := fieldOfOwnedLowered_eq) (function := fieldOfOwnedFunction)
    (lowered := fieldOfOwnedLowered)

/-! ## The emitted placement -/

/-- The lowering of `fieldOfOwned`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (name := fieldOfOwnedParameterLowering)
    (definition := fieldOfOwnedFunction.definition)
    (stringTable := fieldOfOwnedFunction.stringTable)

/-- The lowering state at `_start` of `fieldOfOwned`. -/
certilean_certificate startState (name := fieldOfOwnedStartState)
    (lowering := fieldOfOwnedParameterLowering)

/-- The Surface-C body the emitter produces for `fieldOfOwned`. -/
certilean_certificate body (name := fieldOfOwnedSurfaceBody) (context := fieldOfOwnedContext)
    (code := fieldOfOwnedCode)

/-- The checked Clight lowering of `fieldOfOwned`'s body at `_start`. -/
certilean_certificate bodyLowering (name := fieldOfOwnedBodyLowering)
    (body := fieldOfOwnedSurfaceBody) (state := fieldOfOwnedStartState)

/-- The emitted placement of `fieldOfOwned`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := fieldOfOwnedPlacement) (model := clightModel checked)
    (definition := fieldOfOwnedFunction.definition)
    (stringTable := fieldOfOwnedFunction.stringTable) (body := fieldOfOwnedSurfaceBody)
    (code := fieldOfOwnedCode) (context := fieldOfOwnedContext) (lowered := fieldOfOwnedLowered)
    (lowering := fieldOfOwnedParameterLowering) (state := fieldOfOwnedStartState)
    (statements := fieldOfOwnedBodyLowering) (lowered_eq := fieldOfOwnedLowered_eq)

/-! ## Facts about the lowered function and the emitter context -/

/-- The parameter of `fieldOfOwned`'s C function: `lean_object *v_p_4_`. -/
certilean_certificate lowered_parameters (name := fieldOfOwnedLowered_parameters)
    (lowered := fieldOfOwnedLowered)
    (parameters := [(LP64ClightContext.sourceIdentifier "v_p_4_", objectType)])

certilean_certificate emitJoinPoints_eq (name := fieldOfOwnedEmitJoinPoints_eq)
    (context := fieldOfOwnedContext) (code := fieldOfOwnedCode)

/-! ## The module -/

/-- The name of the internalized declaration of `field`. -/
theorem fieldDeclaration_name : fieldDeclaration.name = `CertiLeanTest.Heap.OwnedCall.field := by
  kernel_rfl

/-- The name of the internalized declaration of `fieldOfOwned`. -/
theorem fieldOfOwnedDeclaration_name :
    fieldOfOwnedDeclaration.name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned := by
  kernel_rfl

/-- The declarations of the module: `field` and `fieldOfOwned`, which calls `field`. -/
abbrev fieldDeclarations : List (Decl .impure) :=
  [fieldDeclaration, fieldOfOwnedDeclaration]

/-- The Clight functions of the module's declarations: the lowered functions of `field` and
`fieldOfOwned`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = `CertiLeanTest.Heap.OwnedCall.field then some fieldLowered.function
  else if name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned then some fieldOfOwnedLowered.function
  else none

/-! ## The compiler readiness of `fieldOfOwned` -/

/-- `fieldOfOwned` calls `field`, of arity one, and matches on no constructor. -/
def fieldOfOwnedGlobals : GlobalInfo where
  functionArity name := if name = `CertiLeanTest.Heap.OwnedCall.field then some 1 else none
  constructorTags _ := []

certilean_certificate globalsCovered (name := fieldOfOwnedGlobalsCovered)
    (context := fieldOfOwnedContext) (globals := fieldOfOwnedGlobals)
    (information := fieldInformation)

/-- The compiler readiness of `fieldOfOwned`'s body: the call of `field` on the parameter, the
release of the parameter, and the return of the result. -/
theorem fieldOfOwnedCodeReady :
    CodeReady fieldOfOwnedGlobals RuntimeLimits.lean64
      (Scope.empty.addParams fieldOfOwnedDeclaration.params.toList) fieldOfOwnedCode := by
  have members : fieldOfOwnedDeclaration.params.toList = [fieldOfOwnedParameter] := by
    rw [fieldOfOwnedParams_eq]
  rw [members]
  exact
    .letDecl
      ⟨rfl, by
        simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
          Scope.addVariable, Scope.empty]⟩
      (by
        simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
          Scope.empty])
      (.decrement (Or.inr (Or.inl rfl)) rfl (.return (Or.inl rfl)))

/-- The lowering identifiers of `fieldOfOwned`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := fieldOfOwnedLoweringIdentifiers)
    (state := fieldOfOwnedStartState)

/-- `fieldOfOwned`'s body calls `field`, not `fieldOfOwned`. -/
certilean_certificate selfCallsReady (name := fieldOfOwnedSelfCallsReady)
    (context := fieldOfOwnedContext) (code := fieldOfOwnedCode)

/-! ## The callee -/

/-- `fieldOfOwned` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
certilean_certificate callee (name := fieldOfOwnedCallee) (code := fieldOfOwnedCode)
    (context := fieldOfOwnedContext) (declaration := fieldOfOwnedDeclaration)
    (information := fieldOfOwnedInformation) (lowered := fieldOfOwnedLowered)
    (placement := fieldOfOwnedPlacement runtime) (state := fieldOfOwnedStartState)
    (joinPoints := fieldOfOwnedEmitJoinPoints_eq)
    (requireFunction_eq := fieldOfOwnedRequireFunction_eq) (value_eq := fieldOfOwnedValue_eq)
    (definition_eq := fieldOfOwnedDefinition_eq) (functionSection := functionSectionCertificate)
    (declaration_mem := fieldOfOwnedDeclaration_mem) (selfCallsReady := fieldOfOwnedSelfCallsReady)
    (globals := fieldOfOwnedGlobals) (globalsCovered := fieldOfOwnedGlobalsCovered)
    (ready := fieldOfOwnedCodeReady) (loweringIdentifiers := fieldOfOwnedLoweringIdentifiers)

/-- The boxes and unboxes of `Source.Model.prims` with the partial applications at the arities of
`fieldDeclarations` are the concrete box and unbox relations. -/
theorem prims_withPartialApply_boxingRefinement :
    CertiLean.Runtime.BoxingRefinement
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls fieldDeclarations)) where
  box _ _ _ _ _ evaluation := evaluation
  unbox _ _ _ _ _ evaluation := evaluation

end

end CertiLeanTest.Heap.OwnedCall
