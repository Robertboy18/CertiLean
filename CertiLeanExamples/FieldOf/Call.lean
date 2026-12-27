/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all Lean.Compiler.LCNF.Types
import all CertiLeanExamples.FieldOf.Field
public import CertiLeanExamples.FieldOf.Field
public import CertiLean.EndToEnd.Closing.Object

/-!
# `fieldOf` calls `field`: the module closed by the general theorem

`fieldOfFunction.declaration`, the internalized declaration of `fieldOf` that the pipeline run
`evaluation` records, has the body `fieldOfCode`: `let _x.5 := field p.4; return _x.5`
(`fieldOfValue_eq`, checked by the kernel). `fieldOfPlacement` places that body in its lowered C
function `fieldOfLowered`.

`fieldDeclarations` is the module `[fieldDeclaration, fieldOfDeclaration]`, and `functions` sends
`field` and `fieldOf` to their lowered C functions.

`fieldOfReady` certifies the body of `fieldOf` (`CalleeBodyReady`) with `body_ready`: one kernel
evaluation of the body validator `BodyModule.validate` over the call target `field`
(`CallTarget.ofLookup` at the identifier `fieldIdentifier` under which `checked` defines
`fieldLowered.function`), and `BodyModule.validate_sound`.
`closedPrimitives_callsRefine` closes the module: with `fieldModuleCallee` and
`fieldOfModuleCallee`, `bodiesRefine_of_moduleCallees` and `callsRefine_closeCalls` give
`CallsRefine` for the calls of `closedPrimitives`, the primitives of `Source.Model.prims` with the
calls answered by the closed call relation of `fieldDeclarations`.

Kept while `lake exe certify` does not certify `field` (the body validator leaves
the hole `let fst.2 := proj[0] p.1`) or `fieldOf`: this module is the sole
evidence for a module call of a function with a projection.
-/

@[expose] public section

namespace CertiLean.EndToEnd.FieldOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-! ## The body of `fieldOf` -/

/-- The internalized declaration of `fieldOf`. -/
abbrev fieldOfDeclaration : Decl .impure :=
  fieldOfFunction.declaration

/-- The internalized parameter `p.4 : obj` of `fieldOf`, borrowed. -/
abbrev fieldOfParameter : Param .impure where
  fvarId := uniqFVarId 4
  binderName := .num `p 4
  type := obj
  borrow := true

/-- The internalized call `let _x.5 := field p.4` of `fieldOf`. -/
abbrev fieldCallLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := uint32
  value := .fap `CertiLean.EndToEnd.FieldOf.field #[.fvar (uniqFVarId 4)]

/-- The impure LCNF body of `fieldOf`. -/
abbrev fieldOfCode : Code .impure :=
  .let fieldCallLet (.return fieldCallLet.fvarId)

certilean_certificate value_eq (name := fieldOfValue_eq) (declaration := fieldOfDeclaration)
    (code := fieldOfCode)

certilean_certificate params_eq (name := fieldOfParams_eq) (declaration := fieldOfDeclaration)
    (parameters := #[fieldOfParameter])

certilean_certificate declaration_mem (name := fieldOfDeclaration_mem)
    (declaration := fieldOfDeclaration) (function := fieldOfFunction)

/-- The emitter context inside `fieldOf`. -/
certilean_certificate directContext (name := fieldOfContext) (declaration := fieldOfDeclaration)

/-- The C names and modes the emitter resolves for `fieldOf`. -/
certilean_certificate information (name := fieldOfInformation) (declaration := fieldOfDeclaration)

certilean_certificate requireFunction_eq (name := fieldOfRequireFunction_eq)
    (declaration := fieldOfDeclaration) (information := fieldOfInformation)

certilean_certificate definition_eq (name := fieldOfDefinition_eq) (declaration := fieldOfDeclaration)
    (definition := fieldOfFunction.definition)

certilean_certificate lowered_eq (name := fieldOfLowered_eq) (function := fieldOfFunction)
    (lowered := fieldOfLowered)

/-! ## The emitted placement -/

/-- The lowering of `fieldOf`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (name := fieldOfParameterLowering)
    (definition := fieldOfFunction.definition) (stringTable := fieldOfFunction.stringTable)

/-- The lowering state at `_start` of `fieldOf`. -/
certilean_certificate startState (name := fieldOfStartState) (lowering := fieldOfParameterLowering)

/-- The Surface-C body the emitter produces for `fieldOf`. -/
certilean_certificate body (name := fieldOfSurfaceBody) (context := fieldOfContext)
    (code := fieldOfCode)

/-- The checked Clight lowering of `fieldOf`'s body at `_start`. -/
certilean_certificate bodyLowering (name := fieldOfBodyLowering) (body := fieldOfSurfaceBody)
    (state := fieldOfStartState)

/-- The emitted placement of `fieldOf`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := fieldOfPlacement) (model := clightModel checked)
    (definition := fieldOfFunction.definition) (stringTable := fieldOfFunction.stringTable)
    (body := fieldOfSurfaceBody) (code := fieldOfCode) (context := fieldOfContext)
    (lowered := fieldOfLowered) (lowering := fieldOfParameterLowering) (state := fieldOfStartState)
    (statements := fieldOfBodyLowering) (lowered_eq := fieldOfLowered_eq)

/-! ## Facts about the lowered function and the emitter context -/

/-- The parameter of `fieldOf`'s C function: `lean_object *v_p_4_`. -/
certilean_certificate lowered_parameters (name := fieldOfLowered_parameters)
    (lowered := fieldOfLowered)
    (parameters := [(LP64ClightContext.sourceIdentifier "v_p_4_", objectType)])

certilean_certificate emitJoinPoints_eq (name := fieldOfEmitJoinPoints_eq)
    (context := fieldOfContext) (code := fieldOfCode)

/-! ## The module -/

/-- The name of the internalized declaration of `field`. -/
theorem fieldDeclaration_name : fieldDeclaration.name = `CertiLean.EndToEnd.FieldOf.field := by
  kernel_rfl

/-- The name of the internalized declaration of `fieldOf`. -/
theorem fieldOfDeclaration_name :
    fieldOfDeclaration.name = `CertiLean.EndToEnd.FieldOf.fieldOf := by
  kernel_rfl

/-- The declarations of the module: `field` and `fieldOf`, which calls `field`. -/
abbrev fieldDeclarations : List (Decl .impure) :=
  [fieldDeclaration, fieldOfDeclaration]

/-- The Clight functions of the module's declarations: the lowered functions of `field` and
`fieldOf`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = `CertiLean.EndToEnd.FieldOf.field then some fieldLowered.function
  else if name = `CertiLean.EndToEnd.FieldOf.fieldOf then some fieldOfLowered.function
  else none

/-! ## The compiler readiness of `fieldOf` -/

/-- `fieldOf` calls `field`, of arity one, and matches on no constructor. -/
def fieldOfGlobals : GlobalInfo where
  functionArity name := if name = `CertiLean.EndToEnd.FieldOf.field then some 1 else none
  constructorTags _ := []

certilean_certificate globalsCovered (name := fieldOfGlobalsCovered) (context := fieldOfContext)
    (globals := fieldOfGlobals) (information := fieldInformation)

/-- The compiler readiness of `fieldOf`'s body: the call of `field` on the parameter, returned. -/
theorem fieldOfCodeReady :
    CodeReady fieldOfGlobals RuntimeLimits.lean64
      (Scope.empty.addParams fieldOfDeclaration.params.toList) fieldOfCode := by
  have members : fieldOfDeclaration.params.toList = [fieldOfParameter] := by
    rw [fieldOfParams_eq]
  rw [members]
  exact
    .letDecl
      ⟨rfl, by
        simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
          Scope.addVariable, Scope.empty]⟩
      (by
        simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
          Scope.empty])
      (.return (Or.inl rfl))

/-- The lowering identifiers of `fieldOf`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := fieldOfLoweringIdentifiers)
    (state := fieldOfStartState)

/-- `fieldOf`'s body calls `field`, not `fieldOf`. -/
certilean_certificate selfCallsReady (name := fieldOfSelfCallsReady) (context := fieldOfContext)
    (code := fieldOfCode)

/-! ## The callee -/

/-- `fieldOf` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
certilean_certificate callee (name := fieldOfCallee) (code := fieldOfCode)
    (context := fieldOfContext) (declaration := fieldOfDeclaration)
    (information := fieldOfInformation) (lowered := fieldOfLowered)
    (placement := fieldOfPlacement runtime) (state := fieldOfStartState)
    (joinPoints := fieldOfEmitJoinPoints_eq) (requireFunction_eq := fieldOfRequireFunction_eq)
    (value_eq := fieldOfValue_eq) (definition_eq := fieldOfDefinition_eq)
    (functionSection := functionSectionCertificate) (declaration_mem := fieldOfDeclaration_mem)
    (selfCallsReady := fieldOfSelfCallsReady) (globals := fieldOfGlobals)
    (globalsCovered := fieldOfGlobalsCovered) (ready := fieldOfCodeReady)
    (loweringIdentifiers := fieldOfLoweringIdentifiers)

/-! ## `fieldOf` as a declaration of its module -/

/--
**The body of `fieldOf` is certified.**

For every runtime interface, projection-helper identifiers and primitive set, the body of
`fieldOf` is certified for its generated callee `fieldOfCallee runtime` in the module
`fieldDeclarations` (`CalleeBodyReady`): the call let of `field`, whose argument is a variable
with the parameter type of `field` and whose type is the result type of `field`, then the
`return`. `body_ready` checks this by one kernel evaluation of `BodyModule.validate` and concludes
by `BodyModule.validate_sound`.
-/
theorem fieldOfReady
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds fieldDeclarations primitives functions
      (fieldOfCallee runtime) fieldOfCode := by
  body_ready {} using
    { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.FieldOf.field fieldIdentifier
        fieldLowered.function (by simp [functions]) lookup_field
        (definitionNamesNodup_of programCertificate checked_input)] }

/--
`fieldOf` as a declaration of the module `fieldDeclarations`, for every runtime interface,
projection-helper identifiers and primitive set: `ModuleCallee.ofReady` of its generated callee
`fieldOfCallee runtime` and the certificate `fieldOfReady` of its body.
-/
def fieldOfModuleCallee
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    ModuleCallee checked runtime projectionIds fieldDeclarations primitives functions
      fieldOfDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (fieldOfCallee runtime) checked_input rfl
    (by
      show functions fieldOfDeclaration.name = some fieldOfLowered.function
      rw [fieldOfDeclaration_name]
      simp [functions])
    fieldOfReady (fun _ _ => by decide +kernel)

/-! ## The module closed -/

/-- The boxes and unboxes of `Source.Model.prims` with the partial applications at the arities of
`fieldDeclarations` are the concrete box and unbox relations. -/
theorem prims_withPartialApply_boxingRefinement :
    CertiLean.Runtime.BoxingRefinement
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls fieldDeclarations)) where
  box _ _ _ _ _ evaluation := evaluation
  unbox _ _ _ _ _ evaluation := evaluation

/-- The primitives `Source.Model.prims` (the concrete box relation, no primitive calls) with the
calls answered by the closed call relation of the module `fieldDeclarations`. -/
def closedPrimitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls fieldDeclarations

/-- **The call knot for `field` and `fieldOf`.** For every runtime interface, with the projection
helpers of the generated-main inline header, the calls of `closedPrimitives` refine: each runs
the generated function of its callee, the one of `fieldOf` running the one of `field`
(`callsRefine_closeCalls` and `bodiesRefine_of_moduleCallees` with `fieldModuleCallee` and
`fieldOfModuleCallee`). -/
theorem closedPrimitives_callsRefine {runtime : Concrete.Runtime.Interface} :
    CallsRefine checked runtime Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      fieldDeclarations functions closedPrimitives.call :=
  callsRefine_closeCalls
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (bodiesRefine_of_moduleCallees fun d member => by
      by_cases isField : d = fieldDeclaration
      · subst isField
        exact fieldModuleCallee prims_withPartialApply_boxingRefinement
          (by rw [fieldDeclaration_name]; simp [functions]) (by decide +kernel)
      · have isFieldOf : d = fieldOfDeclaration := by
          simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
          exact member.resolve_left isField
        subst isFieldOf
        exact fieldOfModuleCallee)

end

end CertiLean.EndToEnd.FieldOf
