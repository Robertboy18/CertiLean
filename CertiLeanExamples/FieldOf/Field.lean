/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.FieldOf.Certificate
public import CertiLean.EndToEnd.ParameterEntry
public import CertiLeanExamples.FieldOf.Certificate
public import CertiLean.Simulation.Concrete.Body.Callee
public import CertiLean.EndToEnd.Body.Search
public import CertiLean.Tactic.CodeReady
public import CertiLean.EndToEnd.Closing.CalleeParameters

/-!
# `field` as a framed callee

`fieldFunction.declaration`, the internalized declaration of `field` that the pipeline run
`evaluation` records, has the body `fieldCode`:
`let fst.2 := oproj[0] p.1; let _x.3 := unbox fst.2; return _x.3` (`fieldValue_eq`, checked by
the kernel). `fieldPlacement`, computed by the kernel from the recorded module, places that body
in its lowered C function `fieldLowered`.

In the emitter context of each declaration of the module, the C locals of the module (the
parameters and `let`-bound locals of `field` and `fieldOf`) have pairwise different names:
`localNamesInjective_of_nodup` (EndToEnd/ParameterEntry.lean) proves it from a kernel check of the
local table where `fieldCallee` and `fieldOfCallee` need it.

`fieldCallee` is the `GeneratedCallee` of `field` in the checked program `checked`: that
placement, the readiness facts of the function-section certificate, and the compiler facts of the
body (`fieldCodeReady`, `fieldSelfCallsReady`), each computed by the kernel, and the parameter
origin and parameter facts of `p.1` from one kernel evaluation of
`Closing.calleeParametersCheck`.

`fieldReady` certifies the body (`CalleeBodyReady`), for every runtime interface, with the
projection helpers of the generated-main inline header and every primitive set whose unboxes are
concrete unboxes: the object projection `oproj[0]` (`lean_ctor_get`, kept in `checked` by
`EmittedProgram.Certificate.ofProgram`), then the `UInt32` unbox (`lean_unbox_uint32`), then a
`return`.

`fieldModuleCallee` is `field` as a declaration of every module that
contains it: its generated callee with that certificate (`ModuleCallee.ofReady`), so that
`bodiesRefine_of_moduleCallees` refines the body of `field`.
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

/-! ## The body of `field` -/

/-- The internalized declaration of `field`. -/
abbrev fieldDeclaration : Decl .impure :=
  fieldFunction.declaration

/-- The internalized `let` of `oproj[0] p.1`. -/
abbrev projectionLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `fst 2
  type := tobj
  value := .oproj 0 (uniqFVarId 1)

/-- The internalized `let` of `unbox fst.2`. -/
abbrev unboxLet : LetDecl .impure where
  fvarId := uniqFVarId 3
  binderName := .num `_x 3
  type := uint32
  value := .unbox (uniqFVarId 2)

/-- The impure LCNF body of `field`. -/
abbrev fieldCode : Code .impure :=
  .let projectionLet (.let unboxLet (.return (uniqFVarId 3)))

certilean_certificate value_eq (name := fieldValue_eq) (declaration := fieldDeclaration)
    (code := fieldCode)

/-- The emitter context inside `field`. -/
certilean_certificate directContext (name := fieldContext) (declaration := fieldDeclaration)

/-- The C names and modes the emitter resolves for `field`. -/
certilean_certificate information (name := fieldInformation) (declaration := fieldDeclaration)

certilean_certificate requireFunction_eq (name := fieldRequireFunction_eq)
    (declaration := fieldDeclaration) (information := fieldInformation)

certilean_certificate definition_eq (name := fieldDefinition_eq) (declaration := fieldDeclaration)
    (definition := fieldFunction.definition)

certilean_certificate lowered_eq (name := fieldLowered_eq) (function := fieldFunction)
    (lowered := fieldLowered)

/-! ## The emitted placement -/

/-- The lowering of `field`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (name := fieldParameterLowering)
    (definition := fieldFunction.definition) (stringTable := fieldFunction.stringTable)

/-- The lowering state at `_start` of `field`. -/
certilean_certificate startState (name := fieldStartState) (lowering := fieldParameterLowering)

/-- The Surface-C body the emitter produces for `field`. -/
certilean_certificate body (name := fieldSurfaceBody) (context := fieldContext) (code := fieldCode)

/-- The checked Clight lowering of `field`'s body at `_start`. -/
certilean_certificate bodyLowering (name := fieldBodyLowering) (body := fieldSurfaceBody)
    (state := fieldStartState)

/-- The emitted placement of `field`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := fieldPlacement) (model := clightModel checked)
    (definition := fieldFunction.definition) (stringTable := fieldFunction.stringTable)
    (body := fieldSurfaceBody) (code := fieldCode) (context := fieldContext)
    (lowered := fieldLowered) (lowering := fieldParameterLowering) (state := fieldStartState)
    (statements := fieldBodyLowering) (lowered_eq := fieldLowered_eq)

/-! ## The C locals of the module -/

certilean_certificate functionSectionCertificate

certilean_certificate declaration_mem (name := fieldDeclaration_mem)
    (declaration := fieldDeclaration) (function := fieldFunction)

/-! ## The generated function of `field` -/

certilean_certificate emitJoinPoints_eq (name := fieldEmitJoinPoints_eq)
    (context := fieldContext) (code := fieldCode)

/-- The parameter of `field`'s C function: `lean_object *v_p_1_`. -/
certilean_certificate lowered_parameters (name := fieldLowered_parameters) (lowered := fieldLowered)
    (parameters := [(LP64ClightContext.sourceIdentifier "v_p_1_", objectType)])

/-- The internalized parameter `p.1 : obj` of `field`, borrowed. -/
abbrev fieldParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `p 1
  type := obj
  borrow := true

certilean_certificate params_eq (name := fieldParams_eq) (declaration := fieldDeclaration)
    (parameters := #[fieldParameter])

/-! ## The compiler readiness of `field` -/

/-- The compiler readiness of `field`'s body: the projected object and the unboxed field are in
scope and fresh, and `UInt32` is a boxing scalar type. -/
theorem fieldCodeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams fieldDeclaration.params.toList) fieldCode := by
  rw [fieldParams_eq]
  two_lets_code_ready []

/-- `field`'s body contains no self call. -/
certilean_certificate selfCallsReady (name := fieldSelfCallsReady) (context := fieldContext)
    (code := fieldCode)

/-- The lowering identifiers of `field`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := fieldLoweringIdentifiers)
    (state := fieldStartState)

/-! ## The callee -/

/-- `field` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
certilean_certificate callee (name := fieldCallee) (code := fieldCode)
    (context := fieldContext) (declaration := fieldDeclaration) (information := fieldInformation)
    (lowered := fieldLowered) (placement := fieldPlacement runtime) (state := fieldStartState)
    (joinPoints := fieldEmitJoinPoints_eq) (requireFunction_eq := fieldRequireFunction_eq)
    (value_eq := fieldValue_eq) (definition_eq := fieldDefinition_eq)
    (functionSection := functionSectionCertificate) (declaration_mem := fieldDeclaration_mem)
    (selfCallsReady := fieldSelfCallsReady) (globals := GlobalInfo.empty)
    (globalsCovered := Readiness.ContextCoversGlobals.empty fieldContext)
    (ready := fieldCodeReady) (loweringIdentifiers := fieldLoweringIdentifiers)

/-! ## The certificate of the body -/

/--
**The body of `field` is certified.**

For every runtime interface, module `P`, primitive set whose unbox steps are concrete unbox steps,
and map `functions`, the body of `field` is certified for its generated callee
`fieldCallee runtime` with the projection helpers of the generated-main inline header
(`CalleeBodyReady`): the object projection `oproj[0]` of the parameter, run by the
`lean_ctor_get` that `checked` keeps (`EmittedProgram.Certificate.ofProgram`) over the
generated-main composites (`checked_composites`), then the `UInt32` unbox of the field, run by
`lean_unbox_uint32`, then the `return`. `body_ready` checks this by one kernel evaluation of
`BodyModule.validate` and concludes by `BodyModule.validate_sound`.
-/
theorem fieldReady
    {runtime : Concrete.Runtime.Interface}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions
      (fieldCallee runtime) fieldCode := by
  body_ready
    { projectionHeader := some ⟨rfl⟩,
      emittedProgram := some ⟨GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
        programCertificate [] Config.lp64InlineClosureFacts.header_eq⟩,
      composites := some ⟨checked_composites⟩, boxing := some ⟨boxingRefinement⟩ }

/-! ## The source runs of the body -/

/-! ## `field` as a declaration of its module -/

/--
`field` as a declaration of every module `P` no declaration of which has a void parameter
(`nonvoid`), for every runtime interface, primitive set whose unbox steps are concrete unbox steps,
and map `functions` that sends `field` to `fieldLowered.function`, with the projection helpers of
the generated-main inline header:
`ModuleCallee.ofReady` of its generated callee `fieldCallee runtime` and the certificate
`fieldReady` of its body, which calls nothing.
-/
def fieldModuleCallee
    {runtime : Concrete.Runtime.Interface}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    {functions : Name → Option Clight.Function}
    (mapped : functions fieldDeclaration.name = some fieldLowered.function)
    (nonvoid : ∀ d ∈ P, ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false) :
    ModuleCallee checked runtime Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      P primitives functions fieldDeclaration :=
  ModuleCallee.ofReady (certified := programCertificate) (fieldCallee runtime) checked_input rfl mapped
    (fieldReady boxingRefinement) fun _ _ => nonvoid

end

end CertiLean.EndToEnd.FieldOf
