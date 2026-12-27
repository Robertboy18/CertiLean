/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.CallChain.Certificate
public import CertiLean.EndToEnd.ParameterEntry
public import CertiLean.EndToEnd.Closing.CalleeParameters
public import CertiLeanExamples.CallChain.Certificate
public import CertiLean.EndToEnd.Body.Profile
public import CertiLean.Tactic.CodeReady
public import CertiLean.EndToEnd.Target

/-!
# `leaf` as a framed callee

`leafFunction.declaration`, the internalized declaration of `leaf` that the pipeline run
`evaluation` records, has the body `boxSomeCode boxLet`:
`let _x.2 := box x.1; let _x.3 := Option.some _x.2; return _x.3` (`leafValue_eq`, checked by the
kernel). `leafPlacement`, computed by the kernel from the recorded module, places that body in its
lowered C function `leafLowered`.

In the emitter context of each declaration of the module, the C locals of the module (the
parameters and `let`-bound locals of `leaf`, `mid` and `top`) have pairwise different names:
`localNamesInjective_of_nodup` (EndToEnd/ParameterEntry.lean) proves it from a kernel check of the
local table where `leafCallee` and `midCallee` need it.

`leafCallee` is the `GeneratedCallee` of `leaf` in the checked program `checked`: that
placement, the readiness facts of the function-section certificate, and the compiler facts of the
body (`leafCodeReady`, `leafSelfCallsReady`), each computed by the kernel, and the parameter
origin and parameter facts of `x.1` from one kernel evaluation of
`Closing.calleeParametersCheck`.

`leafReady` certifies the body (`CalleeBodyReady`), for every runtime that includes the
specialized-boxing and constructor layers: a `box`, then a constructor with a field, then a
`return`.

`lake exe certify` proves `leaf`, `mid` and `top` with total correctness in `GeneratedRuntime base
program EndToEnd.dispatcherIds` for every `base` with `GeneratedRuntime.ExcludesOn base` (`mid`
and `top` on the module route, `Tactic.Certify.moduleGeneratedTotal?`, `leaf` on the callee
route, `Tactic.Certify.calleeGeneratedTotal?`); this module stays as the fixture of the tests of the body validator and of `lower_refines` on a module
with calls (`tests/CertiLeanTest/Body/Module.lean`, `ShapedCall.lean`, `Validate.lean`,
`Setters.lean`, `RefCount.lean`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.CallChain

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

/-! ## The body of `leaf` -/

/-- The internalized declaration of `leaf`. -/
abbrev leafDeclaration : Decl .impure :=
  leafFunction.declaration

/-- The internalized `let` of `box x.1`. -/
abbrev boxLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 2
  type := tobj
  value := .box uint8 (uniqFVarId 1)

certilean_certificate value_eq (name := leafValue_eq) (declaration := leafDeclaration)
    (code := boxSomeCode boxLet)

/-- The emitter context inside `leaf`. -/
certilean_certificate directContext (name := leafContext) (declaration := leafDeclaration)

/-- The C names and modes the emitter resolves for `leaf`. -/
certilean_certificate information (name := leafInformation) (declaration := leafDeclaration)

/-- `Direct.requireFunction` resolves the name of `leafDeclaration` in the emitter context `resolved.context runtime` to
`leafInformation`. -/
certilean_certificate requireFunction_eq (name := leafRequireFunction_eq)
    (declaration := leafDeclaration) (information := leafInformation)

/-- `Direct.emitFunctionDefinition` emits `leafFunction.definition` for `leafDeclaration` in the emitter context
`resolved.context runtime`. -/
certilean_certificate definition_eq (name := leafDefinition_eq) (declaration := leafDeclaration)
    (definition := leafFunction.definition)

/-- `ToClight.lowerFunction` lowers `leafFunction.definition` with its string table to `leafLowered`. -/
certilean_certificate lowered_eq (name := leafLowered_eq) (function := leafFunction)
    (lowered := leafLowered)

/-! ## The emitted placement -/

/-- The lowering of `leaf`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (name := leafParameterLowering)
    (definition := leafFunction.definition) (stringTable := leafFunction.stringTable)

/-- The lowering state at `_start` of `leaf`. -/
certilean_certificate startState (name := leafStartState) (lowering := leafParameterLowering)

/-- The Surface-C body the emitter produces for `leaf`. -/
certilean_certificate body (name := leafSurfaceBody) (context := leafContext)
    (code := boxSomeCode boxLet)

/-- The checked Clight lowering of `leaf`'s body at `_start`. -/
certilean_certificate bodyLowering (name := leafBodyLowering) (body := leafSurfaceBody)
    (state := leafStartState)

/-- The emitted placement of `leaf`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := leafPlacement) (model := clightModel checked)
    (definition := leafFunction.definition) (stringTable := leafFunction.stringTable)
    (body := leafSurfaceBody) (code := boxSomeCode boxLet) (context := leafContext)
    (lowered := leafLowered) (lowering := leafParameterLowering) (state := leafStartState)
    (statements := leafBodyLowering) (lowered_eq := leafLowered_eq)

/-! ## The C locals of the module -/

certilean_certificate functionSectionCertificate

/-- `leafDeclaration` is one of the internalized declarations of `resolved`. -/
certilean_certificate declaration_mem (name := leafDeclaration_mem)
    (declaration := leafDeclaration) (function := leafFunction)

/-! ## The generated function of `leaf` -/

/-- `Direct.emitJoinPoints` emits no join points for `boxSomeCode boxLet` in `leafContext`. -/
certilean_certificate emitJoinPoints_eq (name := leafEmitJoinPoints_eq)
    (context := leafContext) (code := boxSomeCode boxLet)

/-- The internalized parameter `x.1 : UInt8` of `leaf`. -/
abbrev leafParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := .num `x 1
  type := uint8
  borrow := false

/-- The parameters of `leafDeclaration` are exactly `leafParameter`. -/
certilean_certificate params_eq (name := leafParams_eq) (declaration := leafDeclaration)
    (parameters := #[leafParameter])

/-! ## The compiler readiness of `leaf` -/

/-- The compiler readiness of `leaf`'s body: the boxed parameter is in scope and fresh, and
`Option.some` fits the runtime limits. -/
theorem leafCodeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams leafDeclaration.params.toList) (boxSomeCode boxLet) := by
  rw [leafParams_eq]
  two_lets_code_ready [someInfo]

/-- `leaf`'s body contains no self call. -/
certilean_certificate selfCallsReady (name := leafSelfCallsReady) (context := leafContext)
    (code := boxSomeCode boxLet)

/-- The lowering identifiers of `leaf`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := leafLoweringIdentifiers)
    (state := leafStartState)

/-! ## The callee -/

/-- `leaf` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
certilean_certificate callee (name := leafCallee) (code := boxSomeCode boxLet)
    (context := leafContext) (declaration := leafDeclaration) (information := leafInformation)
    (lowered := leafLowered) (placement := leafPlacement runtime) (state := leafStartState)
    (joinPoints := leafEmitJoinPoints_eq) (requireFunction_eq := leafRequireFunction_eq)
    (value_eq := leafValue_eq) (definition_eq := leafDefinition_eq)
    (functionSection := functionSectionCertificate) (declaration_mem := leafDeclaration_mem)
    (selfCallsReady := leafSelfCallsReady) (globals := GlobalInfo.empty)
    (globalsCovered := Readiness.ContextCoversGlobals.empty leafContext)
    (ready := leafCodeReady) (loweringIdentifiers := leafLoweringIdentifiers)

/-! ## The certificate of the body -/

/--
**The body of `leaf` is certified.**

For every runtime interface that includes the specialized-boxing and constructor layers, module `P`,
primitive set whose box steps are concrete box steps and whose byte order is little-endian, and map
`functions`, the body of `leaf` is certified for its generated callee `leafCallee runtime`
(`CalleeBodyReady`, stated as `BoxConstructorReady`): the `box` of the `UInt8` parameter, with the
header certificates of the boxing helpers of the LP64 header, then the constructor `Option.some`
with one field, with the header certificate of `lean_ctor_set`, then the `return`. `body_ready`
checks this by one kernel evaluation of `BodyModule.validate` and concludes by
`BodyModule.validate_sound` (`box_constructor_ready`).
-/
theorem leafReady :
    BoxConstructorReady programCertificate checked leafCallee (boxSomeCode boxLet) := by
  box_constructor_ready

end

end CertiLean.EndToEnd.CallChain
