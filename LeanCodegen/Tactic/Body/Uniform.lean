/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Body.Profile

/-!
# The body validator reads the presence of the facts of its profile

The body validator `BodyModule.validate profile module P callee witness code` reads its profile
only through which of the optional facts are present (`Option.isSome` of each field) and the
arities of the partial applications, and its generated callee only through the emitter context
`callee.directContext` and the lowered function `callee.lowered.function`. So it takes the same
value at two profiles over any runtime interfaces, projection identifiers, runtime headers and
primitives that agree on these (`BodyProfile.Agree`) and two callees that agree on these.

* `BodyProfile.Agree p₁ p₂`: the profiles have the same fields present and the same arities of
  partial applications.
* `BodyModule.checkAt_congr`, `BodyModule.validateAt_congr`, `BodyModule.validate_congr`: the
  checks of a body take the same value at agreeing profiles and callees.
* `BodyProfile.agree_everyRuntime`: `BodyProfile.everyRuntime` agrees with itself at every two
  runtime interfaces and projection identifiers, since it has no fact of a layer of the runtime.
* `BodyModule.validate_everyRuntime`: the validator under `BodyProfile.everyRuntime` takes the same
  value at every runtime interface and projection identifiers, so one evaluation at one runtime
  interface certifies the body at all of them (`BodyModule.validate_sound`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

section

variable {program : CheckedProgram} {runtime₁ runtime₂ : Runtime.Interface}
  {projectionIds₁ projectionIds₂ : ProjectionHeaderClight.Identifiers}
  {runtimeHeader₁ runtimeHeader₂ : Program.HeaderBoundary}
  {primitives₁ primitives₂ : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- Two body profiles agree when the same optional facts are present in both and their partial
applications have the same arities: the parts of a profile that the body validator reads. -/
structure BodyProfile.Agree
    (p₁ : BodyProfile program runtime₁ projectionIds₁ runtimeHeader₁ primitives₁)
    (p₂ : BodyProfile program runtime₂ projectionIds₂ runtimeHeader₂ primitives₂) : Prop where
  /-- Both or neither have the literal steps. -/
  literal : p₁.literal.isSome = p₂.literal.isSome
  /-- Both or neither have the box and unbox steps. -/
  boxing : p₁.boxing.isSome = p₂.boxing.isSome
  /-- Both or neither have the little-endian byte order. -/
  littleEndian : p₁.littleEndian.isSome = p₂.littleEndian.isSome
  /-- Both or neither have the header certificate of `lean_box`. -/
  boxHeader : p₁.boxHeader.isSome = p₂.boxHeader.isSome
  /-- Both or neither have the header certificate of `lean_unsigned_to_nat`. -/
  literalHeader : p₁.literalHeader.isSome = p₂.literalHeader.isSome
  /-- Both or neither have the header certificates of the boxing helpers. -/
  scalarBoxHeader : p₁.scalarBoxHeader.isSome = p₂.scalarBoxHeader.isSome
  /-- Both or neither have the header certificate of `lean_ctor_set`. -/
  setterHeader : p₁.setterHeader.isSome = p₂.setterHeader.isSome
  /-- Both or neither have the header certificate of `lean_internal_panic_unreachable`. -/
  unreachableHeader : p₁.unreachableHeader.isSome = p₂.unreachableHeader.isSome
  /-- Both or neither have the specialized-boxing runtime layer. -/
  scalarBoxingLayer : p₁.scalarBoxingLayer.isSome = p₂.scalarBoxingLayer.isSome
  /-- Both or neither have the constructor runtime layer. -/
  constructorLayer : p₁.constructorLayer.isSome = p₂.constructorLayer.isSome
  /-- Both or neither have the projection identifiers of the generated-main inline header. -/
  projectionHeader : p₁.projectionHeader.isSome = p₂.projectionHeader.isSome
  /-- Both or neither have the transparent helpers of the generated-main inline header. -/
  emittedProgram : p₁.emittedProgram.isSome = p₂.emittedProgram.isSome
  /-- Both or neither have the composite environment of the generated-main layout. -/
  composites : p₁.composites.isSome = p₂.composites.isSome
  /-- Both or neither have the modeled extern steps. -/
  externCalls : p₁.externCalls.isSome = p₂.externCalls.isSome
  /-- Both or neither have the decrement and deletion steps. -/
  decrement : p₁.decrement.isSome = p₂.decrement.isSome
  /-- Both or neither have the scalar-setter runtime layer. -/
  setterLayer : p₁.setterLayer.isSome = p₂.setterLayer.isSome
  /-- Both or neither have the routes of the scalar setters. -/
  setters : p₁.setters.isSome = p₂.setters.isSome
  /-- Both or neither have the reference-count layer and the increment header certificate. -/
  counts : p₁.counts.isSome = p₂.counts.isSome
  /-- Both or neither have the closure layer and the partial-application header certificate. -/
  closure : p₁.closure.isSome = p₂.closure.isSome
  /-- The partial applications have the same arities, or neither profile has them. -/
  arity : p₁.partialApplications.map PSigma.fst = p₂.partialApplications.map PSigma.fst

variable {p₁ : BodyProfile program runtime₁ projectionIds₁ runtimeHeader₁ primitives₁}
  {p₂ : BodyProfile program runtime₂ projectionIds₂ runtimeHeader₂ primitives₂}

/-- `BodyProfile.checkValue` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkValue_congr (agree : p₁.Agree p₂) (declaration : LetDecl .impure) :
    p₁.checkValue declaration = p₂.checkValue declaration := by
  simp only [BodyProfile.checkValue, agree.literal, agree.boxing, agree.littleEndian,
    agree.boxHeader, agree.literalHeader, agree.scalarBoxHeader, agree.setterHeader,
    agree.scalarBoxingLayer, agree.constructorLayer, agree.projectionHeader,
    agree.emittedProgram, agree.composites]

/-- `BodyProfile.checkSetters` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkSetters_congr (agree : p₁.Agree p₂) (declaration : LetDecl .impure) :
    p₁.checkSetters declaration = p₂.checkSetters declaration := by
  simp only [BodyProfile.checkSetters, agree.constructorLayer, agree.setterHeader,
    agree.setterLayer, agree.setters, agree.littleEndian]

/-- `BodyProfile.checkScalarConstructor` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkScalarConstructor_congr (agree : p₁.Agree p₂)
    (declaration : LetDecl .impure) :
    p₁.checkScalarConstructor declaration = p₂.checkScalarConstructor declaration := by
  simp only [BodyProfile.checkScalarConstructor, agree.boxHeader, agree.literal]

/-- `BodyProfile.checkValueNode` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkValueNode_congr (agree : p₁.Agree p₂) (declaration : LetDecl .impure) :
    p₁.checkValueNode declaration = p₂.checkValueNode declaration := by
  simp only [BodyProfile.checkValueNode, BodyProfile.checkValue_congr agree,
    BodyProfile.checkScalarConstructor_congr agree]

/-- `CallTarget.checkExtern` takes the same value at agreeing profiles. -/
theorem CallTarget.checkExtern_congr (agree : p₁.Agree p₂)
    (target : CallTarget program functions) (directContext : Direct.Context)
    (P : List (Decl .impure)) (name : Name) (arguments : Array (Arg .impure)) (type : Expr)
    (resultSurfaceType : Surface.CType) (info : Direct.FunctionInfo) (cName : String) :
    target.checkExtern p₁ directContext P name arguments type resultSurfaceType info cName =
      target.checkExtern p₂ directContext P name arguments type resultSurfaceType info cName := by
  simp only [CallTarget.checkExtern,
      EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, agree.externCalls]

variable {callee₁ : GeneratedCallee program runtime₁} {callee₂ : GeneratedCallee program runtime₂}

/-- `BodyModule.checkCall` takes the same value at agreeing profiles and at callees with the
same emitter context and lowered function. -/
theorem BodyModule.checkCall_congr (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    module.checkCall p₁ P callee₁ index declaration next =
      module.checkCall p₂ P callee₂ index declaration next := by
  simp only [BodyModule.checkCall, directContext, function, CallTarget.checkExtern_congr agree]

/-- `checkCases` takes the same value at callees with the same emitter context. -/
theorem checkCases_congr (directContext : callee₁.directContext = callee₂.directContext)
    (discriminant : FVarId) (alternatives : List (Alt .impure)) :
    checkCases callee₁ discriminant alternatives =
      checkCases callee₂ discriminant alternatives := by
  simp only [checkCases, directContext]

/-- `BodyProfile.checkPap` takes the same value at agreeing profiles and at callees with the
same emitter context and lowered function. -/
theorem BodyProfile.checkPap_congr (agree : p₁.Agree p₂)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function)
    (declaration : LetDecl .impure) :
    p₁.checkPap callee₁ declaration = p₂.checkPap callee₂ declaration := by
  have arity := agree.arity
  rcases applications₁ : p₁.partialApplications with _ | ⟨arity₁, steps₁⟩ <;>
    rcases applications₂ : p₂.partialApplications with _ | ⟨arity₂, steps₂⟩ <;>
    rw [applications₁, applications₂] at arity <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at arity
  · simp only [BodyProfile.checkPap, applications₁, applications₂, agree.closure,
      agree.boxHeader, directContext, function]
  · subst arity
    simp only [BodyProfile.checkPap, applications₁, applications₂, agree.closure,
      agree.boxHeader, directContext, function]

/-- `BodyModule.checkGroundRead` takes the same value at callees with the same emitter context
and lowered function. -/
theorem BodyModule.checkGroundRead_congr (module : BodyModule program functions)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function)
    (declaration : LetDecl .impure) :
    module.checkGroundRead callee₁ declaration = module.checkGroundRead callee₂ declaration := by
  simp only [BodyModule.checkGroundRead, directContext, function]

/-- `BodyModule.checkOnceRead` takes the same value at callees with the same emitter context
and lowered function. -/
theorem BodyModule.checkOnceRead_congr (module : BodyModule program functions)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (index : Nat)
    (declaration : LetDecl .impure) :
    module.checkOnceRead callee₁ index declaration =
      module.checkOnceRead callee₂ index declaration := by
  simp only [BodyModule.checkOnceRead, directContext, function]

mutual

/-- **`BodyModule.checkAt` reads only the agreeing parts of its profile and callee.** At
agreeing profiles (`BodyProfile.Agree`) and callees with the same emitter context and lowered
function, the check of every witness and body takes the same value. -/
theorem BodyModule.checkAt_congr (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted : Bool) :
    ∀ (witness : BodyWitness) (code : Code .impure),
      module.checkAt p₁ P callee₁ counted witness code =
        module.checkAt p₂ P callee₂ counted witness code
  | .hole, _ => rfl
  | .leaf, code => by
      cases code <;> simp only [BodyModule.checkAt, agree.unreachableHeader]
  | .value next, code => by
      cases code <;> simp only [BodyModule.checkAt, BodyProfile.checkValueNode_congr agree,
        BodyModule.checkAt_congr agree module P directContext function counted next]
  | .setters next, code => by
      cases code <;> simp only [BodyModule.checkAt, BodyProfile.checkSetters_congr agree,
        BodyModule.checkAt_congr agree module P directContext function counted next]
  | .call index next, code => by
      cases code <;> simp only [BodyModule.checkAt,
        BodyModule.checkCall_congr agree module P directContext function,
        BodyModule.checkAt_congr agree module P directContext function counted next]
  | .rc next, code => by
      cases code <;> simp only [BodyModule.checkAt, agree.counts, agree.decrement,
        BodyModule.checkAt_congr agree module P directContext function counted next]
  | .cases arms, code => by
      cases code <;> simp only [BodyModule.checkAt, checkCases_congr directContext,
        BodyModule.checkArmsAt_congr agree module P directContext function counted arms]
  | .pap next, code => by
      cases code <;> simp only [BodyModule.checkAt,
        BodyProfile.checkPap_congr agree directContext function,
        BodyModule.checkAt_congr agree module P directContext function counted next]
  | .read next, code => by
      cases code <;> simp only [BodyModule.checkAt,
        BodyModule.checkGroundRead_congr module directContext function,
        BodyModule.checkAt_congr agree module P directContext function counted next]
  | .once index next, code => by
      cases code <;> simp only [BodyModule.checkAt,
        BodyModule.checkOnceRead_congr module directContext function,
        BodyModule.checkAt_congr agree module P directContext function counted next]
  termination_by structural witness => witness

/-- `BodyModule.checkArmsAt` takes the same value at agreeing profiles and callees
(`BodyModule.checkAt_congr` on each arm). -/
theorem BodyModule.checkArmsAt_congr (agree : p₁.Agree p₂)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted : Bool) :
    ∀ (arms : List BodyWitness) (alternatives : List (Alt .impure)),
      module.checkArmsAt p₁ P callee₁ counted arms alternatives =
        module.checkArmsAt p₂ P callee₂ counted arms alternatives
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | arm :: arms, alternative :: alternatives => by
      simp only [BodyModule.checkArmsAt,
        BodyModule.checkAt_congr agree module P directContext function counted arm,
        BodyModule.checkArmsAt_congr agree module P directContext function counted arms]
  termination_by structural arms => arms

end

/-- `BodyModule.validateAt` takes the same value at agreeing profiles and at callees with the
same emitter context and lowered function. -/
theorem BodyModule.validateAt_congr (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted : Bool)
    (witness : BodyWitness) (code : Code .impure) :
    module.validateAt p₁ P callee₁ counted witness code =
      module.validateAt p₂ P callee₂ counted witness code := by
  simp only [BodyModule.validateAt,
    BodyModule.checkAt_congr agree module P directContext function counted]

/-- **The body validator reads only the agreeing parts of its profile and callee.** At agreeing
profiles (`BodyProfile.Agree`) and callees with the same emitter context and lowered function,
`BodyModule.validate` takes the same value at every witness and body. -/
theorem BodyModule.validate_congr (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (witness : BodyWitness)
    (code : Code .impure) :
    module.validate p₁ P callee₁ witness code = module.validate p₂ P callee₂ witness code :=
  BodyModule.validateAt_congr agree module P directContext function false witness code

end

/-- `BodyProfile.everyRuntime` agrees with itself at every two runtime interfaces and projection
identifiers: it has no fact of a layer of the runtime or of the projection identifiers. -/
theorem BodyProfile.agree_everyRuntime (program : CheckedProgram)
    (runtime₁ runtime₂ : Runtime.Interface)
    (projectionIds₁ projectionIds₂ : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo) :
    (BodyProfile.everyRuntime program runtime₁ projectionIds₁ globals).Agree
      (BodyProfile.everyRuntime program runtime₂ projectionIds₂ globals) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- **The body validator under `BodyProfile.everyRuntime` is the same at every runtime
interface.** For every two runtime interfaces and projection identifiers, and callees over them
with the same emitter context and lowered function, `BodyModule.validate` under
`BodyProfile.everyRuntime` takes the same value at every witness and body: one evaluation at one
runtime interface certifies the body at all of them (`BodyModule.validate_sound`). -/
theorem BodyModule.validate_everyRuntime {program : CheckedProgram}
    {functions : Name → Option Clight.Function} (module : BodyModule program functions)
    (P : List (Decl .impure)) (globals : GlobalInfo) {runtime₁ runtime₂ : Runtime.Interface}
    (projectionIds₁ projectionIds₂ : ProjectionHeaderClight.Identifiers)
    {callee₁ : GeneratedCallee program runtime₁} {callee₂ : GeneratedCallee program runtime₂}
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (witness : BodyWitness)
    (code : Code .impure) :
    module.validate (BodyProfile.everyRuntime program runtime₁ projectionIds₁ globals) P callee₁
        witness code =
      module.validate (BodyProfile.everyRuntime program runtime₂ projectionIds₂ globals) P
        callee₂ witness code :=
  BodyModule.validate_congr
    (BodyProfile.agree_everyRuntime program runtime₁ runtime₂ projectionIds₁ projectionIds₂ globals)
    module P directContext function witness code

end LeanCodegen.CompCert.V318.Concrete.Runtime
