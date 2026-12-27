/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Profile

/-!
# The body validator reads the presence of the facts of its profile

The body validator `BodyModule.validate profile module P callee witness code` reads its profile
only through which of the optional facts are present (`Option.isSome` of each field), the
arities of the partial applications and the callees of the `Array` table, and its generated
callee only through the emitter context
`callee.directContext` and the lowered function `callee.lowered.function`. So it takes the same
value at two profiles over any runtime interfaces, projection identifiers, runtime headers and
primitives that agree on these (`BodyProfile.Agree`) and two callees that agree on these.

* `BodyProfile.Agree p₁ p₂`: the profiles have the same fields present, the same arities of
  partial applications and the same callees of the `Array` table.
* `BodyModule.checkAt_congr`, `BodyModule.validateAt_congr`, `BodyModule.validate_congr`: the
  checks of a body take the same value at agreeing profiles and callees.
* `BodyProfile.agree_everyRuntime`: `BodyProfile.everyRuntime` agrees with itself at every two
  runtime interfaces and projection identifiers, since it has no fact of a layer of the runtime.
* `BodyModule.validate_everyRuntime`: the validator under `BodyProfile.everyRuntime` takes the same
  value at every runtime interface and projection identifiers, so one evaluation at one runtime
  interface certifies the body at all of them (`BodyModule.validate_sound`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

section

variable {program : CheckedProgram} {runtime₁ runtime₂ : Runtime.Interface}
  {projectionIds₁ projectionIds₂ : ProjectionHeaderClight.Identifiers}
  {runtimeHeader₁ runtimeHeader₂ : Program.HeaderBoundary}
  {primitives₁ primitives₂ : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- Two body profiles agree when the same optional facts are present in both, their partial
applications have the same arities and they have the same callees of the `Array` table: the parts
of a profile that the body validator reads. -/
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
  /-- Both or neither have the release facts of the checked decrement. -/
  release : p₁.release.isSome = p₂.release.isSome
  /-- The profiles also agree on the guard with an external release helper. -/
  mixedDec : p₁.mixedDec.isSome = p₂.mixedDec.isSome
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
  /-- The callees of the `Array` table are the same, or neither profile has them. -/
  arrayCallees : p₁.arrayCallees = p₂.arrayCallees
  /-- The calls of the table of the exported `Nat` runtime functions are looked up in the same
  listing, or neither profile has them. -/
  natCalls : p₁.natCalls = p₂.natCalls
  /-- The modules of the result types of the calls are the same, or neither profile has them. -/
  rowResults : p₁.rowResults.map PSigma.fst = p₂.rowResults.map PSigma.fst
  /-- Both or neither have the exclusivity certificate of the header. -/
  exclusive : p₁.exclusive.isSome = p₂.exclusive.isSome
  /-- Both or neither have the header certificate of `lean_ctor_set_tag`. -/
  setTagHeader : p₁.setTagHeader.isSome = p₂.setTagHeader.isSome
  /-- Both or neither have the header certificate of `lean_dec`. -/
  decrementHeader : p₁.decrementHeader.isSome = p₂.decrementHeader.isSome
  /-- The calls of the exact quotients are looked up in the same listing, or neither profile has
  them. -/
  exactCalls : p₁.exactCalls = p₂.exactCalls
  /-- The exact data of the presented primitive target agree. -/
  presentedPrimitive : p₁.presentedPrimitive.map (·.data) = p₂.presentedPrimitive.map (·.data)
  /-- The runtime tables whose calls a body may have and the listing of their C names are the same,
  or neither profile has them. -/
  tableCalls : p₁.tableCalls = p₂.tableCalls

variable {p₁ : BodyProfile program runtime₁ projectionIds₁ runtimeHeader₁ primitives₁}
  {p₂ : BodyProfile program runtime₂ projectionIds₂ runtimeHeader₂ primitives₂}

/-- `BodyProfile.checkValue` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkValue_congr (agree : p₁.Agree p₂) (declaration : LetDecl .impure) :
    p₁.checkValue declaration = p₂.checkValue declaration := by
  simp only [BodyProfile.checkValue, agree.literal, agree.boxing, agree.littleEndian,
    agree.boxHeader, agree.literalHeader, agree.scalarBoxHeader, agree.setterHeader,
    agree.scalarBoxingLayer, agree.constructorLayer, agree.projectionHeader,
    agree.emittedProgram, agree.composites]

/-- `BodyProfile.checkIsShared` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkIsShared_congr (agree : p₁.Agree p₂) (declaration : LetDecl .impure) :
    p₁.checkIsShared declaration = p₂.checkIsShared declaration := by
  simp only [BodyProfile.checkIsShared, agree.exclusive]

/-- `BodyProfile.checkObjectSet` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkObjectSet_congr (agree : p₁.Agree p₂) :
    p₁.checkObjectSet = p₂.checkObjectSet := by
  simp only [BodyProfile.checkObjectSet, agree.constructorLayer, agree.setterHeader]

/-- `BodyProfile.checkSetTag` takes the same value at agreeing profiles. -/
theorem BodyProfile.checkSetTag_congr (agree : p₁.Agree p₂) :
    p₁.checkSetTag = p₂.checkSetTag := by
  simp only [BodyProfile.checkSetTag, agree.setterLayer, agree.setTagHeader]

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

variable {callee₁ : JoinedCallee program runtime₁} {callee₂ : JoinedCallee program runtime₂}

/-- `BodyModule.checkCall` takes the same value at agreeing profiles and at callees with the
same emitter context and lowered function. -/
theorem BodyModule.checkCall_congr (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    module.checkCall p₁ P callee₁ index declaration next =
      module.checkCall p₂ P callee₂ index declaration next := by
  simp only [BodyModule.checkCall, BodyModule.checkCallAt, BodyModule.checkCallUsing, directContext, function,
    CallTarget.checkExtern_congr agree]

/-- `BodyModule.checkMemberCall` takes the same value at callees with the same emitter context and
lowered function. -/
theorem BodyModule.checkMemberCall_congr (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    module.checkMemberCall P callee₁ index declaration next =
      module.checkMemberCall P callee₂ index declaration next := by
  simp only [BodyModule.checkMemberCall, directContext, function]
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

/-- `BodyModule.checkStaticRead` takes the same value at callees with the same emitter context
and lowered function. -/
theorem BodyModule.checkStaticRead_congr (module : BodyModule program functions)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function)
    (declaration : LetDecl .impure) :
    module.checkStaticRead callee₁ declaration = module.checkStaticRead callee₂ declaration := by
  simp only [BodyModule.checkStaticRead, BodyModule.checkScalarGroundRead,
    module.checkGroundRead_congr directContext function, directContext, function]

/-- `BodyModule.checkOnceRead` takes the same value at callees with the same emitter context
and lowered function. -/
theorem BodyModule.checkOnceRead_congr (module : BodyModule program functions)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (index : Nat)
    (declaration : LetDecl .impure) :
    module.checkOnceRead callee₁ index declaration =
      module.checkOnceRead callee₂ index declaration := by
  simp only [BodyModule.checkOnceRead, directContext, function]

/-- `ArrayCallees.checkCall` takes the same value at callees with the same emitter context and
lowered function. -/
theorem ArrayCallees.checkCall_congr (callees : ArrayCallees program)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    callees.checkCall callee₁ P declaration next =
      callees.checkCall callee₂ P declaration next := by
  simp only [ArrayCallees.checkCall, checkExternCall, directContext, function]

/-- `NatCallOp.checkCall` takes the same value at callees with the same emitter context and
lowered function. -/
theorem _root_.CertiLean.Source.Model.NatCallOp.checkCall_congr (listing : Listing program)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    Source.Model.NatCallOp.checkCall listing callee₁ P declaration next =
      Source.Model.NatCallOp.checkCall listing callee₂ P declaration next := by
  simp only [Source.Model.NatCallOp.checkCall, checkExternCall, directContext, function]

/-- `ExactOp.checkCall` takes the same value at callees with the same emitter context and lowered
function. -/
theorem _root_.CertiLean.Source.Model.ExactOp.checkCall_congr (listing : Listing program)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    Source.Model.ExactOp.checkCall listing callee₁ P declaration next =
      Source.Model.ExactOp.checkCall listing callee₂ P declaration next := by
  simp only [Source.Model.ExactOp.checkCall, checkExternCall, directContext, function]

/-- The exact primitive target check reads the emitter context and lowered function. -/
theorem PresentedPrimitiveTargetData.checkCall_congr (data : PresentedPrimitiveTargetData)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    data.checkCall callee₁ P declaration next = data.checkCall callee₂ P declaration next := by
  simp only [PresentedPrimitiveTargetData.checkCall, checkExternCall, directContext, function]

/-- `ByteArrayOp.checkCall` takes the same value at callees with the same emitter context and
lowered function. -/
theorem _root_.CertiLean.Source.Model.ByteArrayOp.checkCall_congr (listing : Listing program)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    Source.Model.ByteArrayOp.checkCall listing callee₁ P declaration next =
      Source.Model.ByteArrayOp.checkCall listing callee₂ P declaration next := by
  simp only [Source.Model.ByteArrayOp.checkCall, Source.Model.RuntimeTable.checkCall, Source.Model.CallFamily.checkCall,
    checkExternCall, directContext, function]

/-- Runtime table validation depends on the callee only through the emitter context
and the lowered function. -/
theorem checkFamilyCall_congr
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function)
    (selected : Option (List Source.Model.CallFamily × Listing program)) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    checkFamilyCall selected callee₁ P declaration next =
      checkFamilyCall selected callee₂ P declaration next := by
  simp only [checkFamilyCall, Source.Model.CallFamily.checkCall, checkExternCall,
    directContext, function]

/-- `checkRuntimeCall` depends on the callee only through the emitter context and the lowered
function. -/
theorem checkRuntimeCall_congr
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function)
    (selected : Option (List Source.Model.RuntimeTable × Listing program))
    (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    checkRuntimeCall selected callee₁ P declaration next =
      checkRuntimeCall selected callee₂ P declaration next :=
  checkFamilyCall_congr directContext function _ P declaration next

/-- `BodyProfile.checkArrayCall` takes the same value at agreeing profiles and at callees with
the same emitter context and lowered function. -/
theorem BodyProfile.checkArrayCall_congr (agree : p₁.Agree p₂)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) :
    p₁.checkArrayCall callee₁ P declaration next =
      p₂.checkArrayCall callee₂ P declaration next := by
  unfold BodyProfile.checkArrayCall
  simp only [agree.arrayCallees, agree.externCalls, agree.natCalls, agree.exactCalls,
    agree.tableCalls,
    Source.Model.NatCallOp.checkCall_congr _ directContext function P declaration next,
    Source.Model.ExactOp.checkCall_congr _ directContext function P declaration next,
    checkFamilyCall_congr directContext function _ P declaration next]
  cases p₂.arrayCallees with
  | none => rfl
  | some callees =>
      exact congrArg (fun array => p₂.externCalls.isSome && (array || _ || _ || _))
        (ArrayCallees.checkCall_congr callees directContext function P declaration next)

/-- The mode-aware primitive extension reads only the exact target data and emitter context. -/
theorem BodyProfile.checkArrayCallWithPresented_congr (agree : p₁.Agree p₂)
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted drops : Bool)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) :
    p₁.checkArrayCallWithPresented counted drops callee₁ P declaration next =
      p₂.checkArrayCallWithPresented counted drops callee₂ P declaration next := by
  unfold BodyProfile.checkArrayCallWithPresented
  rw [BodyProfile.checkArrayCall_congr agree directContext function P declaration next,
    agree.presentedPrimitive]
  cases p₂.presentedPrimitive.map (·.data) <;>
    simp only [PresentedPrimitiveTargetData.checkCall_congr _ directContext function P declaration next]

/-- `BodyModule.checkRowCall` takes the same value at agreeing profiles and at callees with the
same emitter context and lowered function. -/
theorem BodyModule.checkRowCall_congr (agree : p₁.Agree p₂)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    module.checkRowCall p₁ P callee₁ index declaration next =
      module.checkRowCall p₂ P callee₂ index declaration next := by
  have rows := agree.rowResults
  rcases results₁ : p₁.rowResults with _ | ⟨Q₁, steps₁⟩ <;>
    rcases results₂ : p₂.rowResults with _ | ⟨Q₂, steps₂⟩ <;>
    rw [results₁, results₂] at rows <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at rows
  · simp only [BodyModule.checkRowCall, results₁, results₂]
  · subst rows
    unfold BodyModule.checkRowCall
    rw [results₁, results₂]
    generalize declaration.value = value
    cases value <;>
      simp only [directContext, BodyModule.checkCall_congr agree module Q₁ directContext function]

mutual

/-- **`BodyModule.checkBody` reads only the agreeing parts of its profile and callee.** At
agreeing profiles (`BodyProfile.Agree`) and callees with the same emitter context and lowered
function, the check of every witness and body takes the same value; with closure applications
(`applies`), when also both or neither profile have the header certificates of `lean_apply_n`. -/
theorem BodyModule.checkBody_congr (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted drops applies : Bool)
    (applications : applies = true → p₁.applications.isSome = p₂.applications.isSome) :
    ∀ (witness : BodyWitness) (code : Code .impure),
      module.checkBody p₁ P callee₁ counted drops applies witness code =
        module.checkBody p₂ P callee₂ counted drops applies witness code
  | .hole, _ => rfl
  | .leaf, code => by
      cases code <;> simp only [BodyModule.checkBody, agree.unreachableHeader]
  | .value next, code => by
      cases code <;> simp only [BodyModule.checkBody, BodyProfile.checkValueNode_congr agree,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .setters next, code => by
      cases code <;> simp only [BodyModule.checkBody, BodyProfile.checkSetters_congr agree,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .call index next, code => by
      cases code <;> simp only [BodyModule.checkBody,
        BodyModule.checkCall_congr agree module P directContext function,
        BodyModule.checkMemberCall_congr module P directContext function,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .rc next, code => by
      cases code <;> simp only [BodyModule.checkBody, agree.counts, agree.decrement,
        agree.release, agree.mixedDec, agree.decrementHeader,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .cases arms, code => by
      cases code <;> simp only [BodyModule.checkBody, checkCases_congr directContext,
        BodyModule.checkArms_congr agree module P directContext function counted drops
          applies applications arms]
  | .pap next, code => by
      cases code <;> simp only [BodyModule.checkBody,
        BodyProfile.checkPap_congr agree directContext function,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .read next, code => by
      cases code <;> simp only [BodyModule.checkBody,
        BodyModule.checkStaticRead_congr module directContext function,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .once index next, code => by
      cases code <;> simp only [BodyModule.checkBody,
        BodyModule.checkOnceRead_congr module directContext function,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .arrayCall next, code => by
      cases code <;> simp only [BodyModule.checkBody,
        BodyProfile.checkArrayCallWithPresented_congr agree directContext function,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .rowCall index next, code => by
      cases code <;> simp only [BodyModule.checkBody,
        BodyModule.checkRowCall_congr agree module P directContext function,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .isShared next, code => by
      cases code <;> simp only [BodyModule.checkBody, BodyProfile.checkIsShared_congr agree,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .objectSet next, code => by
      cases code <;> simp only [BodyModule.checkBody, BodyProfile.checkObjectSet_congr agree,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .setTag next, code => by
      cases code <;> simp only [BodyModule.checkBody, BodyProfile.checkSetTag_congr agree,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications next]
  | .apply next, code => by
      cases applies with
      | false => cases code <;> simp only [BodyModule.checkBody, Bool.false_and]
      | true =>
        cases code <;> simp only [BodyModule.checkBody, applications rfl, agree.boxHeader,
          directContext,
          BodyModule.checkBody_congr agree module P directContext function counted drops
            true applications next]
  termination_by structural witness => witness

/-- `BodyModule.checkArms` takes the same value at agreeing profiles and callees
(`BodyModule.checkBody_congr` on each arm). -/
theorem BodyModule.checkArms_congr (agree : p₁.Agree p₂)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted drops applies : Bool)
    (applications : applies = true → p₁.applications.isSome = p₂.applications.isSome) :
    ∀ (arms : List BodyWitness) (alternatives : List (Alt .impure)),
      module.checkArms p₁ P callee₁ counted drops applies arms alternatives =
        module.checkArms p₂ P callee₂ counted drops applies arms alternatives
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | arm :: arms, alternative :: alternatives => by
      simp only [BodyModule.checkArms,
        BodyModule.checkBody_congr agree module P directContext function counted drops
          applies applications arm,
        BodyModule.checkArms_congr agree module P directContext function counted drops
          applies applications arms]
  termination_by structural arms => arms

end

/-- `BodyModule.checkAtWith` takes the same value at agreeing profiles and callees
(`BodyModule.checkBody_congr` without closure applications). -/
theorem BodyModule.checkAtWith_congr (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted drops : Bool)
    (witness : BodyWitness) (code : Code .impure) :
    module.checkAtWith p₁ P callee₁ counted drops witness code =
      module.checkAtWith p₂ P callee₂ counted drops witness code :=
  BodyModule.checkBody_congr agree module P directContext function counted drops false nofun witness
    code

/-- **`BodyModule.checkAt` reads only the agreeing parts of its profile and callee**
(`BodyModule.checkAtWith_congr` at no checked decrement). -/
theorem BodyModule.checkAt_congr
    {callee₁ : GeneratedCallee program runtime₁} {callee₂ : GeneratedCallee program runtime₂}
    (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted : Bool)
    (witness : BodyWitness) (code : Code .impure) :
    module.checkAt p₁ P callee₁ counted witness code =
      module.checkAt p₂ P callee₂ counted witness code :=
  BodyModule.checkAtWith_congr agree module P directContext function counted false witness code

/-- `BodyModule.validateAt` takes the same value at agreeing profiles and at callees with the
same emitter context and lowered function. -/
theorem BodyModule.validateAt_congr
    {callee₁ : GeneratedCallee program runtime₁} {callee₂ : GeneratedCallee program runtime₂}
    (agree : p₁.Agree p₂) (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : callee₁.directContext = callee₂.directContext)
    (function : callee₁.lowered.function = callee₂.lowered.function) (counted : Bool)
    (witness : BodyWitness) (code : Code .impure) :
    module.validateAt p₁ P callee₁ counted witness code =
      module.validateAt p₂ P callee₂ counted witness code := by
  simp only [BodyModule.validateAt, BodyModule.validateAtWith,
    BodyModule.checkAtWith_congr agree module P directContext function counted false]

/-- **The body validator reads only the agreeing parts of its profile and callee.** At agreeing
profiles (`BodyProfile.Agree`) and callees with the same emitter context and lowered function,
`BodyModule.validate` takes the same value at every witness and body. -/
theorem BodyModule.validate_congr
    {callee₁ : GeneratedCallee program runtime₁} {callee₂ : GeneratedCallee program runtime₂}
    (agree : p₁.Agree p₂) (module : BodyModule program functions)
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
  by constructor <;> rfl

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

end CertiLean.CompCert.V318.Concrete.Runtime
