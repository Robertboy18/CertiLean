/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.Shaped
public import CertiLean.Simulation.Concrete.Body.StoreFree

/-!
# The checks of scalar literal and extern call `let`s between field reads

A body that reads the scalar and `size_t` fields of its objects computes on the words it reads:
it binds scalar literals and calls the externs of the header rows on them (`let _x.2 := 6;
let u := UInt32.shiftLeft _x.1 _x.2`). `ScalarShapedReady` certifies such `let`s before a
certified rest by its constructors `scalarLiteral`, `naturalLiteral` and `externCall`. This module
gives their Boolean checks, evaluated by the kernel, and the soundness of each.

* `BodyProfile.checkScalarLiteralLet`: the value of the `let` is a scalar literal, the profile
  has the concrete literal relation, the shape context asks of the destination no more than the
  literal's shape, and the claim context claims nothing for it.
  `BodyProfile.checkScalarLiteralLet_sound` concludes `ScalarShapedReady` by `scalarLiteral`.
* `BodyProfile.checkNaturalLiteralLet`: the value of the `let` is a natural literal below
  `2 ^ 32` at an object type, the profile has the literal runtime header and the concrete literal
  relation, and the contexts ask of the destination as for a scalar literal.
  `BodyProfile.checkNaturalLiteralLet_sound` concludes `ScalarShapedReady` by `naturalLiteral`.
* `BodyModule.checkExternLet`: the value of the `let` is a full application of an extern with a
  header row (`Source.rowOf?`) that the emitter calls as a standard extern, the contexts claim
  nothing for the destination, and the `let` passes `BodyModule.checkCall` in the call table of
  the module. `BodyModule.checkExternLet_sound` concludes `ScalarShapedReady` by `externCall`
  when the closed calls of the module refine over that call table from and to `ScalarHeapReady`
  (`CallsRefineAt`): the run of the call is that refinement, and the call keeps the field
  invariant because a step of an extern with a header row keeps the source state
  (`Source.Model.Prim.state_eq_of_mem_rowNames`).

The results hold for every program, runtime, primitives, module, call table, shape context, claim
context and generated callee.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext ShapeImplies literalShape)

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {members : Name → Option Clight.Function}

/-- `profile.checkScalarLiteralLet shapes claims declaration`: the value of `declaration` is a
scalar literal (`isScalarLiteral`), `profile` has the concrete literal relation, the shape of the
literal implies the shape that `shapes` asks of the destination (`ShapeImplies`), and `claims`
claims nothing for it. -/
def BodyProfile.checkScalarLiteralLet
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (shapes : ShapeContext) (claims : ClaimContext) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .lit literal =>
      profile.literal.isSome && isScalarLiteral literal &&
        ShapeImplies (literalShape literal) (shapes declaration.fvarId) &&
        (claims declaration.fvarId).isEmpty
  | _ => false

/- The check holds of the literal `6 : UInt32` bound to a local without shape or claim, at every
profile with the literal relation. -/
example {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    (literal : profile.literal.isSome = true) (fvarId : FVarId) (binderName : Name)
    (type : Expr) :
    profile.checkScalarLiteralLet (fun _ => none) (fun _ => [])
      { fvarId, binderName, type, value := .lit (.uint32 6) } = true := by
  simp [BodyProfile.checkScalarLiteralLet, literal, isScalarLiteral, ShapeImplies]

/-- `profile.checkNaturalLiteralLet shapes claims declaration`: the value of `declaration` is a
natural literal below `2 ^ 32` at an object type, `profile` has the literal runtime header and the
concrete literal relation, the shape of the literal implies the shape that `shapes` asks of the
destination (`ShapeImplies`), and `claims` claims nothing for it. -/
def BodyProfile.checkNaturalLiteralLet
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (shapes : ShapeContext) (claims : ClaimContext) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .lit (.nat literal) =>
      profile.literalHeader.isSome && profile.literal.isSome && decide (literal < UInt32.size) &&
        Direct.isObjectType declaration.type &&
        ShapeImplies (literalShape (.nat literal)) (shapes declaration.fvarId) &&
        (claims declaration.fvarId).isEmpty
  | _ => false

/- The check holds of the literal `0` bound to a local of the type `tobj` without shape or claim,
at every profile with the literal header and the literal relation. -/
example {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    (header : profile.literalHeader.isSome = true) (literal : profile.literal.isSome = true)
    (fvarId : FVarId) (binderName : Name) :
    profile.checkNaturalLiteralLet (fun _ => none) (fun _ => [])
      { fvarId, binderName, type := Correspondence.SupportedType.tobject.expr,
        value := .lit (.nat 0) } = true := by
  have tobject := Correspondence.SupportedType.ofExpr?_eq_some_iff.mpr
    (rfl : Correspondence.SupportedType.tobject.expr = _)
  simp [BodyProfile.checkNaturalLiteralLet, header, literal, ShapeImplies, UInt32.size,
    Direct.isObjectType, tobject]

/-- `module.checkExternLet profile P callee index shapes claims declaration next`: the value of
`declaration` is a full application `f x₁ … xₙ` of an extern `f` with a header row
(`Source.rowOf?`) that the emitter's function table calls as a standard extern, `shapes` and
`claims` claim nothing for the destination, and the `let` before `next` passes
`BodyModule.checkCall` in the call table `members` of `module` at the module `P`. -/
def BodyModule.checkExternLet
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program members) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (index : Nat) (shapes : ShapeContext)
    (claims : ClaimContext) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name _ =>
      (match Direct.requireFunction callee.directContext name with
        | .ok info => (info.callMode matches .standardExtern _)
        | .error _ => false) &&
        (Source.rowOf? name).isSome &&
        (shapes declaration.fvarId).isNone && (claims declaration.fvarId).isEmpty &&
        module.checkCall profile P callee index declaration next
  | _ => false

end

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions members : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext} {claims : ClaimContext}

/-- **The soundness of the check of a scalar literal `let`.** A `let` that passes
`BodyProfile.checkScalarLiteralLet`, followed by a body `next` certified by `ScalarShapedReady`
(`nextReady`), is certified by `ScalarShapedReadyWith.scalarLiteral`, for every profile, shape
context, claim context and call table. -/
theorem BodyProfile.checkScalarLiteralLet_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    (checked : profile.checkScalarLiteralLet shapes claims declaration = true)
    (nextReady :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted next) :
    ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
      shapes claims counted (.let declaration next) := by
  unfold BodyProfile.checkScalarLiteralLet at checked
  split at checked
  · rename_i literal valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff] at checked
    obtain ⟨⟨⟨⟨⟨refinement⟩, _⟩, scalar⟩, shape⟩, noClaims⟩ := checked
    exact .scalarLiteral refinement valueShape (isScalarLiteral_sound scalar) shape noClaims
      nextReady
  · cases checked

/-- **The soundness of the check of a natural literal `let`.** A `let` that passes
`BodyProfile.checkNaturalLiteralLet`, followed by a body `next` certified by `ScalarShapedReady`
(`nextReady`), is certified by `ScalarShapedReadyWith.naturalLiteral`, for every profile, shape
context, claim context and call table. -/
theorem BodyProfile.checkNaturalLiteralLet_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    (checked : profile.checkNaturalLiteralLet shapes claims declaration = true)
    (nextReady :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted next) :
    ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
      shapes claims counted (.let declaration next) := by
  unfold BodyProfile.checkNaturalLiteralLet at checked
  split at checked
  · rename_i literal valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq,
      List.isEmpty_iff] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨literalHeader⟩⟩, _⟩, ⟨⟨refinement⟩, _⟩⟩, range⟩, objectType⟩, shape⟩,
      noClaims⟩ := checked
    exact .naturalLiteral literalHeader refinement valueShape range objectType shape noClaims
      nextReady
  · cases checked

/-- **The soundness of the check of an extern call `let`.** Let the typed closed calls of the
module `P` over `primitives` refine over the call table `members` from and to `ScalarHeapReady`
(`refines`, `CallsRefineAt`; `Header.closedCallsRefineAt_externLinks` gives it over the links of
the header rows). A `let` that passes `BodyModule.checkExternLet` for a module of `members`,
followed by a body `next` certified by `ScalarShapedReady` (`nextReady`), is certified by
`ScalarShapedReadyWith.externCall`: its premise `runs` is `refines` at the function of the call, and
its premise `kept` holds because the closed call of an extern is a step of the source model
(`checkExtern` rules out a declaration of `P` with its name), which keeps the source state for an
extern with a header row (`Source.Model.Prim.state_eq_of_mem_rowNames`). For every profile, call
table, shape context, claim context and call table of the body. -/
theorem BodyModule.checkExternLet_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program members} {index : Nat}
    (refines :
      CallsRefineAt ScalarHeapReady program runtime projectionIds P members
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked :
      module.checkExternLet profile P callee index shapes claims declaration next = true)
    (nextReady :
      ScalarShapedReady certified program runtime projectionIds P primitives functions callee
        shapes claims next) :
    ScalarShapedReady certified program runtime projectionIds P primitives functions callee
      shapes claims (.let declaration next) := by
  unfold BodyModule.checkExternLet at checked
  split at checked
  · rename_i name arguments valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none,
      List.isEmpty_iff] at checked
    obtain ⟨⟨⟨⟨mode, ⟨row, rowOf⟩⟩, unclaimed⟩, noClaims⟩, called⟩ := checked
    refine BodyModule.checkCall_elim called (fun call _ _ _ => ?_)
      (fun call parameterTypes variables externCalls resultType => ?_)
    · have same : call.name = name :=
        (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
      rw [← same, call.infoRequired] at mode
      simp [call.callMode] at mode
    · have same : call.name = name :=
        (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
      subst same
      refine .externCall call (BodyModule.checkCall_isTailCall_eq_false called) parameterTypes
        variables externCalls resultType unclaimed noClaims
        (fun values state finalState result _ typed =>
          (refines call.name values state finalState result typed call.function
            call.functionLookup).imp id fun run _ => run)
        (fun values state finalState result _ closed holds => ?_) nextReady
      rcases Source.closedCall_cases closed with primitive | ⟨d, member, named, -⟩
      · rw [(externCalls _ _ _ _ primitive).state_eq_of_mem_rowNames (Source.rowOf?_mem rowOf)]
        exact holds
      · rw [CallResultType.checkExtern, Bool.and_eq_true] at resultType
        have undeclared := List.all_eq_true.mp resultType.1 d member
        simp [named] at undeclared
  · cases checked

end

end CertiLean.CompCert.V318.Concrete.Runtime
