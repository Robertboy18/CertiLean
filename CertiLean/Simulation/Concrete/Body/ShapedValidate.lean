/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.SelfTailCheck
public import CertiLean.Simulation.Concrete.Body.Shaped
public import CertiLean.Simulation.Concrete.Body.Validate

/-!
# The validator of bodies with object `cases`

`BodyModule.validateShaped profile module layer shapes P calls callee witness code` is a Boolean
function, evaluated by the kernel, that checks a body `code` of the generated function `callee`
against a witness `witness` (`ShapedWitness`) and the shape context `shapes`. Its soundness
theorem, `BodyModule.validateShaped_sound`, concludes `ShapedBodyReady`. It is
`BodyModule.validateShapedWith false`; `BodyModule.validateShapedWith true` also takes the self tail
calls of the body under `body` nodes (`BodyProfile.checkSelfTails`), and its soundness theorem,
`BodyModule.validateShapedWith_sound`, concludes `ShapedBodyReadyWith` at `tails = true`.

* `ShapedWitness.body w`: the body passes the body validator `BodyModule.validate` with the
  witness `w`, over the call table without its ground statics, or, at `tails = true`, passes
  `BodyModule.checkAt` with the witness `w` whose holes are self tail calls
  (`BodyProfile.checkSelfTails`);
* `ShapedWitness.objectTag arms`: the body is a `cases` on a local of object type, which the
  emitter lowers to an `if` or a `switch` on `lean_obj_tag`, whose discriminant has a constructor
  shape in `shapes` (`checkObjectCases`), the object-tag layer `layer` is given, and the
  alternatives pass the check against `arms`, one witness per alternative;
* `ShapedWitness.value next`: the body is a `let` whose value passes the value check of the body
  validator (`BodyProfile.checkValue`) and is an erased value, a literal, a constructor, an object
  projection, an unbox or a box whose value has the shape `shapes` claims for the destination
  (`checkLetShape`), and its continuation passes the check against `next`;
* `ShapedWitness.call i next`: the body is a `let` of a call of the target `i` of the call table
  that passes the call check of the body validator (`BodyModule.checkCall`), the shaped calls
  `calls` (`ShapedCalls`) are given, the arguments fit the parameter shapes of the callee and its
  result shape implies the claim for the destination (`checkCallShape`), and its continuation
  passes the check against `next`;
* `ShapedWitness.rc next`: the body is a persistent `inc`, or a persistent `dec` with the
  decrement contract of the profile, and its continuation passes the check against `next`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ObjectShape ConstructorLayout ShapeImplies literalShape ShapeSignature CallsShaped
    callArgumentsFit)

/--
`ShapedWitness` is the witness of a body with object `cases`: `body w` for a body that the body
validator accepts with the witness `w`, `objectTag arms` for an object `cases` with one witness
per alternative, `value next` for a `let` of a value followed by a body with the witness `next`,
`call i next` for a `let` of a call of the target `i` of the call table followed by a body with
the witness `next`, and `rc next` for a persistent `inc` or `dec` followed by a body with the
witness `next`.
-/
inductive ShapedWitness : Type where
  | body (witness : BodyWitness)
  | objectTag (arms : List ShapedWitness)
  | value (next : ShapedWitness)
  | call (index : Nat) (next : ShapedWitness)
  | rc (next : ShapedWitness)

/-- `checkLetShape shapes declaration`: the value of `declaration` is erased, a literal whose
literal shape implies the claim of `shapes` for the destination, a constructor whose destination
`shapes` does not claim or, on as many arguments as the constructor has object fields, claims a
shape that the constructor's layout implies, a box whose destination `shapes` claims a shape that
`live` implies, or an object projection or an unbox whose destination `shapes` does not
claim. -/
def checkLetShape (shapes : ShapeContext) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .erased => true
  | .lit literal => ShapeImplies (literalShape literal) (shapes declaration.fvarId)
  | .ctor info arguments _ =>
      (shapes declaration.fvarId).isNone ||
        (arguments.size == info.size &&
          ShapeImplies (some (.constructor [.ofInfo info])) (shapes declaration.fvarId))
  | .oproj _ _ => (shapes declaration.fvarId).isNone
  | .unbox _ => (shapes declaration.fvarId).isNone
  | .box _ _ => ShapeImplies (some .live) (shapes declaration.fvarId)
  | _ => false

/-- `ShapedCalls P primitives`: a shape signature of the module `P` under which the closed calls
of `P` over `primitives` are shaped (`CallsShaped`). `Heap.closedCall_callsShaped` gives one for a
module checked by `Heap.checkModule`. -/
structure ShapedCalls (P : List (Decl .impure)) (primitives : Runtime.Primitives) where
  /-- The shape signature of `P`. -/
  signature : ShapeSignature
  /-- The closed calls of `P` over `primitives` are shaped under `signature`. -/
  callsShaped :
    CallsShaped P signature
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave)

/-- `checkCallShape calls shapes declaration`: the shaped calls `calls` are given, the value of
`declaration` is a full application whose arguments fit the parameter shapes of the callee under
the signature of `calls` (`callArgumentsFit`), and the result shape of the callee implies the
claim of `shapes` for the destination. -/
def checkCallShape {P : List (Decl .impure)} {primitives : Runtime.Primitives}
    (calls : Option (ShapedCalls P primitives)) (shapes : ShapeContext)
    (declaration : LetDecl .impure) : Bool :=
  match calls, declaration.value with
  | some calls, .fap name arguments =>
      callArgumentsFit P calls.signature shapes name arguments.toList &&
        ShapeImplies (calls.signature.result name) (shapes declaration.fvarId)
  | _, _ => false

/-- `claimsConstructor shapes x`: the shape context claims a constructor shape, a tree shape or a
`treeAt` shape for `x`. -/
def claimsConstructor (shapes : ShapeContext) (localId : FVarId) : Bool :=
  match shapes localId with
  | some (.constructor _) => true
  | some (.tree _ _) => true
  | some (.treeAt _ _) => true
  | _ => false

/-- `claimsConstructor` is sound: if `claimsConstructor shapes localId` holds, then `shapes localId`
implies `some (.constructor layouts)` for some list of constructor layouts `layouts`. -/
theorem claimsConstructor_sound {shapes : ShapeContext} {localId : FVarId}
    (claims : claimsConstructor shapes localId = true) :
    ∃ layouts : List ConstructorLayout,
      ShapeImplies (shapes localId) (some (.constructor layouts)) = true := by
  unfold claimsConstructor at claims
  split at claims
  · rename_i layouts shape
    exact ⟨layouts, by rw [shape]; exact ShapeImplies.refl _⟩
  · rename_i layouts _ shape
    exact ⟨layouts, by rw [shape]; simp [ShapeImplies, ObjectShape.le]⟩
  · rename_i entries _ shape
    refine ⟨entries.map Prod.fst, ?_⟩
    rw [shape]
    simp only [ShapeImplies, ObjectShape.le, List.all_eq_true, decide_eq_true_eq]
    intro entry member
    exact List.mem_map.mpr ⟨entry, member, rfl⟩
  · cases claims

/-- The check of an object `cases` on `discriminant`: the discriminant has an object type in the
emitter's context `directContext`, and `shapes` claims a constructor shape, a tree shape or a
`treeAt` shape for it. -/
def checkObjectCases (directContext : Direct.Context) (shapes : ShapeContext)
    (discriminant : FVarId) : Bool :=
  match directContext.localType discriminant with
  | some type => Direct.isObjectType type && claimsConstructor shapes discriminant
  | none => false

/-- `checkObjectCases` is sound: if it holds, the local `discriminant` has a type `discriminantType`
in `directContext` that is an object type (`Direct.isObjectType`), and `shapes discriminant`
implies `some (.constructor layouts)` for some `layouts`. -/
theorem checkObjectCases_sound {directContext : Direct.Context} {shapes : ShapeContext}
    {discriminant : FVarId}
    (checked : checkObjectCases directContext shapes discriminant = true) :
    ∃ (discriminantType : Expr) (layouts : List ConstructorLayout),
      directContext.localType discriminant = some discriminantType ∧
        Direct.isObjectType discriminantType = true ∧
        ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true := by
  unfold checkObjectCases at checked
  revert checked
  cases lookup : directContext.localType discriminant with
  | none => simp
  | some type =>
      intro checked
      simp only [Bool.and_eq_true] at checked
      obtain ⟨layouts, shape⟩ := claimsConstructor_sound checked.2
      exact ⟨type, layouts, rfl, checked.1, shape⟩

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

mutual

/-- `module.validateShapedWith tails profile layer shapes P calls callee witness code`: the witness
`witness` matches the body `code`, every `body` node passes `BodyModule.validate` over `module`
without its ground statics and once cells or, at `tails = true`, `BodyModule.checkAt` over that
module with holes that pass `BodyProfile.checkSelfTails` (the self tail calls), every
`objectTag` node is an object `cases` that passes `checkObjectCases`, with an object-tag layer,
every `value` node is a `let` that passes `BodyProfile.checkValue` and `checkLetShape`, every
`call` node is a `let` that passes `BodyModule.checkCall` and `checkCallShape` against the
shaped calls `calls`, and every `rc` node is a persistent `inc`, or a persistent `dec` with the
decrement contract of the profile. -/
def BodyModule.validateShapedWith (tails : Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (calls : Option (ShapedCalls P primitives))
    (callee : GeneratedCallee program runtime) : ShapedWitness → Code .impure → Bool
  | .body witness, code =>
      BodyModule.validate profile { module with statics := [], onces := [] } P callee witness
          code ||
        tails &&
          (BodyModule.checkAt profile { module with statics := [], onces := [] } P callee false
              witness code &&
            profile.checkSelfTails callee witness code)
  | .objectTag arms, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          layer.isSome &&
            checkObjectCases callee.directContext shapes discriminant &&
            BodyModule.validateShapedArmsWith tails profile module layer shapes P calls callee
              arms alternatives.toList
      | _ => false
  | .value next, code =>
      match code with
      | .let declaration rest =>
          profile.checkValue declaration && checkLetShape shapes declaration &&
            BodyModule.validateShapedWith tails profile module layer shapes P calls callee next rest
      | _ => false
  | .call index next, code =>
      match code with
      | .let declaration rest =>
          module.checkCall profile P callee index declaration rest &&
            checkCallShape calls shapes declaration &&
            BodyModule.validateShapedWith tails profile module layer shapes P calls callee next rest
      | _ => false
  | .rc next, code =>
      match code with
      | .inc _ _ _ persistent rest =>
          persistent &&
            BodyModule.validateShapedWith tails profile module layer shapes P calls callee next rest
      | .dec _ _ _ persistent _ rest =>
          persistent && profile.decrement.isSome &&
            BodyModule.validateShapedWith tails profile module layer shapes P calls callee next rest
      | _ => false
  termination_by structural witness => witness

/-- `module.validateShapedArmsWith tails profile layer shapes P calls callee arms alternatives`:
one witness of `arms` for each alternative of `alternatives`, in order, and each passes
`BodyModule.validateShapedWith tails`. -/
def BodyModule.validateShapedArmsWith (tails : Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (calls : Option (ShapedCalls P primitives))
    (callee : GeneratedCallee program runtime) :
    List ShapedWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      BodyModule.validateShapedWith tails profile module layer shapes P calls callee arm
          alternative.getCode &&
        BodyModule.validateShapedArmsWith tails profile module layer shapes P calls callee arms
          alternatives
  | _, _ => false
  termination_by structural arms => arms

end

/-- `module.validateShaped profile layer shapes P calls callee witness code`: the validator of
bodies with object `cases` and no self tail call, `BodyModule.validateShapedWith false`. -/
def BodyModule.validateShaped
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (calls : Option (ShapedCalls P primitives))
    (callee : GeneratedCallee program runtime) : ShapedWitness → Code .impure → Bool :=
  module.validateShapedWith false profile layer shapes P calls callee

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
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext}

/-- `checkLetShape` is sound: a `let` whose value passes `BodyProfile.checkValue` and
`checkLetShape`, followed by a certified body, is certified. -/
theorem checkLetShape_sound {tails : Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkValue declaration = true)
    (held : checkLetShape shapes declaration = true)
    (nextReady :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails next) :
    ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
      shapes tails (.let declaration next) := by
  unfold checkLetShape at held
  split at held
  · rename_i valueShape
    simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists]
      at checked
    obtain ⟨⟨⟨⟨⟨boxHeader⟩⟩, _⟩, ⟨⟨literal⟩, _⟩⟩, objectType⟩ := checked
    exact .erased boxHeader literal valueShape objectType nextReady
  · rename_i literal valueShape
    cases literal with
    | nat literal =>
        simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists,
          decide_eq_true_eq] at checked
        obtain ⟨⟨⟨⟨⟨⟨literalHeader⟩⟩, _⟩, ⟨⟨refinement⟩, _⟩⟩, range⟩, objectType⟩ := checked
        exact .natural literalHeader refinement valueShape range objectType held nextReady
    | _ =>
        simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists]
          at checked
        obtain ⟨⟨⟨refinement⟩, _⟩, scalar⟩ := checked
        exact .scalarLiteral refinement valueShape (isScalarLiteral_sound scalar) held nextReady
  · rename_i valueShape
    simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists]
      at checked
    obtain ⟨⟨⟨⟨includes⟩, _⟩, ⟨⟨⟨setterHeader⟩⟩, _⟩⟩, reference⟩ := checked
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at held
    exact .constructor includes setterHeader valueShape
      (fun both => by rw [both] at reference; cases reference) held nextReady
  · rename_i valueShape
    simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists]
      at checked
    obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩, objectType⟩ :=
      checked
    exact .projection projectionIds_eq certificate composites_eq valueShape objectType
      (Option.isNone_iff_eq_none.mp held) nextReady
  · rename_i valueShape
    simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists]
      at checked
    obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨boxing⟩, _⟩⟩, declarationType⟩ :=
      checked
    simp only [Bool.or_eq_true] at declarationType
    have unclaimed := Option.isNone_iff_eq_none.mp held
    rcases declarationType with (uint32 | uint8) | uint16
    · exact .unboxUInt32 projectionIds_eq certificate boxing valueShape
        (eq_of_isConstType uint32) unclaimed nextReady
    · exact .unboxNarrow projectionIds_eq certificate boxing valueShape
        (by rw [eq_of_isConstType uint8]; exact .uint8) unclaimed nextReady
    · exact .unboxNarrow projectionIds_eq certificate boxing valueShape
        (by rw [eq_of_isConstType uint16]; exact .uint16) unclaimed nextReady
  · rename_i valueShape
    simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists]
      at checked
    obtain ⟨⟨⟨⟨⟨includes⟩, _⟩, ⟨⟨scalarBoxHeader⟩, _⟩⟩, ⟨⟨boxing⟩, _⟩⟩, ⟨⟨littleEndian⟩, _⟩⟩ :=
      checked
    exact .box includes (fun type => Classical.choice (scalarBoxHeader type)) boxing littleEndian
      valueShape held nextReady
  · cases held

/-- `checkCallShape` is sound: a `let` of a call that passes `BodyModule.checkCall` and
`checkCallShape`, followed by a certified body, is certified. -/
theorem checkCallShape_sound {tails : Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {calls : Option (ShapedCalls P primitives)}
    {index : Nat} {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkCall profile P callee index declaration next = true)
    (held : checkCallShape calls shapes declaration = true)
    (nextReady :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails next) :
    ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
      shapes tails (.let declaration next) := by
  unfold checkCallShape at held
  split at held
  · rename_i calls name arguments valueShape
    simp only [Bool.and_eq_true] at held
    obtain ⟨fit, shape⟩ := held
    refine BodyModule.checkCall_elim checked ?_ ?_
    · intro call parameterTypes variables resultType
      have value := call.value_eq
      rw [valueShape] at value
      injection value with name_eq arguments_eq
      subst name_eq arguments_eq
      exact .call call (BodyModule.checkCall_isTailCall_eq_false checked) parameterTypes variables
        resultType calls.callsShaped fit shape nextReady
    · intro call parameterTypes variables externCalls resultType
      have value := call.value_eq
      rw [valueShape] at value
      injection value with name_eq arguments_eq
      subst name_eq arguments_eq
      exact .externCall call (BodyModule.checkCall_isTailCall_eq_false checked) parameterTypes
        variables externCalls resultType calls.callsShaped fit shape nextReady
  · cases held

mutual

/-- **The soundness of the validator of bodies with object `cases` and self tail calls.** For
every value of `tails`, profile, call table, object-tag layer, shape context, module `P`, shaped
calls, generated callee `callee` and body `code`, a witness that passes
`BodyModule.validateShapedWith tails` certifies `code` at `tails` (`ShapedBodyReadyWith`): a `body`
node by `BodyModule.validate_sound` or, at `tails = true`, by
`BodyModule.checkAt_sound_selfTails`. -/
theorem BodyModule.validateShapedWith_sound {tails : Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {calls : Option (ShapedCalls P primitives)} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateShapedWith tails profile layer shapes P calls callee witness code = true →
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails code
  | .body witness, code, checked => by
      simp only [BodyModule.validateShapedWith, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with valid | ⟨tails_eq, valid, tailsChecked⟩
      · exact .body (BodyModule.validate_sound (witness := witness) valid)
      · subst tails_eq
        exact .body (BodyModule.checkAt_sound_selfTails valid tailsChecked)
  | .objectTag arms, code, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateShapedWith, Bool.and_eq_true] at checked
          obtain ⟨⟨layerSome, objectChecked⟩, armsChecked⟩ := checked
          obtain ⟨objectLayer, _⟩ := Option.isSome_iff_exists.mp layerSome
          obtain ⟨_, _, lookup, objectType, shape⟩ := checkObjectCases_sound objectChecked
          cases route : caseAlternativesUseSwitch alternatives with
          | false =>
              exact
                .objectTagIf objectLayer lookup objectType shape route
                  (BodyModule.validateShapedArmsWith_sound arms alternatives armsChecked)
          | true =>
              exact
                .objectTagSwitch objectLayer lookup objectType shape route
                  (BodyModule.validateShapedArmsWith_sound arms alternatives armsChecked)
      | _ => simp [BodyModule.validateShapedWith] at checked
  | .value next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateShapedWith, Bool.and_eq_true] at checked
          obtain ⟨⟨valueChecked, shapeChecked⟩, nextChecked⟩ := checked
          exact checkLetShape_sound valueChecked shapeChecked
            (BodyModule.validateShapedWith_sound next rest nextChecked)
      | _ => simp [BodyModule.validateShapedWith] at checked
  | .call index next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateShapedWith, Bool.and_eq_true] at checked
          obtain ⟨⟨callChecked, shapeChecked⟩, nextChecked⟩ := checked
          exact checkCallShape_sound callChecked shapeChecked
            (BodyModule.validateShapedWith_sound next rest nextChecked)
      | _ => simp [BodyModule.validateShapedWith] at checked
  | .rc next, code, checked => by
      cases code with
      | inc objectId count check persistent rest =>
          simp only [BodyModule.validateShapedWith, Bool.and_eq_true] at checked
          obtain ⟨persistent_eq, nextChecked⟩ := checked
          subst persistent_eq
          exact .persistentInc (BodyModule.validateShapedWith_sound next rest nextChecked)
      | dec objectId count check persistent objects rest =>
          simp only [BodyModule.validateShapedWith, Bool.and_eq_true] at checked
          obtain ⟨⟨persistent_eq, decrement⟩, nextChecked⟩ := checked
          subst persistent_eq
          obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
          exact .persistentDec decrementRefinement
            (BodyModule.validateShapedWith_sound next rest nextChecked)
      | _ => simp [BodyModule.validateShapedWith] at checked
  termination_by structural witness => witness

/-- `BodyModule.validateShapedArmsWith` is sound: alternatives that pass the check against the
witnesses `arms` have bodies certified at `tails`. -/
theorem BodyModule.validateShapedArmsWith_sound {tails : Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {calls : Option (ShapedCalls P primitives)} :
    ∀ (arms : List ShapedWitness) (alternatives : List (Alt .impure)),
      module.validateShapedArmsWith tails profile layer shapes P calls callee arms alternatives =
          true →
      ∀ alternative ∈ alternatives,
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails alternative.getCode
  | [], [], _ => fun _ member => nomatch member
  | [], _ :: _, checked => by simp [BodyModule.validateShapedArmsWith] at checked
  | _ :: _, [], checked => by simp [BodyModule.validateShapedArmsWith] at checked
  | arm :: arms, first :: alternatives, checked => by
      simp only [BodyModule.validateShapedArmsWith, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact BodyModule.validateShapedWith_sound arm alternative.getCode checked.1
      · exact BodyModule.validateShapedArmsWith_sound arms alternatives checked.2 alternative
          member
  termination_by structural arms => arms

end

/-- **The soundness of the validator of bodies with object `cases`.** For every profile, call
table, object-tag layer, shape context, module `P`, shaped calls, generated callee `callee` and
body `code`, a witness that passes `BodyModule.validateShaped` certifies `code`
(`ShapedBodyReady`): `BodyModule.validateShapedWith_sound` at `tails = false`. -/
theorem BodyModule.validateShaped_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {calls : Option (ShapedCalls P primitives)} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateShaped profile layer shapes P calls callee witness code = true →
      ShapedBodyReady certified program runtime projectionIds P primitives functions callee shapes
        code :=
  BodyModule.validateShapedWith_sound

end

end CertiLean.CompCert.V318.Concrete.Runtime
