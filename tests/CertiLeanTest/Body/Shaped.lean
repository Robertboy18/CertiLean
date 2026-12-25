/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ShapedClosed
import CertiLean.Simulation.Concrete.Body.ShapedValidate
import CertiLean.EndToEnd.Body.Search
import CertiLean.EndToEnd.Body.Profile
import CertiLeanExamples.GetOr0.Source

/-!
# Tests of the validator of bodies with object `cases`

`getOr0` (`CertiLeanExamples.GetOr0.Source`) takes a borrowed `Option UInt32` and cases on it; Lean's C
emitter lowers the `cases` to `if (lean_obj_tag(v_o_1_) == 0)`. With the shape context
`getOr0Shapes`, which claims the `Option` constructor shape for the parameter, one kernel
evaluation of `BodyModule.validateShaped` certifies the body (`ShapedBodyReady`) for the profile
`BodyProfile.header` and the object-tag layer `ObjectTagLayer.header` of every LP64
program checked against the replacement runtime header (`headerProgram`), over the data runtime
layers over `EndToEnd.dispatcherBase` (`headerRuntime`), and for every generated callee with
the emitter context of the recorded `getOr0` (`getOr0.certified.input.directContext`).

The body `letsThenCode`, the same `cases` after an erased `let`, a `let` of the natural literal
`7`, a `let` of the `UInt8` literal `3` and a `let` of `Option.some` of the parameter, is
certified in the same way: the `let`s preserve the shape invariant. Under `someClaimedShapes`,
which also claims the `Option` shape for the destination of the `Option.some` `let`, it is
certified too: the constructor gets as many arguments as it has object fields, and the layout of
`Option.some` implies the claim; a claim of the `Option.none` layout alone is rejected.

The profile is cumulative: `boxedCode`, `getOr0`'s body with `_x.11 := box _x.2` after the
literal of the `none` arm, has a `box` and an `oproj` and is certified in the same way
(`boxedGetOr0Ready`); without the header certificates of the specialized boxing helpers, the
validator rejects it.

The body `byteCode`, `getOr0`'s body whose `some` arm also unboxes the projected field at `UInt8`
before the `UInt32` unbox, is certified in the same way (`byteGetOr0Ready`, through
`ShapedBodyReadyWith.unboxNarrow`).

The body `switchCode`, `getOr0`'s two arms followed by a default arm, has three alternatives,
so the emitter lowers its `cases` to `switch (lean_obj_tag(o))` instead of an `if`
(`caseAlternativesUseSwitch` is `true`); it is certified in the same way (`switchGetOr0Ready`,
through `ShapedBodyReadyWith.objectTagSwitch`).

Rejections: the validator computes `false` without the shape claim, without the object-tag
layer, for a `body` witness at the object `cases` (`CalleeBodyReady` has no object `cases`), for
a witness with a missing arm, for a witness with its arms swapped (the `some` arm's witness at
the `none` arm), and for a projection `let` that rebinds the claimed parameter.

The claim: with the module `[callee.declaration]` and the empty call table, `getOr0Ready` closes
in the model of the closed calls of the declaration (`ShapedBodyReady.shapedCallRefines`), so
the call of every generated callee with the recorded context and body of `getOr0` refines its
source runs from `Option`-shaped arguments (`getOr0CallRefines`, compiler IR → C refinement).
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (ShapeContext ObjectShape ConstructorLayout)
open CertiLean.EndToEnd.GetOr0

namespace CertiLeanTest.Body.Shaped

/-- The shape context of `getOr0`: its parameter is a `none` or a `some` constructor value. -/
def getOr0Shapes : ShapeContext := fun localId =>
  if localId == parameter.fvarId then
    some (.constructor [.ofInfo noneInfo, .ofInfo someInfo])
  else none

/-- The witness of the body of `getOr0`: an object `cases` whose `none` arm is a literal `let`
and whose `some` arm is a projection and an unbox. -/
def getOr0Witness : ShapedWitness :=
  .objectTag [.body (.value .leaf), .body (.value (.value .leaf))]

/-- `getOr0`'s body after an erased `let` and a `let` of the natural literal `7`, both of object
type, a `let` of the `UInt8` literal `3` and a `let` of `Option.some` of the parameter, whose
destinations `getOr0Shapes` does not claim. -/
abbrev letsThenCode : Code .impure :=
  .let { fvarId := uniqFVarId 7, binderName := .num `_x 7, type := EndToEnd.tobj,
          value := .erased }
    (.let { fvarId := uniqFVarId 8, binderName := .num `_x 8, type := EndToEnd.tobj,
            value := .lit (.nat 7) }
      (.let { fvarId := uniqFVarId 9, binderName := .num `_x 9, type := EndToEnd.uint8,
              value := .lit (.uint8 3) }
        (.let { fvarId := uniqFVarId 10, binderName := .num `_x 10, type := EndToEnd.tobj,
                value := .ctor someInfo #[.fvar parameter.fvarId] }
          code)))

/-- `getOr0Shapes`, with the `Option` constructor shape also claimed for `_x.10`, the destination
of the `Option.some` `let` of `letsThenCode`. -/
def someClaimedShapes : ShapeContext := fun localId =>
  if localId == uniqFVarId 10 then
    some (.constructor [.ofInfo noneInfo, .ofInfo someInfo])
  else getOr0Shapes localId

/-- `getOr0Shapes`, with the shape of `Option.none` alone claimed for `_x.10`. -/
def noneClaimedShapes : ShapeContext := fun localId =>
  if localId == uniqFVarId 10 then
    some (.constructor [.ofInfo noneInfo])
  else getOr0Shapes localId

/-- `getOr0`'s body after `o.1 := oproj[0] o.1`, which rebinds the parameter that `getOr0Shapes`
claims. -/
abbrev rebindThenCode : Code .impure :=
  .let { fvarId := parameter.fvarId, binderName := .num `o 1, type := EndToEnd.tobj,
         value := .oproj 0 parameter.fvarId }
    code

/-- `getOr0`'s body with `_x.11 := box _x.2` after the literal `_x.2 := 0` of the `none` arm: a
body with a `box` (in the `none` arm) and an `oproj` (in the `some` arm). -/
abbrev boxedCode : Code .impure :=
  .cases (.mk `tobj EndToEnd.uint32 parameter.fvarId #[
    .ctorAlt noneInfo
      (.let { fvarId := uniqFVarId 2, binderName := .num `_x 2, type := EndToEnd.uint32,
              value := .lit (.uint32 0) }
        (.let { fvarId := uniqFVarId 11, binderName := .num `_x 11, type := EndToEnd.tobj,
                value := .box EndToEnd.uint32 (uniqFVarId 2) }
          (.return (uniqFVarId 2)))),
    .ctorAlt someInfo
      (.let { fvarId := uniqFVarId 3, binderName := .num `val 3, type := EndToEnd.tobj,
              value := .oproj 0 parameter.fvarId }
        (.let { fvarId := uniqFVarId 4, binderName := .num `_x 4, type := EndToEnd.uint32,
                value := .unbox (uniqFVarId 3) }
          (.return (uniqFVarId 4))))])

/-- `getOr0`'s body with `_x.12 : UInt8 := unbox val.3` before the `UInt32` unbox of the `some`
arm: a body with an unbox at `UInt8`. -/
abbrev byteCode : Code .impure :=
  .cases (.mk `tobj EndToEnd.uint32 parameter.fvarId #[
    .ctorAlt noneInfo
      (.let { fvarId := uniqFVarId 2, binderName := .num `_x 2, type := EndToEnd.uint32,
              value := .lit (.uint32 0) }
        (.return (uniqFVarId 2))),
    .ctorAlt someInfo
      (.let { fvarId := uniqFVarId 3, binderName := .num `val 3, type := EndToEnd.tobj,
              value := .oproj 0 parameter.fvarId }
        (.let { fvarId := uniqFVarId 12, binderName := .num `_x 12, type := EndToEnd.uint8,
                value := .unbox (uniqFVarId 3) }
          (.let { fvarId := uniqFVarId 4, binderName := .num `_x 4, type := EndToEnd.uint32,
                  value := .unbox (uniqFVarId 3) }
            (.return (uniqFVarId 4)))))])

/-- `getOr0`'s body with a third alternative, a default arm returning the literal `1`, after the
`none` and `some` arms: a `cases` with three alternatives, which the emitter lowers to
`switch (lean_obj_tag(o))`. -/
abbrev switchCode : Code .impure :=
  .cases (.mk `tobj EndToEnd.uint32 parameter.fvarId #[
    .ctorAlt noneInfo
      (.let { fvarId := uniqFVarId 2, binderName := .num `_x 2, type := EndToEnd.uint32,
              value := .lit (.uint32 0) }
        (.return (uniqFVarId 2))),
    .ctorAlt someInfo
      (.let { fvarId := uniqFVarId 3, binderName := .num `val 3, type := EndToEnd.tobj,
              value := .oproj 0 parameter.fvarId }
        (.let { fvarId := uniqFVarId 4, binderName := .num `_x 4, type := EndToEnd.uint32,
                value := .unbox (uniqFVarId 3) }
          (.return (uniqFVarId 4)))),
    .default
      (.let { fvarId := uniqFVarId 5, binderName := .num `_x 5, type := EndToEnd.uint32,
              value := .lit (.uint32 1) }
        (.return (uniqFVarId 5)))])

/-- The `cases` of `switchCode` takes the emitter's `switch` route. -/
example : SemanticBridge.caseAlternativesUseSwitch (match switchCode with
    | .cases (.mk _ _ _ alternatives) => alternatives.toList
    | _ => []) = true := rfl

/-- The witness of `switchCode`: an object `cases` whose arms are one, two and one `let`s. -/
def switchWitness : ShapedWitness :=
  .objectTag [.body (.value .leaf), .body (.value (.value .leaf)), .body (.value .leaf)]

/-- The witness of `boxedCode`: an object `cases` whose arms are two `let`s each. -/
def boxedWitness : ShapedWitness :=
  .objectTag [.body (.value (.value .leaf)), .body (.value (.value .leaf))]

/-- The witness of `byteCode`: an object `cases` whose arms are one and three `let`s. -/
def byteWitness : ShapedWitness :=
  .objectTag [.body (.value .leaf), .body (.value (.value (.value .leaf)))]

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {header : Program.HeaderBoundary} {main : Clight.Ident}

/-- The LP64 program of `certified` checked against the replacement runtime header. -/
abbrev headerProgram
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
        .ok header) : CheckedProgram :=
  certified.lp64_headerCheckedProgram imports headerBuilt

/-- The data runtime layers over `EndToEnd.dispatcherBase` at the generated-main projection
identifiers, the runtime of `BodyProfile.header`. -/
abbrev headerRuntime (program : CheckedProgram) : Concrete.Runtime.Interface :=
  DataRuntime EndToEnd.dispatcherBase program
    Program.GeneratedMainInlineHeader.identifiers.projection

/-- The object-tag layer of the replacement runtime header over `headerRuntime`. -/
abbrev headerLayer
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
        .ok header) :
    ObjectTagLayer (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt)) :=
  ObjectTagLayer.header certified imports headerBuilt
    (DataRuntimeIncludes.dataRuntime _ _ _).isScalar

variable
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context header main}
  {imports : List String}
  {headerBuilt :
    GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header}
  {globals : GlobalInfo} {P : List (Decl .impure)} {functions : Name → Option Clight.Function}

/-- **The body of `getOr0` is certified on the states of its shape invariant.** For every
LP64 program checked against the replacement runtime header, over the data runtime layers over
`EndToEnd.dispatcherBase`, with the top-half primitives, and for every generated callee with the
emitter context of the recorded `getOr0`, one kernel evaluation of the validator gives
`ShapedBodyReady` of `getOr0`'s body under `getOr0Shapes`. -/
theorem getOr0Ready
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    ShapedBodyReady certified (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee getOr0Shapes code := by
  apply BodyModule.validateShaped_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    (module := ({} : BodyModule (headerProgram certified imports headerBuilt) functions))
    (layer := some (headerLayer certified imports headerBuilt)) (calls := none) getOr0Witness
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- **`getOr0`'s body after four `let`s is certified on the states of its shape invariant.** As
`getOr0Ready`, for the body `letsThenCode`, whose erased, small-natural, `UInt8` literal and
`Option.some` `let`s precede the object `cases`. -/
theorem letsThenGetOr0Ready
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    ShapedBodyReady certified (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee getOr0Shapes
      letsThenCode := by
  apply BodyModule.validateShaped_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    (module := ({} : BodyModule (headerProgram certified imports headerBuilt) functions))
    (layer := some (headerLayer certified imports headerBuilt)) (calls := none)
    (.value (.value (.value (.value getOr0Witness))))
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- **A claimed constructor destination.** As `letsThenGetOr0Ready`, under `someClaimedShapes`:
the `Option.some` `let` gets one argument, the number of object fields of `Option.some`, so its
result has the layout of `Option.some`, which the claim of the `Option` shape allows. -/
theorem letsThenGetOr0ClaimedReady
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    ShapedBodyReady certified (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee someClaimedShapes
      letsThenCode := by
  apply BodyModule.validateShaped_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    (module := ({} : BodyModule (headerProgram certified imports headerBuilt) functions))
    (layer := some (headerLayer certified imports headerBuilt)) (calls := none)
    (.value (.value (.value (.value getOr0Witness))))
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- Under `noneClaimedShapes`, the shape check rejects the `Option.some` `let`: the layout of
`Option.some` does not imply the claim of the `Option.none` layout. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) noneClaimedShapes P none callee
      (.value (.value (.value (.value getOr0Witness)))) letsThenCode = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- A projection `let` into the parameter, whose constructor shape `getOr0Shapes` claims, is
rejected by the shape check (`checkLetShape`): the projected field need not have that shape. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) getOr0Shapes P none callee
      (.value getOr0Witness) rebindThenCode = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- The value check of the same `let` passes: the rejection above is the shape check's. -/
example :
    BodyProfile.checkValue
      (BodyProfile.header certified imports headerBuilt globals)
      { fvarId := parameter.fvarId, binderName := .num `o 1, type := EndToEnd.tobj,
        value := .oproj 0 parameter.fvarId } = true := by
  validate_rfl

/-- Without the shape claim for the parameter, the validator rejects the witness. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) (fun _ => none) P none callee
      getOr0Witness code = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- Without the object-tag layer, the validator rejects the witness. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions) none
      getOr0Shapes P none callee getOr0Witness code = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- The body validator has no object `cases`: a `body` witness at the `cases` of `getOr0` is
rejected. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) getOr0Shapes P none callee
      (.body (.cases [.value .leaf, .value (.value .leaf)])) code = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- A witness with one arm for the two alternatives is rejected. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) getOr0Shapes P none callee
      (.objectTag [.body (.value .leaf)]) code = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- A witness with the arms swapped, the projection arm's witness at the literal arm of `none`
and the literal arm's at the `some` arm, is rejected. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) getOr0Shapes P none callee
      (.objectTag [.body (.value (.value .leaf)), .body (.value .leaf)]) code = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- **The call of the recorded `getOr0` refines in the model of its closed calls (claim level
1).** For every LP64 program checked against the replacement runtime header, over the data runtime
layers over `EndToEnd.dispatcherBase`, and every generated callee with the emitter context and the
body of the recorded `getOr0` whose base context is the resolved context of `certified`, every run
of the body from arguments with the shapes of `getOr0Shapes`, in the model of the closed calls of
`[callee.declaration]` over the top-half primitives, is refined by the call of the lowered
function: `getOr0Ready` for that module and the empty call table, closed by
`ShapedBodyReady.shapedCallRefines`. -/
theorem getOr0CallRefines
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext)
    (code_eq : callee.code = code)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary) :
    ShapedCallRefines (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims getOr0Shapes
      callee.lowered.function callee.declaration callee.code := by
  have ready := getOr0Ready (certified := certified) (P := [callee.declaration])
    (globals := GlobalInfo.ofDecls [callee.declaration]) (functions := fun _ => none) context_eq
  rw [← code_eq] at ready
  exact ShapedBodyReady.shapedCallRefines (certified := certified) callee rfl baseContext_eq ready

/-- **A body with a `box` and an `oproj` is certified under one profile.** As `getOr0Ready`, for
`boxedCode`: `BodyProfile.header` has the facts of the `box` (the header certificates of the
specialized boxing helpers) and of the `oproj` (the generated-main projection helpers). -/
theorem boxedGetOr0Ready
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    ShapedBodyReady certified (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee getOr0Shapes boxedCode := by
  apply BodyModule.validateShaped_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    (module := ({} : BodyModule (headerProgram certified imports headerBuilt) functions))
    (layer := some (headerLayer certified imports headerBuilt)) (calls := none) boxedWitness
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- Without the header certificates of the specialized boxing helpers, the validator rejects
the `box` of `boxedCode`. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped
      { BodyProfile.header certified imports headerBuilt globals with scalarBoxHeader := none }
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) getOr0Shapes P none callee
      boxedWitness boxedCode = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- **An unbox at `UInt8` is certified on the states of the shape invariant.** As `getOr0Ready`,
for the body `byteCode`: the validator's soundness gives `ShapedBodyReady` through its
constructor `unboxNarrow` at the `UInt8` unbox. -/
theorem byteGetOr0Ready
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    ShapedBodyReady certified (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee getOr0Shapes byteCode := by
  apply BodyModule.validateShaped_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    (module := ({} : BodyModule (headerProgram certified imports headerBuilt) functions))
    (layer := some (headerLayer certified imports headerBuilt)) (calls := none) byteWitness
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- **A three-arm object `cases` emitted as a `switch` is certified on the states of its shape
invariant.** As `getOr0Ready`, for the body `switchCode`, whose `cases` takes the `switch`
route: the validator's soundness gives `ShapedBodyReady` through its constructor
`objectTagSwitch`. -/
theorem switchGetOr0Ready
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    ShapedBodyReady certified (headerProgram certified imports headerBuilt)
      (headerRuntime (headerProgram certified imports headerBuilt))
      Program.GeneratedMainInlineHeader.identifiers.projection P
      (Source.Model.prims.withPartialApply globals) functions callee getOr0Shapes
      switchCode := by
  apply BodyModule.validateShaped_sound
    (profile := BodyProfile.header certified imports headerBuilt globals)
    (module := ({} : BodyModule (headerProgram certified imports headerBuilt) functions))
    (layer := some (headerLayer certified imports headerBuilt)) (calls := none) switchWitness
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

/-- The switch witness with its last arm missing is rejected. -/
example
    {callee :
      GeneratedCallee (headerProgram certified imports headerBuilt)
        (headerRuntime (headerProgram certified imports headerBuilt))}
    (context_eq : callee.directContext = getOr0.certified.input.directContext) :
    BodyModule.validateShaped (BodyProfile.header certified imports headerBuilt globals)
      ({} : BodyModule (headerProgram certified imports headerBuilt) functions)
      (some (headerLayer certified imports headerBuilt)) getOr0Shapes P none callee
      getOr0Witness switchCode = false := by
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  validate_rfl

end

end CertiLeanTest.Body.Shaped
