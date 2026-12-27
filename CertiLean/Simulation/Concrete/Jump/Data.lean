/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Unbox
public import CertiLean.Simulation.Concrete.Jump.Calls

/-!
# Projection and unbox `let`s in bodies with join points

`JoinDataStep program projectionIds declaration` holds of a `let` of an object field
(`projection`: `let y := x.i` at an object-represented result type) or of a scalar unbox
(`unbox`: `let y := unbox x` at a `ScalarUnbox` type, that is `UInt8`, `UInt16` or `UInt32`), at
the projection identifiers of the generated-main inline header, in a program that defines the
transparent helpers of that header (and, for a projection, with its composite environment).

* `JoinDataStep.stepRecursive`: the `stepRecursive` premise of `JoinBodyReady.framedUnder` for
  these `let`s. Given the emitted names of the function, the LP64 literal target of its emitter
  context and the boxing facts of the primitives, each such `let` that keeps the invariant has
  the framed simulation under every join environment, execution continuation, Clight tail and
  lexical root, from that of its continuation (`LocatedRecursiveWith.projectionLet`,
  `LocatedRecursiveWith.unboxLet`).
* `JoinDataStep.shape`: such a `let` is a projection or an unbox.
* `ScalarUnbox.check` and `ScalarUnbox.nonempty_of_check`: the Boolean check of the types of
  `ScalarUnbox` and its soundness.
* `JoinDataStep.check profile` and `JoinDataStep.check_sound`: the Boolean check of these `let`s
  at a validator profile, which the kernel evaluates, and its soundness. The check asks the
  profile for the header identifiers, the emitted program and (for a projection) the composite
  environment, as `BodyProfile.checkValue` does.
* `joinStepCheck profile module P directContext caller` and `joinStepCheck_sound`: the `let`
  check of the join route with call `let`s, `JoinCallStep.check` or `JoinDataStep.check`, and its
  soundness: an accepted `let` is a `JoinCallStep` or a `JoinDataStep`.

Compiler IR → C refinement, for every program, body, primitive set and invariant.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
The projection and unbox `let`s of bodies with join points, at the projection identifiers
`projectionIds` of the generated-main inline header: a `let` of an object field whose result
type is an object type, in a program with the transparent helpers of that header and its
composite environment (`projection`), and a `let` of a scalar unbox at a `ScalarUnbox` type, in a
program with those helpers (`unbox`).
-/
inductive JoinDataStep (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) : LetDecl .impure → Prop where
  | projection {declaration : LetDecl .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true) :
      JoinDataStep program projectionIds declaration
  | unbox {declaration : LetDecl .impure} {valueId : FVarId} {type : Expr}
      {surface : Surface.CType} {destinationClightType : Clight.CType}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (scalar : ScalarUnbox type surface destinationClightType)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = type) :
      JoinDataStep program projectionIds declaration

namespace JoinDataStep

variable {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {root : Option LexicalRoot}

/--
**The step of every projection and unbox `let` in a body with join points**, in the form of the
`stepRecursive` premise of `JoinBodyReady.framedUnder`: given the emitted names of the function
(`functionNames`), the LP64 literal target of the emitter context (`compatibility`) and the
boxing facts of `primitives` (`boxing`), a `let` with `JoinDataStep` whose evaluation keeps
`invariant` has the framed simulation under every join environment, execution continuation,
Clight tail and lexical root, from that of its continuation. A projection is
`LocatedRecursiveWith.projectionLet` and an unbox `LocatedRecursiveWith.unboxLet`, both at the
header identifiers that the step's equation names. Compiler IR → C refinement, for every program, body and
primitive set.
-/
theorem stepRecursive
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (boxing : Runtime.BoxingRefinement primitives) :
    ∀ ⦃declaration : LetDecl .impure⦄, JoinDataStep program projectionIds declaration →
      LetPreserves invariant primitives declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
        ⦃clightTail : List Clight.Statement⦄,
        FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory returnType env next clightTail root →
        FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
          root := by
  intro declaration step preserves env next executionContinuation clightTail nextRecursive
    _ sourceExtends sourceResult
  cases step with
  | projection projectionIds_eq certificate composites_eq valueShape objectType =>
      subst projectionIds_eq
      exact LocatedRecursiveWith.projectionLet certificate composites_eq functionNames
        compatibility valueShape objectType preserves (nextRecursive sourceExtends sourceResult)
  | unbox projectionIds_eq certificate scalar valueShape declarationType =>
      subst projectionIds_eq
      exact LocatedRecursiveWith.unboxLet certificate functionNames boxing scalar valueShape
        declarationType preserves (nextRecursive sourceExtends sourceResult)

/-- A projection or unbox `let` is a projection or an unbox. -/
theorem shape {declaration : LetDecl .impure}
    (step : JoinDataStep program projectionIds declaration) :
    (∃ index objectId, declaration.value = .oproj index objectId) ∨
      ∃ valueId, declaration.value = .unbox valueId := by
  cases step with
  | projection _ _ _ valueShape => exact .inl ⟨_, _, valueShape⟩
  | unbox _ _ _ valueShape => exact .inr ⟨_, valueShape⟩

end JoinDataStep

section Checks

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- The check of the types of `ScalarUnbox`: the constant `UInt8`, `UInt16` or `UInt32`. -/
def ScalarUnbox.check (type : Expr) : Bool :=
  isConstType ``UInt8 type || isConstType ``UInt16 type || isConstType ``UInt32 type

/-- `ScalarUnbox.check` is sound: a type that it accepts is a `ScalarUnbox` type. -/
theorem ScalarUnbox.nonempty_of_check {type : Expr} (checked : ScalarUnbox.check type = true) :
    ∃ surface destinationClightType,
      Nonempty (ScalarUnbox type surface destinationClightType) := by
  simp only [ScalarUnbox.check, Bool.or_eq_true] at checked
  rcases checked with (uint8 | uint16) | uint32
  · rw [eq_of_isConstType uint8]
    exact ⟨_, _, ⟨.narrow .uint8⟩⟩
  · rw [eq_of_isConstType uint16]
    exact ⟨_, _, ⟨.narrow .uint16⟩⟩
  · rw [eq_of_isConstType uint32]
    exact ⟨_, _, ⟨.uint32⟩⟩

/-- The check of a projection or unbox `let` at the profile `profile`: an object field at an
object type, or an unbox at a type of `ScalarUnbox.check`, where the profile has the projection
identifiers of the generated-main inline header and the emitted program, and for a projection its
composite environment. -/
def JoinDataStep.check
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .oproj _ _ =>
      profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
        profile.composites.isSome && Direct.isObjectType declaration.type
  | .unbox _ =>
      profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
        ScalarUnbox.check declaration.type
  | _ => false

/-- `JoinDataStep.check` is sound: a `let` that it accepts is a `JoinDataStep` of the program
and the projection identifiers of the profile. -/
theorem JoinDataStep.check_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure}
    (checked : JoinDataStep.check profile declaration = true) :
    JoinDataStep program projectionIds declaration := by
  unfold JoinDataStep.check at checked
  split at checked
  · rename_i valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩, objectType⟩ :=
      checked
    exact .projection projectionIds_eq certificate composites_eq valueShape objectType
  · rename_i valueShape
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, scalar⟩ := checked
    obtain ⟨_, _, ⟨scalar⟩⟩ := ScalarUnbox.nonempty_of_check scalar
    exact .unbox projectionIds_eq certificate scalar valueShape rfl
  · cases checked

/-- The `let` check of the join route with call `let`s, which the kernel evaluates: a call `let`
(`JoinCallStep.check`) or a projection or unbox `let` (`JoinDataStep.check`). -/
def joinStepCheck
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (declaration : LetDecl .impure) :
    Bool :=
  JoinCallStep.check profile module P directContext caller declaration ||
    JoinDataStep.check profile declaration

/-- `joinStepCheck` is sound: a `let` that it accepts is a `JoinCallStep` at the primitives of
the profile and the function map of the call table, or a `JoinDataStep` at the program and the
projection identifiers of the profile. -/
theorem joinStepCheck_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (checked : joinStepCheck profile module P directContext caller declaration = true) :
    JoinCallStep program primitives directContext caller functions P declaration ∨
      JoinDataStep program projectionIds declaration :=
  ((Bool.or_eq_true _ _).mp checked).imp JoinCallStep.check_sound JoinDataStep.check_sound

end Checks

end CertiLean.CompCert.V318.Concrete.Runtime
