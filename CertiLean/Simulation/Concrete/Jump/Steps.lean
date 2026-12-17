/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Warm
import CertiLean.Simulation.Concrete.Jump.Nested

/-!
# Box and constructor `let`s in bodies with join points

`JoinLetStep declaration` holds of a `let` of a `box` and of a `let` of a constructor with at
least one field (`JoinLetStep.check`, sound by `JoinLetStep.check_sound`).
`JoinLetStep.stepRecursive` is the `stepRecursive` premise of
`JoinBodyReady.framedUnder` at `letStep := JoinLetStep`: at a runtime that includes the
specialized-boxing layer and the constructor layer, with the scalar box headers and the object
setter header of the program, each such `let` has the framed simulation under every source join
environment that extends the join environment, at every execution continuation and Clight tail,
from that of its continuation (`FramedLocatedRecursiveUnder.boxLet`,
`FramedLocatedRecursiveUnder.constructorLet`). `JoinedCallee.callReturn_of_stepHeadCheck` is the
call, from one caller frame of one caller world, of a callee whose body after a head
`JoinBodyReady.check` accepts with these steps and those of an extra check whose `let`s have the
framed simulation at the roots that extend that world, at such a runtime, in a memory that keeps
the blocks the head keeps; `JoinedCallee.callRun_of_stepCheck` is its form from every caller
frame (`ClightCallRun`), with the identity head.

Claim level (1), for every program and body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A value that lowers to `lean_box(index)` is `◾` or a constructor. -/
theorem _root_.CertiLean.EmitC.Clight1.BoxedScalarValue.erased_or_ctor {index : Nat}
    {value : LetValue .impure} (valueShape : Clight1.BoxedScalarValue index value) :
    value = .erased ∨ ∃ info arguments, value = .ctor info arguments := by
  cases valueShape with
  | erased => exact .inl rfl
  | constructor => exact .inr ⟨_, _, rfl⟩

/--
The `let`s of bodies with join points whose steps need the boxing and constructor layers of the
runtime: a `box` of a local, a constructor with at least one field, and a value that lowers to
`lean_box(index)` for an index below `2 ^ 31` (`◾`, or a constructor with no runtime field) with
an object-represented destination.
-/
inductive JoinLetStep : LetDecl .impure → Prop where
  | box {declaration : LetDecl .impure} {sourceType : Expr} {valueId : FVarId}
      (valueShape : declaration.value = .box sourceType valueId) :
      JoinLetStep declaration
  | constructor {declaration : LetDecl .impure} {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) :
      JoinLetStep declaration
  | boxedScalar {declaration : LetDecl .impure} {index : Nat}
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true) :
      JoinLetStep declaration

namespace JoinLetStep

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {functionDeclaration : Decl .impure}
  {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {root : Option LexicalRoot}

/--
**The step of every box and constructor `let` in a body with join points**, in the form of the
`stepRecursive` premise of `JoinBodyReady.framedUnder`: at a runtime that includes the
specialized-boxing layer (`boxIncludes`) and the constructor layer (`constructorIncludes`), a
`let` with `JoinLetStep` whose evaluation keeps `invariant` has the framed simulation under every
join environment, execution continuation and Clight tail, from that of its continuation. A `box`
is `FramedLocatedRecursiveUnder.boxLet`, a constructor `FramedLocatedRecursiveUnder.constructorLet`.
Claim level (1), for every program and body.
-/
theorem stepRecursive
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    ∀ ⦃declaration : LetDecl .impure⦄, JoinLetStep declaration →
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
  cases step with
  | box valueShape =>
      exact FramedLocatedRecursiveUnder.boxLet (certified := certified) boxIncludes
        scalarBoxHeader checkedProgramInput functionNames boxingRefinement littleEndian
        valueShape preserves nextRecursive
  | constructor valueShape reference =>
      exact FramedLocatedRecursiveUnder.constructorLet (certified := certified)
        (functionDeclaration := functionDeclaration) constructorIncludes checkedProgramInput
        directContext_eq functionNames setterHeader valueShape reference preserves nextRecursive
  | boxedScalar valueShape fit objectType =>
      exact FramedLocatedRecursiveUnder.boxedScalarLet environment boxHeader literalRefinement
        valueShape fit objectType preserves nextRecursive

/-- The Boolean check of `JoinLetStep`, which the kernel evaluates: a `box`, a constructor with
a field, or a constructor with no runtime field and an index below `2 ^ 31` or `◾`, at an
object type. -/
def check (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .box _ _ => true
  | .ctor info _ =>
      if info.size = 0 && info.usize = 0 && info.ssize = 0 then
        decide (info.cidx < 2 ^ 31) && Direct.isObjectType declaration.type
      else true
  | .erased => Direct.isObjectType declaration.type
  | _ => false

/-- Soundness of `JoinLetStep.check`. -/
theorem check_sound {declaration : LetDecl .impure} (checked : check declaration = true) :
    JoinLetStep declaration := by
  unfold check at checked
  split at checked
  · next valueShape => exact .box valueShape
  · next info _ valueShape =>
      by_cases empty : (info.size = 0 && info.usize = 0 && info.ssize = 0) = true
      · rw [if_pos empty] at checked
        simp only [Bool.and_eq_true, decide_eq_true_eq] at checked empty
        exact .boxedScalar (by rw [valueShape]; exact .constructor ⟨empty.1.1, empty.1.2, empty.2⟩)
          checked.1 checked.2
      · exact .constructor valueShape empty
  · next valueShape =>
      exact .boxedScalar (Clight1.BoxedScalarValue.of_erased valueShape) (by decide) checked
  · exact absurd checked Bool.false_ne_true

end JoinLetStep

/--
**The call of a callee whose checked body after a head declares join points and has box and
constructor `let`s and the `let`s of an extra check, from one caller frame of one caller world.**
`JoinedCallee.returning_of_headCheckAt` at the `let` check
`JoinLetStep.check declaration || extraCheck declaration` of the body `joins.foldr .jp next`
(the join declarations `joins` before the body `next` after the head), at a
runtime that includes the specialized-boxing layer and the constructor layer, with the scalar box
headers and the object setter header of the program (each `let` that `JoinLetStep.check` accepts
is simulated by `JoinLetStep.stepRecursive`, each that `extraCheck` accepts satisfies
`extraStep`, which `extraRecursive` simulates at the roots that extend the caller world, at the
blocks `kept` and the caller's memory), rebased onto the caller's frame
(`ClightSemantics.Steps.callReturn`), in a memory that keeps the `kept` blocks. The framed
simulations are at the root anchored at the parameters that are not void (the parameters of the C
definition), and the argument values are related to the entries of `arguments` at those parameters
(`nonvoidEntries`).
Claim level (1), for every program and body.
-/
theorem JoinedCallee.callReturn_of_stepHeadCheck
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} {joins : List (FunDecl .impure)} {next : Code .impure}
    (callee : JoinedCallee program runtime)
    (sectionCertificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    (member :
      EmittedFunctionSectionMember resolved runtimeBoundary callee.declaration callee.placement)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {extraCheck : LetDecl .impure → Bool} {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ ⦃declaration : LetDecl .impure⦄, extraStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation kept memory callee.declaration.type env next clightTail
            (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩) →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation kept memory callee.declaration.type env
            (.let declaration next) clightTail
            (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩))
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        (fun declaration => JoinLetStep.check declaration || extraCheck declaration) []
        (joins.foldr .jp next) = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (head :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          FramedLocatedRecursiveOn (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation kept
            memory callee.declaration.type (joins.foldl JoinEnv.insert JoinEnv.empty)
            (.returned result bodyState) next
            clightTail (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩) →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩)
            (some fun _ => True) program runtime primitives projectionIds callee.directContext
            callee.lowered .stop .stop entryLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨kept, memory, callee.declaration.type⟩)
              (ResultRelation program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code clightTail (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal callee.lowered.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks kept finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation
        (Source.Model.leave state bodyState) finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result callee.declaration.type := by
  obtain ⟨resultValue, finalMemory, finalAllocation, _, steps, extension, frame, finalRelation,
      valueRelated, resultTyped⟩ :=
    callee.returning_of_headCheckAt sectionCertificate member notBoxed
      argumentsEnvironment header literalHeader compatibility literalEnvironment literalRefinement
      (letStep := fun declaration => JoinLetStep declaration ∨ extraStep declaration)
      (fun declaration accepted =>
        (Bool.or_eq_true _ _).mp accepted |>.imp JoinLetStep.check_sound
          (extraSound declaration))
      (by
        intro entryLocals rootAllocation extension declaration step preserves
        exact step.elim
          (fun step =>
            JoinLetStep.stepRecursive (certified := certified)
              (functionDeclaration := functionDeclaration) (targetLocals := entryLocals)
              (rootAllocation := rootAllocation) (reserved := kept)
              (rootMemory := memory) boxIncludes constructorIncludes scalarBoxHeader
              setterHeader checkedProgramInput directContext_eq functionNames boxingRefinement
              littleEndian argumentsEnvironment header literalRefinement step preserves)
          (fun step => extraRecursive entryLocals rootAllocation extension step preserves))
      checked head bound typed execution relation reservedValid related casted
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, valueRelated, resultTyped⟩

/--
**The call of a callee whose checked body declares join points and has box and constructor
`let`s and the `let`s of an extra check, from every caller frame.**
`JoinedCallee.callReturn_of_stepHeadCheck` at every caller world, with no join declaration before
the head, the body after the head `callee.code`, `kept := reserved` and the identity head, where
`extraRecursive` simulates the `let`s of the extra check at every root anchored at the parameters
that are not void: the `ClightCallRun` of `callee.lowered.function` from the entries of `arguments`
at those parameters (`nonvoidEntries`), which `ClightCallRun.allArguments` turns into the one from
`arguments` that `BodiesRefine` asks of each declaration of a module. Claim level (1), for every
program and body.
-/
theorem JoinedCallee.callRun_of_stepCheck
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    (sectionCertificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    (member :
      EmittedFunctionSectionMember resolved runtimeBoundary callee.declaration callee.placement)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {extraCheck : LetDecl .impure → Bool} {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        ⦃declaration : LetDecl .impure⦄, extraStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation reserved rootMemory callee.declaration.type env next clightTail
            (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩) →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation reserved rootMemory callee.declaration.type env
            (.let declaration next) clightTail
            (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩))
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        (fun declaration => JoinLetStep.check declaration || extraCheck declaration) []
        callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  fun reserved _ memory argumentValues caller callerLocals callerTemps continuation
      temporary relation reservedValid related casted =>
    callee.callReturn_of_stepHeadCheck sectionCertificate member notBoxed
      argumentsEnvironment header literalHeader compatibility literalEnvironment literalRefinement
      boxIncludes constructorIncludes scalarBoxHeader setterHeader checkedProgramInput
      directContext_eq functionNames boxingRefinement littleEndian extraSound
      (fun entryLocals rootAllocation _ =>
        extraRecursive entryLocals rootAllocation reserved memory)
      (joins := []) checked (fun _ _ _ _ framed => framed) bound typed execution relation
      reservedValid related casted caller callerLocals callerTemps continuation temporary

end CertiLean.CompCert.V318.Concrete.Runtime
