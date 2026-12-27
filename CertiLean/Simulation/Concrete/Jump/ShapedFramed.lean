/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.ObjTagSlice
public import CertiLean.Simulation.Concrete.Jump.Ready
public import CertiLean.Simulation.Concrete.Jump.Shaped

/-!
# Bodies with join points on the heap-shape invariant

* `JoinBodyReady.shapedFramed`: a body that `JoinBodyReady.checkWith` accepts with the tests of
  the heap-shape invariant `HeapInvariant shapes` (join parameters without a claimed shape, lets
  that `letShapedWith` accepts, object `cases` on `constructorShaped` locals) has the framed
  simulation of `JoinBodyReady.framedUnder` at that invariant, for every program and body. The
  `example` after it gives its premises at runtime `IsScalarRuntimeLayer.extend base` and every
  call relation (lets without calls), with the object `cases` step from
  `ObjectCasesPremised.of_objectTag`.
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
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace JoinBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {functionDeclaration : Decl .impure} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {root : Option LexicalRoot} {leaf : Code .impure → Prop}
  {letStep : LetDecl .impure → Prop}

/--
**The framed simulation of every body with join points that the heap-shape check accepts.** A body
`code` that `JoinBodyReady.checkWith` accepts at the heap-shape tests of `shapes` and the empty join
list has the framed simulation of `framedUnder` on the source states with `HeapInvariant shapes`,
under the join bodies of the empty join environment, when at `calls = true` the calls of the module
are shaped (`callsShaped`), the `leaf` bodies are simulated (`leafRecursive`) and the `letStep` lets
are simulated (`stepRecursive`). It is `framedUnder` with the certificate of `checkShaped_sound`.
Compiler IR → C refinement, for every program and body.
-/
theorem shapedFramed {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {leafCheck : Code .impure → Bool}
    {letCheck : LetDecl .impure → Bool} {calls : Bool}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (callsShaped : calls = true → CallsShaped P signature primitives.call)
    [casesSimulated :
      ObjectCasesSimulated (HeapInvariant shapes) program runtime primitives projectionIds
        directContext lowered functionContinuation targetLocals rootAllocation reserved
        rootMemory returnType root]
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (leafRecursive :
      ∀ ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄ (sourceJoins : JoinEnv)
          (sourceResult : ExecResult (Runtime.model primitives)),
          FramedLocatedRecursiveOn (HeapInvariant shapes) program runtime primitives
            projectionIds directContext lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
            code clightTail root)
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (HeapInvariant shapes) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (HeapInvariant shapes) program runtime primitives
            projectionIds directContext lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory returnType env next clightTail root →
          FramedLocatedRecursiveUnder (HeapInvariant shapes) program runtime primitives
            projectionIds directContext lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory returnType env (.let declaration next)
            clightTail root)
    {code : Code .impure}
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes calls declaration.fvarId declaration.value)
          (constructorShaped shapes) directContext returnType leafCheck letCheck [] code =
        true)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (bodies :
      FramedJoinBodies (HeapInvariant shapes) program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType (JoinEnv.ofList []) root) :
    FramedLocatedRecursiveUnder (HeapInvariant shapes) program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType (JoinEnv.ofList []) code clightTail root :=
  framedUnder argumentsEnvironment header literalHeader structural compatibility
    literalEnvironment literalRefinement leafRecursive stepRecursive
    (checkShaped_sound literalRefinement boxing callsShaped leafSound letSound [] code checked)
    bodies

/- The headline premises of `shapedFramed` hold at runtime `IsScalarRuntimeLayer.extend base`, for
lets without calls (`calls = false`) and so every call relation of `primitives`: the instance
`casesSimulated` is `ObjectCasesSimulated.of_premised` of `ObjectCasesPremised.of_objectTag` at the
generated-main identifiers, from the `lean_obj_tag` header slice of the program (`slice`) and a
target local environment without `lean_obj_tag` (`objectTagAbsent`); with no leaf and no other `let`
step (`leaf` and `letStep` are `False`), `leafRecursive` and `stepRecursive` hold trivially. -/
example {base : Runtime.Interface}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {P : List (Decl .impure)} {signature : ShapeSignature} {shapes : ShapeContext}
    {code : Code .impure} {clightTail : List Clight.Statement}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program (IsScalarRuntimeLayer.extend base)
        functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program (IsScalarRuntimeLayer.extend base) projectionIds
        directContext lowered functionContinuation root)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (slice :
      IsScalarRuntimeLayer.Clight1ObjectTagSlice program
        Program.GeneratedMainInlineHeader.identifiers)
    (objectTagAbsent :
      targetLocals Program.GeneratedMainInlineHeader.identifiers.objectTag = none)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes false declaration.fvarId declaration.value)
          (constructorShaped shapes) directContext returnType (fun _ => false) (fun _ => false)
          [] code =
        true)
    (bodies :
      FramedJoinBodies (HeapInvariant shapes) program (IsScalarRuntimeLayer.extend base)
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory returnType (JoinEnv.ofList []) root) :
    FramedLocatedRecursiveUnder (HeapInvariant shapes) program (IsScalarRuntimeLayer.extend base)
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory returnType (JoinEnv.ofList []) code
      clightTail root :=
  shapedFramed (leaf := fun _ => False) (letStep := fun _ => False)
    (casesSimulated := ObjectCasesSimulated.of_premised (casesPremised := fun _ =>
      ObjectCasesPremised.of_objectTag slice IsScalarRuntimeLayer.objectTag_identifier
        IsScalarRuntimeLayer.leanObjectType_eq_objectType compatibility objectTagAbsent))
    argumentsEnvironment header literalHeader structural compatibility literalEnvironment
    literalRefinement boxing (fun impossible => absurd impossible Bool.false_ne_true)
    (fun _ found => absurd found Bool.false_ne_true)
    (fun _ found => absurd found Bool.false_ne_true) (fun _ impossible => impossible.elim)
    (fun _ impossible => impossible.elim) checked bodies

end JoinBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
