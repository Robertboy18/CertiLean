/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Call.Framed
import CertiLean.Simulation.Concrete.Cases.If
import CertiLeanExamples.MkPair32.Exclusive
import CertiLean.EndToEnd.Body.Search
import CertiLean.Simulation.Concrete.Body.ObjectCasesHeaders

section

/-!
# The retired tail forms of the optimized byte `if`

The optimized `if` on a `UInt8` discriminant is proved once at every Clight tail, root
frame, invariant and result relation (`LocatedRecursiveWith.scalarIf` and
`LocatedRecursiveWith.scalarTwoConstructor`, `Simulation/Concrete/Cases/If.lean`), with arms at
the empty tail under the continuation of the `if` followed by the tail. This replaces the tail forms
at the result relations of `LocatedRecursive` and `FramedLocatedRecursiveOn`, which name the call
continuation. Each `example` below is the statement of one retired theorem, copied with its
binders and conclusion, proved by the generic step: an arm under
`afterSourceSeq clightTail executionContinuation` has the call continuation of
`executionContinuation` (`Continuation.callContinuation_afterSourceSeq`).
-/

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
The statement of the retired `LocatedEntryRelation.scalarTwoConstructorTailRecursive`,
proved by `LocatedRecursiveWith.scalarTwoConstructor`.
A two-constructor `cases` block on a byte, followed by the Clight statements `clightTail`, has
`LocatedRecursive` when both arms emit no nested join point and have it at the empty tail, under
the continuation of the `if` followed by `clightTail`.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        LocatedRecursive program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail
            executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult alt.getCode [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
      clightTail root :=
  LocatedRecursiveWith.scalarTwoConstructor (frame := none) (invariant := none) compatibility
    discriminantType armsJoins
    fun alt member => by
      rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      exact armsRecursive alt member

section Framed

variable {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (Runtime.model primitives)}

/--
The statement of the retired `FramedLocatedRecursiveOn.scalarIf`,
proved by `LocatedRecursiveWith.scalarIf`.
An optimized `if` on a byte, followed by the Clight statements `clightTail`, has the framed
recursion at `clightTail` and `root` when every arm emits no nested join point and has it at
the empty tail and the same root, under `afterSourceSeq clightTail executionContinuation`.
-/
example {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
          alt.getCode [] root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root :=
  LocatedRecursiveWith.scalarIf compatibility discriminantType route armsJoins
    fun alt member => by
      rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      exact armsRecursive alt member

/--
The statement of the retired `FramedLocatedRecursiveOn.scalarTwoConstructor`,
proved by `LocatedRecursiveWith.scalarTwoConstructor`.
A two-constructor `cases` block on a byte, followed by the Clight statements `clightTail`, has
the framed recursion at `clightTail` and `root` when both arms emit no nested join point and have
it at the empty tail and the same root, under `afterSourceSeq clightTail executionContinuation`.
-/
example {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo} {firstBody secondBody : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
          alt.getCode [] root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
      clightTail root :=
  LocatedRecursiveWith.scalarTwoConstructor compatibility discriminantType armsJoins
    fun alt member => by
      rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      exact armsRecursive alt member

end Framed

end CertiLean.CompCert.V318.Concrete.Runtime

end

section

/-!
# Tests of the `isShared` node of the body validator

The node `BodyWitness.isShared` takes `let c : UInt8 := isShared x` in a counted body, when the
profile has the exclusivity chain (`BodyProfile.exclusive`). On the program of `mkPair32`, whose
header has the Clight1 bodies of `lean_is_st` and `lean_is_exclusive`, the profile
`exclusiveProfile` has it:

* `isShared_ready`: the check accepts the let, and `CalleeBodyReadyWith` of the counted body
  follows from that of the rest;
* rejections: the check is `false` in an uncounted body, under the empty profile, and for a
  result type other than `UInt8`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.MkPair32

namespace CertiLeanTest.Body.IsShared

/-- `let c : UInt8 := isShared x`. -/
def isSharedLet : LetDecl .impure :=
  { fvarId := ⟨`c⟩, binderName := `c, type := ImpureType.uint8, value := .isShared ⟨`x⟩ }

/-- The counted check of `exclusiveProfile` accepts the let, before a hole for the rest. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee checked runtime} (next : Code .impure) :
    BodyModule.checkAt (exclusiveProfile runtime primitives) ({} : BodyModule checked functions) P
      callee true (.isShared .hole) (.let isSharedLet next) = true := by
  validate_rfl

/-- The step of the node: `CalleeBodyReadyWith` of the counted body from that of the rest. -/
theorem isShared_ready {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee checked runtime}
    {pointers : List (Name × Clight.Ident)} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool} {next : Code .impure}
    (rest : CalleeBodyReadyWith programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions callee true
      pointers cells tails false next) :
    CalleeBodyReadyWith programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions callee true
      pointers cells tails false (.let isSharedLet next) :=
  BodyProfile.checkIsShared_sound (profile := exclusiveProfile runtime primitives) rfl
    (exclusiveProfile_checkIsShared runtime primitives _ _ _) rest

/-- An `isShared` let in an uncounted body stays rejected. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee checked runtime} (next : Code .impure) :
    BodyModule.checkAt (exclusiveProfile runtime primitives) ({} : BodyModule checked functions) P
      callee false (.isShared .hole) (.let isSharedLet next) = false := by
  validate_rfl

/-- Without the exclusivity chain the let stays rejected. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee checked runtime} (next : Code .impure) :
    BodyModule.checkAt
      ({} : BodyProfile checked runtime Program.GeneratedMainInlineHeader.identifiers.projection
        header primitives)
      ({} : BodyModule checked functions) P callee true (.isShared .hole)
      (.let isSharedLet next) = false := by
  validate_rfl

/-- A result type other than `UInt8` stays rejected. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives} :
    (exclusiveProfile runtime primitives).checkIsShared
      { isSharedLet with type := ImpureType.uint32 } = false := by
  validate_rfl

end CertiLeanTest.Body.IsShared

end

section

/-!
# The check of an object `cases` at any heap object shape

`claimsObject` accepts a local that the shape context claims as a constructor, a tree or a value
with known fields, and rejects a local claimed `live` or not claimed. The last example states
`checkObjectCasesHeaders_sound` at every emitter context, shape context and discriminant.
-/

namespace CertiLeanTest.Body.ObjectCasesHeaders

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (ObjectShape ShapeContext ShapeImplies)
open CertiLean.CompCert.V318.Concrete.Runtime (claimsObject checkObjectCasesHeaders
  checkObjectCasesHeaders_sound)

/-- The local `x`. -/
def x : FVarId := ⟨`x⟩

example : claimsObject (fun _ => some (.constructor [])) x = true := rfl
example : claimsObject (fun _ => some (.tree [] [0])) x = true := rfl
example : claimsObject (fun _ => some (.fields [])) x = true := rfl
example : claimsObject (fun _ => some .live) x = false := rfl
example : claimsObject (fun _ => none) x = false := rfl

example {directContext : Direct.Context} {shapes : ShapeContext} {discriminant : FVarId}
    (checked : checkObjectCasesHeaders directContext shapes discriminant = true) :
    ∃ (discriminantType : Expr) (claimed : ObjectShape),
      directContext.localType discriminant = some discriminantType ∧
        Direct.isObjectType discriminantType = true ∧ claimed ≠ .live ∧
        ShapeImplies (shapes discriminant) (some claimed) = true :=
  checkObjectCasesHeaders_sound checked

end CertiLeanTest.Body.ObjectCasesHeaders

end
