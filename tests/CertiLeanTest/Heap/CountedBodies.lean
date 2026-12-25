/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.EndToEnd.ToneOf.Callee
import CertiLeanTest.EndToEnd.ToneOf.Execution
import CertiLean.Simulation.Concrete.Heap.Counted.Calls

/-!
# Counted bodies of a module with a signature: `tone`

The module `[internalToneDeclaration]` of `EndToEnd.ToneOf` has the body
`cases c | red => let _x.1 := 10; return _x.1 | green => … | blue => …` for `tone`.

* `toneSignatures runtime`: the signature map that sends `tone` to its generated callee
  `toneCallee runtime` at cost `0`, and every other name to `none`.
* `tone_countedReturnRecursive`: the body of `tone` has a counted simulation from `headroom` to
  every `finalHeadroom ≤ headroom` at the fact `True`, under every primitive set whose literal steps
  are concrete literal steps (`countedScalarSwitchRecursive`, `countedScalarLiteralLetRecursive`,
  `countedReturnRecursive`).
* `toneCountedBodies`: the module has counted bodies for `toneSignatures runtime` over
  `basePrimitives` (`CountedBodies`), a non-empty instance of the hypothesis structure of the
  knot.
* `tone_closedCall_counted`: the knot `CountedBodiesOn.countedCallReturns` on that instance at
  every headroom: every call of `tone` by `closedPrimitives` on a `UInt8` argument is a
  `CountedClightCallReturn` of `tone`'s function from `headroom` to `headroom` at every headroom
  with `HeadroomFits headroom`.
  No floor is assumed on the counts of the caller's heap.
* `toneOf_countedReturnRecursive`: the body of `toneOf`, `let _x.6 := tone c; return _x.6`, over
  `closedPrimitives` has a counted simulation at every headroom with `HeadroomFits headroom`, with
  the call of `tone` discharged by the knot (`CountedBodiesOn.countedCalls`).
* two `example`s: the knot at every headroom for every module with `CountedBodies`, each one
  application of `CountedBodiesOn.countedCallReturns` or `CountedBodiesOn.countedCalls` (the
  statements of the retired `CountedBodies.countedCallReturns` and `CountedBodies.countedCalls`).

Each result is a compiler IR → C refinement operational refinement.
-/

namespace CertiLeanTest.Heap.CountedBodies

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.ToneOf

/-- The primitive set under the closed calls of the module: `Source.Model.prims` with the partial
applications at the arities of `[internalToneDeclaration]`, so that its closed calls are the calls
of `closedPrimitives` (`Primitives.closeCalls`). -/
abbrev basePrimitives : CertiLean.Runtime.Primitives :=
  CertiLean.Source.Model.prims.withPartialApply
    (CertiLean.GlobalInfo.ofDecls [internalToneDeclaration])

/-- The signatures of the module: `tone` with its generated callee at cost `0`. -/
noncomputable def toneSignatures (runtime : Concrete.Runtime.Interface) :
    Name → Option (CallSignature checked runtime) :=
  fun name => if name = internalToneDeclaration.name then some ⟨toneCallee runtime, 0⟩ else none

/-- An alternative of `tone`, `let x := literal; return x` with a `UInt32` literal, has a counted
simulation from `headroom` to `finalHeadroom ≤ headroom` at the fact `True`, under every
execution continuation with the call continuation of the body. -/
theorem literalReturn_counted
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives CertiLean.RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation armContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom)
    (armReturn : armContinuation.callContinuation = executionContinuation.callContinuation)
    {declaration : LetDecl .impure}
    {word : UInt32}
    (valueShape : declaration.value = .lit (.uint32 word))
    (ready :
      ReturnTypeReadiness.ReturnReady toneContext internalToneDeclaration.type
        declaration.fvarId) :
    CountedLocatedRecursiveWith checked runtime primitives projectionIds toneContext toneLowered
      functionContinuation armContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory internalToneDeclaration.type
        (CountedResultRelation checked runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      headroom (fun _ => True) (.let declaration (.return declaration.fvarId)) := by
  have returned :
      CountedLocatedRecursiveWith checked runtime primitives projectionIds toneContext toneLowered
        functionContinuation armContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult
        (FramedResultRelation reserved rootMemory internalToneDeclaration.type
          (CountedResultRelation checked runtime primitives projectionIds
            executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
        headroom (fun _ => True) (.return declaration.fvarId) := by
    rw [← armReturn]
    exact LocatedEntryRelation.countedReturnRecursive declaration.fvarId ready le
  exact
    LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := programCertificate)
      (functionDeclaration := internalToneDeclaration) ⟨rfl⟩ literalRefinement valueShape
      (.uint32 word) (fun _ _ => trivial) returned

/--
**The body of `tone` has a counted simulation (compiler IR → C refinement).**

For every runtime interface, primitive set whose literal steps are concrete literal steps,
projection-helper identifiers, continuations, locals, root world, reserved blocks and root memory,
the body of `tone` has a counted simulation from `headroom` to every `finalHeadroom ≤ headroom` at
the fact `True` (`CountedReturnRecursive`): the `cases` on the `uint8_t` parameter takes the
general switch route (`countedScalarSwitchRecursive`), and each alternative binds a `UInt32`
literal (`countedScalarLiteralLetRecursive`) and returns it (`countedReturnRecursive`).
-/
theorem tone_countedReturnRecursive
    (runtime : Concrete.Runtime.Interface)
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives CertiLean.RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive checked runtime primitives projectionIds toneContext toneLowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      internalToneDeclaration.type sourceJoins sourceResult headroom finalHeadroom (fun _ => True)
      toneCode := by
  refine
    LocatedEntryRelation.countedScalarSwitchRecursive (alternatives := internalAlternatives)
      (by decide +kernel) toneContext_localType (by kernel_rfl) ?_ ?_
  · intro alternative member
    simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> kernel_rfl
  · intro alternative member armContinuation armReturn
    simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact literalReturn_counted literalRefinement le armReturn rfl
        ⟨ImpureType.uint32, .uint32, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
    · exact literalReturn_counted literalRefinement le armReturn rfl
        ⟨ImpureType.uint32, .uint32, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
    · exact literalReturn_counted literalRefinement le armReturn rfl
        ⟨ImpureType.uint32, .uint32, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/--
**The module `[internalToneDeclaration]` has counted bodies for `toneSignatures` (claim level
1).**

For every runtime interface and projection-helper identifiers, the module has counted bodies for
the signature map `toneSignatures runtime` over `basePrimitives` (`CountedBodies`): the
declaration of `tone` is its callee's declaration, no primitive call of `basePrimitives` is
named `tone`, and under every call relation of closed calls the body of `tone`, which makes no
call, is a `CountedBody` (`tone_countedReturnRecursive`, `CountedBody.of_countedReturnRecursive`).
-/
theorem toneCountedBodies (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CountedBodies checked runtime projectionIds basePrimitives [internalToneDeclaration]
      (toneSignatures runtime) where
  declaration_eq := by
    intro name signature signature_eq declaration member _
    unfold toneSignatures at signature_eq
    split at signature_eq
    · cases signature_eq
      rw [List.mem_singleton] at member
      exact member
    · cases signature_eq
  primitive := by
    intro name _ _ _ _ primitive
    have unmapped :=
      CertiLean.Source.Model.Prim.eq_none
        (lookup := fun name => if name = internalToneDeclaration.name then some () else none)
        (by decide +kernel) primitive
    unfold toneSignatures
    split
    · rename_i named
      simp [named] at unmapped
    · rfl
  body := by
    intro R _ _ name signature signature_eq
    unfold toneSignatures at signature_eq
    split at signature_eq
    · cases signature_eq
      exact CountedBody.of_countedReturnRecursive
        fun _ _ _ _ _ _ _ _ _ =>
          tone_countedReturnRecursive runtime (fun _ _ _ _ literal => literal) projectionIds
            (Nat.le_add_right _ _)
    · cases signature_eq

/--
**The closed calls of `tone` are counted calls without floors (compiler IR → C refinement).**

`CountedBodiesOn.countedCallReturns` for `toneCountedBodies` at every headroom: every call of
`tone` by `closedPrimitives` (the closed calls of the module `[internalToneDeclaration]`), on a
`UInt8` argument `.scalar (.uint8 v)`, keeps the caller's reads and is a
`CountedClightCallReturn` of `toneLowered.function` from `headroom` to `headroom` at every headroom
with `HeadroomFits headroom`. The heap of the caller is arbitrary.
-/
theorem tone_closedCall_counted (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) {v : UInt8}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      closedPrimitives.call internalToneDeclaration.name [.scalar (.uint8 v)] state finalState
        result) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      ∀ headroom, HeadroomFits headroom →
        CountedClightCallReturn checked runtime projectionIds toneLowered.function
          (GeneratedValueType · internalToneDeclaration.type) headroom headroom
          [.scalar (.uint8 v)] state finalState result :=
  let ⟨reads, returns⟩ :=
    CountedBodiesOn.countedCallReturns (toneCountedBodies runtime projectionIds)
      (signature := ⟨toneCallee runtime, 0⟩) (by simp [toneSignatures])
      (.cons (.scalar _) .nil) call
  ⟨reads, fun headroom => returns headroom trivial⟩

/--
**The body of `toneOf`, which calls `tone`, has a counted simulation (compiler IR → C refinement).**

For every runtime interface, projection-helper identifiers, continuations, locals, root world,
reserved blocks and root memory, the body `let _x.6 := tone c; return _x.6` of `toneOf` over
`closedPrimitives` has a counted simulation from `headroom` to every `finalHeadroom ≤ headroom` at
the fact `True` (`CountedReturnRecursive`), at every headroom with `HeadroomFits headroom`: the call
of `tone` is a counted call by the knot (`countedSignatureLetRecursive` with
`CountedBodiesOn.countedCalls (toneCountedBodies runtime projectionIds)`) and the `return` is
`countedReturnRecursive`. No floor is assumed on the counts of the heap.
-/
theorem toneOf_countedReturnRecursive
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model closedPrimitives)}
    {headroom finalHeadroom : Nat}
    (fits : HeadroomFits headroom)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive checked runtime closedPrimitives projectionIds toneOfContext
      toneOfLowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalToneOfDeclaration.type sourceJoins sourceResult headroom
      finalHeadroom (fun _ => True) (.let internalCallLet (.return internalCallLet.fvarId)) :=
  LocatedEntryRelation.countedSignatureLetRecursive (headroom := headroom)
    (nextFact := fun _ => True)
    (CountedBodiesOn.countedCalls (toneCountedBodies runtime projectionIds)) toneCall
    (isTailCall_let_fap toneCall.value_eq (by kernel_rfl)) (signature := ⟨toneCallee runtime, 0⟩)
    (by simp [toneSignatures, toneCall, internalToneDeclaration]) fits rfl
    (toneCall_parameterTypes _ (List.mem_singleton_self _) rfl)
    (AllocationRemainingFVarReads.callArgumentsSetups_of_variables toneCall.argumentTypes
      (by simp [toneCall]))
    (fun _ typed => typed) (fun _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive internalCallLet.fvarId
      ⟨ImpureType.uint32, .uint32, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩ le)

/-- The knot at every headroom (the statement of the retired `CountedBodies.countedCallReturns`,
at the arguments of the parameters that are not void): for a module with `CountedBodies`, every
closed call of a name with a signature, on arguments of the parameter types, keeps the caller's
reads and is a `CountedClightCallReturn` on its non-void entries (`nonvoidEntries`) at every
headroom with `HeadroomFits (headroom + signature.cost)`; one application of
`CountedBodiesOn.countedCallReturns` at `headrooms = fun _ => True`. -/
example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {signatures : Name → Option (CallSignature program runtime)}
    (bodies : CountedBodies program runtime projectionIds primitives P signatures)
    {name : Name} {signature : CallSignature program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (signature_eq : signatures name = some signature)
    (typed : ParametersTyped signature.callee.declaration.params.toList values)
    (call :
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave name values state finalState
        result) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      ∀ headroom, HeadroomFits (headroom + signature.cost) →
        CountedClightCallReturn program runtime projectionIds signature.callee.lowered.function
          (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
          headroom (nonvoidEntries signature.callee.declaration.params.toList values) state
          finalState result :=
  let ⟨reads, returns⟩ := CountedBodiesOn.countedCallReturns bodies signature_eq typed call
  ⟨reads, fun headroom => returns headroom trivial⟩

/-- The closed calls of a module with `CountedBodies` are `CountedCalls` (the statement of the
retired `CountedBodies.countedCalls`): `CountedBodiesOn.countedCalls` at
`headrooms = fun _ => True`. -/
example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {signatures : Name → Option (CallSignature program runtime)}
    (bodies : CountedBodies program runtime projectionIds primitives P signatures) :
    CountedCalls program runtime projectionIds
      { primitives with
        call :=
          CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave }
      signatures :=
  CountedBodiesOn.countedCalls bodies

end CertiLeanTest.Heap.CountedBodies

#print axioms CertiLeanTest.Heap.CountedBodies.toneCountedBodies
#print axioms CertiLeanTest.Heap.CountedBodies.tone_closedCall_counted
#print axioms CertiLeanTest.Heap.CountedBodies.toneOf_countedReturnRecursive
