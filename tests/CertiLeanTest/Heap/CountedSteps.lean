/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.EndToEnd.ToneOf.Callee
import CertiLeanTest.Heap.CountedBodies
import CertiLean.Simulation.Concrete.Heap.Counted.Steps

/-!
# The counted simulation of a certified body: `tone`

`CalleeBodyReady.countedReturnRecursive` on the certificate `toneReady` of the body of `tone`
(`EndToEnd.ToneOf`), which `body_ready` gives from one kernel evaluation of the body validator.

* `tone_countedReturnRecursive_ofReady`: under the closed calls of the module
  `[internalToneDeclaration]` and the function map that maps no name (`CountedCallsRefine.of_none`),
  the body of `tone` has a counted simulation from `headroom` to every `finalHeadroom ≤ headroom`
  with `1 + headroom < 2 ^ 31` at the fact `True`, for every returned source result.
* `toneFunctions`: the function map that sends `tone` to its lowered function, and every other
  name to `none`.
* `toneReadySignatures`: the module `[internalToneDeclaration]` over `basePrimitives` has ready
  signatures `toneSignatures runtime` for `toneFunctions` (`ReadySignaturesAt` at
  `counted = false`), a non-empty instance of the hypothesis structure: the body of `tone` is
  certified by `toneReady`, and no primitive call answers `tone`.
* `tone_countedCallsRefine`: `ReadySignaturesAt.countedCallsRefine` on that instance at headroom `0`:
  the typed closed calls of the module are `CountedCallsRefine` for `toneFunctions` at headroom
  `0`, with no floor on the counts of the caller's heap; its premise `DeclaredNonvoid` holds since
  no primitive call answers `tone` (`DeclaredNonvoid.of_outside`).
* `tone_givenCountedAt`: `tone` is given at headroom `0` (`GivenCountedAt`), from the refinement of
  the closed calls of its module (`GivenCountedAt.of_countedCallsRefineEntries`), a non-empty
  instance of the given members of the knot.
* `tone_countedCallsRefine_given`: `CertifiedSignaturesAt.countedCallsRefine` with no signature and
  `tone` given (`toneNoSignatures`): the claim of `tone_countedCallsRefine` from the refinement of
  `tone` instead of its body certificate.

Each result is a compiler IR → C refinement operational refinement.
-/

namespace CertiLeanTest.Heap.CountedSteps

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.ToneOf

/--
**The certified body of `tone` has a counted simulation (compiler IR → C refinement).**

For every runtime interface, primitive set whose literal steps are concrete literal steps,
projection-helper identifiers, continuations, locals, root world, reserved blocks and root memory,
the body of `tone` has a counted simulation from `headroom` to every `finalHeadroom ≤ headroom`
with `1 + headroom < 2 ^ 31` at the fact `True` (`CountedReturnRecursive`), under the closed calls
of `[internalToneDeclaration]`, for every returned source result: `CalleeBodyReady.countedReturnRecursive`
on `toneReady` with the function map that maps no name.
-/
theorem tone_countedReturnRecursive_ofReady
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
    {result : CertiLean.Runtime.Value}
    {bodyState : CertiLean.Runtime.State}
    {headroom finalHeadroom : Nat}
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive checked runtime
      { primitives with
        call :=
          CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives)
            [internalToneDeclaration] primitives.call CertiLean.Source.Model.enter
            CertiLean.Source.Model.leave }
      projectionIds toneContext toneLowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory internalToneDeclaration.type sourceJoins
      (.returned result bodyState) headroom finalHeadroom (fun _ => True) toneCode :=
  CalleeBodyReady.countedReturnRecursive checked_input rfl (fun _ _ _ _ _ called => called)
    CountedCallsRefine.of_none (fun _ _ _ _ _ _ _ mapped => nomatch mapped) room le
    (toneReady (P := [internalToneDeclaration]) (functions := fun _ => none) literalRefinement
      projectionIds)
    (toneCallee runtime).returnTypesReady

/-- The function map of the module `[internalToneDeclaration]`: `tone` to its lowered function. -/
def toneFunctions : Name → Option Clight.Function :=
  fun name => if name = internalToneDeclaration.name then some toneLowered.function else none

/--
**The module of `tone` has ready signatures (compiler IR → C refinement).**

For every runtime interface and projection-helper identifiers, the module `[internalToneDeclaration]`
over `basePrimitives` has ready signatures `toneSignatures runtime` for `toneFunctions`
(`ReadySignaturesAt` at `counted = false`): the signature of `tone` has cost `0` and the
generated callee `toneCallee runtime`, whose body is certified (`toneReady`); no primitive call of
`basePrimitives` answers `tone` (`toneCountedBodies`), so the primitive calls that `toneFunctions`
maps are none.
-/
theorem toneReadySignatures (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    ReadySignaturesAt programCertificate checked runtime projectionIds [internalToneDeclaration]
      CertiLeanTest.Heap.CountedBodies.basePrimitives toneFunctions false
      (CertiLeanTest.Heap.CountedBodies.toneSignatures runtime) where
  checkedProgramInput := checked_input
  cost_eq := by
    intro name signature signature_eq
    unfold CertiLeanTest.Heap.CountedBodies.toneSignatures at signature_eq
    split at signature_eq <;> cases signature_eq
    rfl
  member := by
    intro name signature signature_eq
    unfold CertiLeanTest.Heap.CountedBodies.toneSignatures at signature_eq
    split at signature_eq <;> cases signature_eq
    exact List.mem_singleton_self _
  name_eq := by
    intro name signature signature_eq
    unfold CertiLeanTest.Heap.CountedBodies.toneSignatures at signature_eq
    split at signature_eq
    · rename_i named
      cases signature_eq
      exact named.symm
    · cases signature_eq
  declaration_eq :=
    (CertiLeanTest.Heap.CountedBodies.toneCountedBodies runtime projectionIds).declaration_eq
  functionLookup := by
    intro name signature signature_eq
    unfold CertiLeanTest.Heap.CountedBodies.toneSignatures at signature_eq
    split at signature_eq
    · rename_i named
      cases signature_eq
      simp [toneFunctions, named]
      rfl
    · cases signature_eq
  baseContext_eq := by
    intro name signature signature_eq
    unfold CertiLeanTest.Heap.CountedBodies.toneSignatures at signature_eq
    split at signature_eq <;> cases signature_eq
    rfl
  ready := by
    intro name signature signature_eq
    unfold CertiLeanTest.Heap.CountedBodies.toneSignatures at signature_eq
    split at signature_eq <;> cases signature_eq
    exact toneReady (fun _ _ _ _ literal => literal) projectionIds
  primitive :=
    (CertiLeanTest.Heap.CountedBodies.toneCountedBodies runtime projectionIds).primitive
  unmapped := by
    intro declaration member _ _ unmapped
    rw [List.mem_singleton] at member
    subst member
    simp [CertiLeanTest.Heap.CountedBodies.toneSignatures] at unmapped
  primitiveRuns := by
    intro _ _ name _ _ _ _ typedCall function lookup
    have unmapped :=
      (CertiLeanTest.Heap.CountedBodies.toneCountedBodies runtime projectionIds).primitive
        _ _ _ _ _ typedCall.2
    unfold CertiLeanTest.Heap.CountedBodies.toneSignatures at unmapped
    unfold toneFunctions at lookup
    split at lookup
    · rename_i named
      simp [named] at unmapped
    · cases lookup

/-- No primitive call of `basePrimitives` answers `tone` (`toneCountedBodies`), so the primitive
calls of the module of `tone` are `DeclaredNonvoid` (`DeclaredNonvoid.of_outside`). -/
theorem tone_declaredNonvoid (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    DeclaredNonvoid [internalToneDeclaration]
      CertiLeanTest.Heap.CountedBodies.basePrimitives.call :=
  DeclaredNonvoid.of_outside fun _ _ _ _ _ call d member named => by
    have unmapped :=
      (CertiLeanTest.Heap.CountedBodies.toneCountedBodies runtime projectionIds).primitive
        _ _ _ _ _ call
    rw [List.mem_singleton] at member
    subst member named
    simp [CertiLeanTest.Heap.CountedBodies.toneSignatures] at unmapped

/--
**The closed calls of the module of `tone` refine with counts at headroom `0` (compiler IR → C refinement).**

For every runtime interface and projection-helper identifiers, the typed closed calls of
`[internalToneDeclaration]` over `basePrimitives` are `CountedCallsRefine` for `toneFunctions` at
headroom `0` (`ReadySignaturesAt.countedCallsRefine` on `toneReadySignatures`): every call of `tone`
keeps the caller's reads and is a `CountedClightCallRun` of `toneLowered.function` from headroom
`0` to headroom `0`. No floor is assumed on the counts of the caller's heap. The primitive calls
are `DeclaredNonvoid` (`tone_declaredNonvoid`).
-/
theorem tone_countedCallsRefine (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CountedCallsRefine checked runtime projectionIds [internalToneDeclaration] toneFunctions 0
      (CertiLean.Source.closedCall
        (rt := CertiLean.Runtime.model CertiLeanTest.Heap.CountedBodies.basePrimitives)
        [internalToneDeclaration] CertiLeanTest.Heap.CountedBodies.basePrimitives.call
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave) :=
  (toneReadySignatures runtime projectionIds).countedCallsRefine
    (tone_declaredNonvoid runtime projectionIds) (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl

/--
**`tone` is given to the knot of its module (compiler IR → C refinement).**

For every runtime interface, projection-helper identifiers and signatures, `tone` is given at
headroom `0` (`GivenCountedAt`): the closed calls of `[internalToneDeclaration]` refine from their
entries (`ReadySignaturesAt.countedCallsRefineEntries` on `toneReadySignatures`), so the body of
`tone` refines with the counts at both ends under them
(`GivenCountedAt.of_countedCallsRefineEntries`), and its lowered function has one C parameter per
parameter of `tone` that is not void (`JoinedCallee.parameters_length`).
-/
theorem tone_givenCountedAt (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (signatures : Name → Option (CallSignature checked runtime)) :
    GivenCountedAt checked runtime projectionIds [internalToneDeclaration]
      CertiLeanTest.Heap.CountedBodies.basePrimitives toneFunctions signatures 0 :=
  GivenCountedAt.of_countedCallsRefineEntries (by simp)
    ((toneReadySignatures runtime projectionIds).countedCallsRefineEntries
      (tone_declaredNonvoid runtime projectionIds) (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl)
    (fun d member function lookup => by
      rw [List.mem_singleton] at member
      subst member
      simp only [toneFunctions, ↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      exact (toneCallee runtime).parameters_length)
    signatures

/--
**The module of `tone` with no signature has certified signatures (no compilation claim).**

For every runtime interface and projection-helper identifiers, the signatures of
`[internalToneDeclaration]` that map no name are certified for `toneFunctions`
(`CertifiedSignaturesAt` at `counted = false`): the typed primitive calls are counted runs, as for
`toneReadySignatures`. They are not ready: `toneFunctions` maps `tone`, which has no signature.
-/
theorem toneNoSignatures (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CertifiedSignaturesAt programCertificate checked runtime projectionIds
      [internalToneDeclaration] CertiLeanTest.Heap.CountedBodies.basePrimitives toneFunctions
      false (fun _ => none) where
  checkedProgramInput := checked_input
  cost_eq := by intro _ _ none_eq; cases none_eq
  member := by intro _ _ none_eq; cases none_eq
  name_eq := by intro _ _ none_eq; cases none_eq
  declaration_eq := by intro _ _ none_eq; cases none_eq
  functionLookup := by intro _ _ none_eq; cases none_eq
  baseContext_eq := by intro _ _ none_eq; cases none_eq
  ready := by intro _ _ none_eq; cases none_eq
  primitive := fun _ _ _ _ _ _ => rfl
  primitiveRuns := (toneReadySignatures runtime projectionIds).primitiveRuns

/--
**The closed calls of the module of `tone` refine with `tone` given (compiler IR → C refinement).**

For every runtime interface and projection-helper identifiers, the typed closed calls of
`[internalToneDeclaration]` over `basePrimitives` are `CountedCallsRefine` for `toneFunctions` at
headroom `0` by the knot with no signature and `tone` given
(`CertifiedSignaturesAt.countedCallsRefine` on `toneNoSignatures` and `tone_givenCountedAt`): the
claim of `tone_countedCallsRefine`, from the refinement of `tone` instead of its body certificate.
-/
theorem tone_countedCallsRefine_given (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CountedCallsRefine checked runtime projectionIds [internalToneDeclaration] toneFunctions 0
      (CertiLean.Source.closedCall
        (rt := CertiLean.Runtime.model CertiLeanTest.Heap.CountedBodies.basePrimitives)
        [internalToneDeclaration] CertiLeanTest.Heap.CountedBodies.basePrimitives.call
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave) :=
  (toneNoSignatures runtime projectionIds).countedCallsRefine
    (tone_declaredNonvoid runtime projectionIds) (tone_givenCountedAt runtime projectionIds _)
    (show 1 + 0 < 2 ^ 31 by decide) fun counted_eq => absurd counted_eq Bool.false_ne_true

/-! The statements of the retired `ReadySignatures.countedCallsRefine_of_countedCallsOn`,
`ReadySignatures.countedBodiesOn` and `ReadySignatures.countedCallsRefine`, from the general forms
over `CertifiedSignaturesAt … counted` at `counted = false` with no member to give
(`ReadySignaturesAt.givenCountedAt`). The retired abbreviation `ReadySignatures` of
`ReadySignaturesAt … false` is written out here. The counted bodies take the premise
`DeclaredNonvoid P primitives.call` of the body constructor of calls of other declarations of `P`;
it holds when no declaration of `P` has a void parameter (`DeclaredNonvoid.of_nonvoid`). -/

section ReadySignatures

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {signatures : Name → Option (CallSignature program runtime)}

example
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions false
        signatures)
    {R : CertiLean.Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave name
          arguments state finalState result)
    {headrooms : Nat → Prop}
    (calls :
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
        signatures)
    {headroom : Nat} (admitted : headrooms headroom) (fits : HeadroomFits headroom) :
    CountedCallsRefine program runtime projectionIds P functions headroom R :=
  readies.countedCallsRefine_of_countedCallsOn (readies.givenCountedAt headroom) closed calls
    admitted fits

example
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions false
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call) (headrooms : Nat → Prop) :
    CountedBodiesOn program runtime projectionIds primitives P headrooms signatures :=
  readies.countedBodiesOn nonvoid headrooms (fun headroom _ => readies.givenCountedAt headroom)
    fun counted_eq => absurd counted_eq Bool.false_ne_true

example
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions false
        signatures)
    (nonvoid : ∀ d ∈ P, ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false)
    {headroom : Nat} (fits : HeadroomFits headroom) :
    CountedCallsRefine program runtime projectionIds P functions headroom
      (CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        primitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave) :=
  readies.countedCallsRefine (DeclaredNonvoid.of_nonvoid nonvoid) fits fun counted_eq =>
    absurd counted_eq Bool.false_ne_true

end ReadySignatures

end CertiLeanTest.Heap.CountedSteps

#print axioms CertiLeanTest.Heap.CountedSteps.tone_countedReturnRecursive_ofReady
#print axioms CertiLeanTest.Heap.CountedSteps.toneReadySignatures
#print axioms CertiLeanTest.Heap.CountedSteps.tone_countedCallsRefine
#print axioms CertiLeanTest.Heap.CountedSteps.tone_givenCountedAt
#print axioms CertiLeanTest.Heap.CountedSteps.tone_countedCallsRefine_given
