/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.Call
import CertiLean.Simulation.Concrete.Heap.Covered.Image
import CertiLean.EndToEnd.Body.CoveredProfile
import CertiLeanTest.Heap.FieldOf
import CertiLeanTest.Heap.OwnedCall.Call

/-!
# A generated owning call followed by a `dec`: `Heap.OwnedCall` as a covered module

The recorded module `Heap.OwnedCall` (`Heap/OwnedCall/Source.lean`): `fieldOfOwned p` is exported,
so it owns its parameter `p.4`, and it calls `field`, which borrows its parameter. Lean's
compiler emits for `fieldOfOwned` the body `let _x.5 := field p.4; dec[ref] p.4; return _x.5`: a
call followed by the release of the owned argument. Over the primitives `basePrimitives`, with the
signatures `signatures` (`field` and `fieldOfOwned`, each at cost 0):

* `fieldOfOwned_checked`: the generated body of `fieldOfOwned` passes the check
  `checkCoveredBody` on its owned parameter `p.4` within the budget 0, with the call check of the
  call table of `field` (`BodyModule.coveredCall`, evaluated by the kernel): the call of `field`
  borrows `p.4`, so `p.4` stays owned after it, and the `dec[ref] p.4` releases it.
  `field_checked`: the body of `field` passes it at no owned parameter.
  `fieldOfOwned_borrowed_rejected`: with `p.4` not owned, the same check fails, so a `dec` of a
  local that is not owned stays outside the covered route.
* `fieldOfOwned_coveredModule`, `fieldOfOwned_coveredCallRuns`: the module is a `CoveredModule`
  by `CoveredModule.of_checked` from these two checks, without a hand-built derivation, so its
  closed calls are covered call runs, at every base runtime with the constructor and scalar-store
  rules (the premises `constructorLayer` and `setterLayer`, which hold at every runtime extended by
  those rules: the `example`s before `fieldOfOwned_coveredModule`).
* `fieldDeclarations_premises`: the premises of the signatures built from the checked bodies (the
  checks over the call table `moduleTarget`, the distinct names, the declared names of `functions`,
  no declared primitive, the distinct parameters).
* `fieldOfOwned_exists_of_header`: at the checked program of the replacement runtime header and
  its data runtime, the same checks over the call table `moduleTarget` of the lowered functions
  `functions` build signatures at cost 0 that make the module a `CoveredModule`
  (`CoveredModule.exists_of_header`), with no signature written by hand.
* `fieldOfOwned_pairArguments_unshared`: the pair placed by `pairArguments` is unshared at the
  owned argument of `fieldOfOwned`, the reference to the pair (one root, no object field).
* `fieldOfOwned_returning_of_imageArguments`, `fieldOfOwned_closedCall`,
  `fieldOfOwned_returnsCorrectly`: the generated C function of `fieldOfOwned` returns the `int`
  value of `OwnedCall.fieldOfOwned p` from every placed pair `p`, through the covered route
  (`CoveredModule.returnsCorrectly_of_imageArguments`), the existential form `ReturnsCorrectly`,
  neither partial correctness nor total correctness. The closed call runs the call of `field`, then the `dec` frees the
  pair (its count is 1), then returns.

Each result is about this module (one example); the theorems it applies hold for all programs.
-/

namespace CertiLeanTest.Heap.OwnedCallCovered

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLeanTest.Heap.OwnedCall
open CertiLeanTest.Heap.FieldOf (pairArguments)

noncomputable section

/-- The primitives of the module before its calls are closed: `Source.Model.prims` with the
partial applications at the arities of `fieldDeclarations`. -/
abbrev basePrimitives : CertiLean.Runtime.Primitives :=
  CertiLean.Source.Model.prims.withPartialApply (GlobalInfo.ofDecls fieldDeclarations)

/-- The signature of `field`: cost 0 at floor 0. -/
def fieldSignature (runtime : Concrete.Runtime.Interface) :
    CountedSignature programCertificate checked runtime where
  callee := fieldCallee runtime
  baseContext_eq := rfl
  cost := 0
  floor := fun _ => 0

/-- The signature of `fieldOfOwned`: cost 0 at floor 0. -/
def fieldOfOwnedSignature (runtime : Concrete.Runtime.Interface) :
    CountedSignature programCertificate checked runtime where
  callee := fieldOfOwnedCallee runtime
  baseContext_eq := rfl
  cost := 0
  floor := fun _ => 0

/-- The signatures of the module: `field` and `fieldOfOwned`, and no other name. -/
def signatures (runtime : Concrete.Runtime.Interface) (name : Name) :
    Option (CountedSignature programCertificate checked runtime) :=
  if name = `CertiLeanTest.Heap.OwnedCall.field then some (fieldSignature runtime)
  else if name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned then
    some (fieldOfOwnedSignature runtime)
  else none

/-- `signatures` at `field`. -/
theorem signatures_field (runtime : Concrete.Runtime.Interface) :
    signatures runtime `CertiLeanTest.Heap.OwnedCall.field = some (fieldSignature runtime) :=
  ite_eq_left rfl

/-- `signatures` at `fieldOfOwned`. -/
theorem signatures_fieldOfOwned (runtime : Concrete.Runtime.Interface) :
    signatures runtime `CertiLeanTest.Heap.OwnedCall.fieldOfOwned =
      some (fieldOfOwnedSignature runtime) :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

/-- `signatures` at every name other than `field` and `fieldOfOwned`. -/
theorem signatures_eq_none (runtime : Concrete.Runtime.Interface) {name : Name}
    (notField : name ≠ `CertiLeanTest.Heap.OwnedCall.field)
    (notFieldOfOwned : name ≠ `CertiLeanTest.Heap.OwnedCall.fieldOfOwned) :
    signatures runtime name = none :=
  (ite_eq_right notField).trans (ite_eq_right notFieldOfOwned)

/-- A name without a Clight function in `functions` is neither `field` nor `fieldOfOwned`. -/
theorem names_of_functions_eq_none {name : Name} (unmapped : functions name = none) :
    name ≠ `CertiLeanTest.Heap.OwnedCall.field ∧
      name ≠ `CertiLeanTest.Heap.OwnedCall.fieldOfOwned := by
  constructor
  · intro isField
    subst isField
    rw [functions, ite_eq_left rfl] at unmapped
    cases unmapped
  · intro isFieldOfOwned
    subst isFieldOfOwned
    rw [functions, ite_eq_right (by decide), ite_eq_left rfl] at unmapped
    cases unmapped

/-- `field` has no owned parameter: its parameter `p.1` is borrowed. -/
theorem field_ownedParameters :
    CertiLean.Runtime.ownedArguments (fieldDeclaration.params.toList.map (·.borrow))
      (fieldDeclaration.params.toList.map (·.fvarId)) = [] := by
  rw [fieldParams_eq]
  rfl

/-- `fieldOfOwned` owns its parameter `p.4`. -/
theorem fieldOfOwned_ownedParameters :
    CertiLean.Runtime.ownedArguments (fieldOfOwnedDeclaration.params.toList.map (·.borrow))
      (fieldOfOwnedDeclaration.params.toList.map (·.fvarId)) = [uniqFVarId 4] := by
  rw [fieldOfOwnedParams_eq]
  rfl

/-- The call table of `fieldOfOwned`: the target `field`, at the lowered function of `field`. -/
def fieldTarget (runtime : Concrete.Runtime.Interface) :
    CallTarget checked (CountedSignature.functions (signatures runtime)) :=
  CallTarget.ofLookup `CertiLeanTest.Heap.OwnedCall.field fieldIdentifier
    fieldLowered.function (by simp [CountedSignature.functions, signatures]; rfl) lookup_field
    (definitionNamesNodup_of programCertificate checked_input)

/-- The declarations of `fieldDeclarations` named by `signatures` are the declarations of their
callees. -/
theorem signatures_declaration_eq (runtime : Concrete.Runtime.Interface) :
    ∀ name signature, signatures runtime name = some signature →
      ∀ d ∈ fieldDeclarations, d.name = name → d = signature.callee.declaration := by
  intro name signature signature_eq d member name_eq
  simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · rw [fieldDeclaration_name] at name_eq
    subst name_eq
    rw [signatures_field] at signature_eq
    cases signature_eq
    rfl
  · rw [fieldOfOwnedDeclaration_name] at name_eq
    subst name_eq
    rw [signatures_fieldOfOwned] at signature_eq
    cases signature_eq
    rfl

/-- Every signature of `signatures` has cost 0. -/
theorem signatures_cost (runtime : Concrete.Runtime.Interface) :
    ∀ name signature, signatures runtime name = some signature → signature.cost = 0 := by
  intro name signature signature_eq
  by_cases isField : name = `CertiLeanTest.Heap.OwnedCall.field
  · subst isField
    rw [signatures_field] at signature_eq
    cases signature_eq
    rfl
  · by_cases isFieldOfOwned : name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned
    · subst isFieldOfOwned
      rw [signatures_fieldOfOwned] at signature_eq
      cases signature_eq
      rfl
    · rw [signatures_eq_none _ isField isFieldOfOwned] at signature_eq
      cases signature_eq

/-- The call check of the call table `fieldTarget` in the generated function of `fieldOfOwned`, at
the empty profile, at cost 0 for every callee. -/
abbrev fieldOfOwnedCoveredCall (runtime : Concrete.Runtime.Interface) :
    LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat) :=
  BodyModule.coveredCall (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
    (runtimeHeader := EndToEnd.Config.lp64InlineClosureFacts.header)
    (primitives := basePrimitives) {} { targets := [fieldTarget runtime] }
    fieldDeclarations (fieldOfOwnedCallee runtime) fun _ => 0

/-- The calls accepted by `fieldOfOwnedCoveredCall` are `CoveredCallsChecked` at `signatures`
(`BodyModule.coveredCallsChecked`). -/
theorem fieldOfOwned_coveredCallsChecked (runtime : Concrete.Runtime.Interface) :
    CoveredCallsChecked (fieldOfOwnedCallee runtime).directContext
      (fieldOfOwnedCallee runtime).lowered.function (signatures runtime)
      (fieldOfOwnedCoveredCall runtime) :=
  BodyModule.coveredCallsChecked (fun _ _ found => found) (signatures_declaration_eq runtime)
    (signatures_cost runtime)

/-- The body of `field` passes `checkCoveredBody` at no owned parameter and no call, within the
budget 0 (evaluated by the kernel): the projection of the borrowed `p.1`, the `UInt32` unbox,
whose result `_x.3` becomes owned, and the return of `_x.3`. -/
theorem field_checked (runtime : Concrete.Runtime.Interface) :
    checkCoveredBody (fieldCallee runtime).directContext (fun _ _ => none) 3 0 [] fieldCode =
      true := by
  validate_rfl

/-- The generated body of `fieldOfOwned` passes `checkCoveredBody` on the owned parameter `p.4` at
the call check `fieldOfOwnedCoveredCall`, within the budget 0 (evaluated by the kernel): the call
of `field` borrows `p.4`, so it consumes no owned local and its result `_x.5` becomes owned; then
the `dec[ref] p.4` consumes `p.4`, and the return of `_x.5`. -/
theorem fieldOfOwned_checked (runtime : Concrete.Runtime.Interface) :
    checkCoveredBody (fieldOfOwnedCallee runtime).directContext (fieldOfOwnedCoveredCall runtime) 3
      0 [uniqFVarId 4] fieldOfOwnedCode = true := by
  validate_rfl

/-- With `p.4` not owned, the generated body of `fieldOfOwned` fails `checkCoveredBody` at the same
call check, fuel and budget: the arguments of a covered call are owned locals, and a `dec` of a
local that is not owned stays outside the covered route. -/
theorem fieldOfOwned_borrowed_rejected (runtime : Concrete.Runtime.Interface) :
    checkCoveredBody (fieldOfOwnedCallee runtime).directContext (fieldOfOwnedCoveredCall runtime) 3
      0 [] fieldOfOwnedCode = false := by
  validate_rfl

/-- The premise `constructorLayer` of the theorems below holds at every base runtime that extends a
runtime by the constructor rules. -/
example (base : Concrete.Runtime.Interface) :
    ConstructorRuntimeLayer.Includes
      (RefCountRuntimeLayer.extend
        (ConstructorRuntimeLayer.extend base checked
          Program.GeneratedMainInlineHeader.identifiers.projection))
      checked Program.GeneratedMainInlineHeader.identifiers.projection :=
  (ConstructorRuntimeLayer.includes_extend _ _ _).lift _

/-- The premise `setterLayer` of the theorems below holds at every base runtime that extends a
runtime by the scalar-store rules. -/
example (base : Concrete.Runtime.Interface) :
    ScalarSetRuntimeLayer.Includes
      (RefCountRuntimeLayer.extend (ScalarSetRuntimeLayer.extend base checked)) checked :=
  (ScalarSetRuntimeLayer.includes_extend _ _).lift _

/-- **`Heap.OwnedCall` is a covered module with an owning call followed by a `dec`.** For every
base runtime with the constructor and scalar-store rules (`constructorLayer`, `setterLayer`), at
the runtime with the
reference-count rules, at the projection identifiers of the generated-main inline header, over
`basePrimitives`, the module `fieldDeclarations` with the signatures `signatures` is a
`CoveredModule` (`CoveredModule.of_checked`, from the header certificates of the inline header):
the body of `field` passes `checkCoveredBody` at no owned parameter (`field_checked`), and the
generated body of `fieldOfOwned` at its owned parameter `p.4` with the call check of its call
table (`fieldOfOwned_checked`, `fieldOfOwned_coveredCallsChecked`), each within the budget 0, the
cost of its signature. -/
theorem fieldOfOwned_coveredModule (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked) :
    CoveredModule (certified := programCertificate) (program := checked)
      (runtime := RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives fieldDeclarations
      (signatures (RefCountRuntimeLayer.extend base)) := by
  obtain ⟨decrementHeader⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨incrementHeader⟩ := CertiLean.EndToEnd.inlineOwnershipHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨ids, initialization⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _
      CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  refine CoveredModule.of_checked checked_input (signatures_declaration_eq _) ?primitive
    ?distinct (RefCountRuntimeLayer.includes_extend base) ⟨fun step => step, fun step => step⟩
    incrementHeader decrementHeader
    ⟨rfl, emittedProgram, checked_composites,
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
        CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨fun _ _ _ _ evaluation => evaluation,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨constructorLayer, ⟨{ ids, initialization }⟩, setterLayer,
      ⟨ScalarSetters.ofInlineBuild CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩, rfl⟩
    ?checked
  case primitive =>
    intro name _ _ _ _ call
    have unmapped : functions name = none :=
      CertiLean.Source.Model.Prim.eq_none (by decide +kernel) call
    obtain ⟨notField, notFieldOfOwned⟩ := names_of_functions_eq_none unmapped
    exact signatures_eq_none _ notField notFieldOfOwned
  case distinct =>
    intro name signature signature_eq
    by_cases isField : name = `CertiLeanTest.Heap.OwnedCall.field
    · subst isField
      rw [signatures_field] at signature_eq
      cases signature_eq
      show (fieldDeclaration.params.toList.map (·.fvarId.name)).Nodup
      rw [fieldParams_eq]
      simp
    · by_cases isFieldOfOwned : name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned
      · subst isFieldOfOwned
        rw [signatures_fieldOfOwned] at signature_eq
        cases signature_eq
        show (fieldOfOwnedDeclaration.params.toList.map (·.fvarId.name)).Nodup
        rw [fieldOfOwnedParams_eq]
        simp
      · rw [signatures_eq_none _ isField isFieldOfOwned] at signature_eq
        cases signature_eq
  case checked =>
    intro name signature signature_eq
    by_cases isField : name = `CertiLeanTest.Heap.OwnedCall.field
    · subst isField
      rw [signatures_field] at signature_eq
      cases signature_eq
      have owned :
          CertiLean.Runtime.ownedArguments
              ((fieldSignature
                (RefCountRuntimeLayer.extend base)).callee.declaration.params.toList.map
                (·.borrow))
              ((fieldSignature
                (RefCountRuntimeLayer.extend base)).callee.declaration.params.toList.map
                (·.fvarId)) =
            [] :=
        field_ownedParameters
      rw [owned]
      exact ⟨fun _ _ => none, 3, 0, Nat.zero_le _, CoveredCallsChecked.none,
        field_checked (RefCountRuntimeLayer.extend base)⟩
    · by_cases isFieldOfOwned : name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned
      · subst isFieldOfOwned
        rw [signatures_fieldOfOwned] at signature_eq
        cases signature_eq
        have owned :
            CertiLean.Runtime.ownedArguments
                ((fieldOfOwnedSignature
                  (RefCountRuntimeLayer.extend base)).callee.declaration.params.toList.map
                  (·.borrow))
                ((fieldOfOwnedSignature
                  (RefCountRuntimeLayer.extend base)).callee.declaration.params.toList.map
                  (·.fvarId)) =
              [uniqFVarId 4] :=
          fieldOfOwned_ownedParameters
        rw [owned]
        exact ⟨fieldOfOwnedCoveredCall (RefCountRuntimeLayer.extend base), 3, 0, Nat.zero_le _,
          fieldOfOwned_coveredCallsChecked (RefCountRuntimeLayer.extend base),
          fieldOfOwned_checked (RefCountRuntimeLayer.extend base)⟩
      · rw [signatures_eq_none _ isField isFieldOfOwned] at signature_eq
        cases signature_eq

/-- The closed calls of `fieldDeclarations` over `basePrimitives`. -/
abbrev closedPrimitives : CertiLean.Runtime.Primitives :=
  { basePrimitives with
    call :=
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave }

/-- **The closed calls of `Heap.OwnedCall` are covered call runs.** For every base runtime, the
closed calls of `fieldDeclarations` over `basePrimitives.call` (`closedPrimitives`) are
`CoveredCallRuns` of `signatures` at the runtime with the reference-count rules
(`CoveredModule.coveredCallRuns`). -/
theorem fieldOfOwned_coveredCallRuns (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked) :
    CoveredCallRuns checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection closedPrimitives
      (signatures (RefCountRuntimeLayer.extend base)) :=
  (fieldOfOwned_coveredModule base constructorLayer setterLayer).coveredCallRuns

/-- The reference to the placed pair has the parameter type of `fieldOfOwned` (a helper, no claim
level). -/
theorem fieldOfOwned_pairArguments_typed :
    ParametersTyped fieldOfOwnedDeclaration.params.toList [.heap 0] := by
  rw [fieldOfOwnedParams_eq]
  exact
    .cons
      (.heap _ _ (show Direct.ofImpureType CertiLean.EndToEnd.obj =
          .ok Surface.CType.leanObjectPointer by kernel_rfl))
      .nil

/-- The pointer to the placed pair is fixed by the cast to the parameter type of the generated
function of `fieldOfOwned` (a helper, no compilation claim). -/
theorem fieldOfOwned_pairArguments_casted (runtime : Concrete.Runtime.Interface) (m n : UInt32)
    (initialMemory : Memory.State) :
    ArgumentsCasted checked runtime ((pairArguments m n).image.target initialMemory).1
      (fieldOfOwnedLowered.function.parameters.map Prod.snd)
      [.pointer initialMemory.nextBlock Offset.zero] := by
  rw [fieldOfOwnedLowered_parameters]
  exact
    .cons
      (Scalar.cast_canonical (Memory.scalarContext checked.composites)
        (memory := ((pairArguments m n).image.target initialMemory).1)
        (show Scalar.CanonicalFor CertiLean.EndToEnd.objectType
            (.pointer initialMemory.nextBlock Offset.zero) from trivial))
      .nil

/-- **The placed pair is unshared at the owned argument of `fieldOfOwned`.** `fieldOfOwned` owns
its parameter, so its owned argument is the reference to the pair, the only reference to it: the
fields of the pair are scalars. -/
theorem fieldOfOwned_pairArguments_unshared (runtime : Concrete.Runtime.Interface)
    (m n : UInt32) :
    CertiLean.Source.Ownership.Invariant.ImageUnshared (pairArguments m n).image
      (CertiLean.Runtime.ownedArguments
        ((fieldOfOwnedSignature runtime).callee.declaration.params.toList.map (·.borrow))
        (pairArguments m n).values) := by
  have owned :
      CertiLean.Runtime.ownedArguments
          ((fieldOfOwnedSignature runtime).callee.declaration.params.toList.map (·.borrow))
          (pairArguments m n).values =
        [.ref 0] := by
    show CertiLean.Runtime.ownedArguments
      (fieldOfOwnedDeclaration.params.toList.map (·.borrow)) _ = _
    rw [fieldOfOwnedParams_eq]
    rfl
  rw [owned]
  intro index lt
  have zero : index = 0 := Nat.lt_one_iff.mp lt
  subst zero
  exact Nat.le_refl _

/-- **`fieldOfOwned` on a placed pair, through the covered route (compiler IR → C refinement, one example).**
For every base runtime, at the runtime with the reference-count rules, every pair `(m, n)` of
`UInt32` placed by `pairArguments m n` in any initial memory, and every headroom with
`1 + headroom < 2 ^ 31`: some world carries the `HeapBoundary` of the source state of the pair in
the placed memory, and every closed call (`Source.closedCall` over `Runtime.model basePrimitives`)
of `fieldOfOwned` on the reference to the pair from that state is matched, at every call
continuation, by the call of the generated C function of `fieldOfOwned` on the pointer to the
pair's block: it returns a result value related to the source result, in a world extending the
first. It is `CoveredModule.returning_of_imageArguments` at `fieldOfOwned_coveredModule`, with the
owned argument unshared (`fieldOfOwned_pairArguments_unshared`). -/
theorem fieldOfOwned_returning_of_imageArguments (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    (m n : UInt32) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      CertiLean.Simulation.Concrete.Heap.HeapBoundary
          Program.GeneratedMainInlineHeader.identifiers.projection (LocalBlock HeapImage.noLocals)
          (fun _ => none) headroom allocation (pairArguments m n).image.source
          ((pairArguments m n).image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
              fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
              CertiLean.Source.Model.leave `CertiLeanTest.Heap.OwnedCall.fieldOfOwned
              [.heap 0] (pairArguments m n).image.source finalState result →
          ∀ {continuation :
              ClightSemantics.Continuation
                (clightModel checked (RefCountRuntimeLayer.extend base))},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel checked (RefCountRuntimeLayer.extend base))
                  (Clight1FunctionEntry checked (RefCountRuntimeLayer.extend base))
                  (.calling (.internal fieldOfOwnedLowered.function)
                    [.pointer initialMemory.nextBlock Offset.zero] continuation
                    ((pairArguments m n).image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  (fieldOfOwned_coveredModule base constructorLayer setterLayer).returning_of_imageArguments
    (signatures_fieldOfOwned (RefCountRuntimeLayer.extend base)) (pairArguments m n)
    initialMemory room fieldOfOwned_pairArguments_typed
    (fieldOfOwned_pairArguments_unshared _ m n)
    (fieldOfOwned_pairArguments_casted _ m n initialMemory)

/-- **The closed call of `fieldOfOwned` on a placed pair.** For every pair `(m, n)` of `UInt32`,
the closed call (`Source.closedCall` over `Runtime.model basePrimitives`) of `fieldOfOwned` on the
reference to the pair placed by `pairArguments m n` returns
`.scalar (.uint32 (fieldOfOwned (m, n)))`: the call of `field` projects the first field
`lean_box(m)` and unboxes it, then the `dec[ref]` of the pair, at count 1, frees it and releases
its two scalar fields. -/
theorem fieldOfOwned_closedCall (m n : UInt32) :
    ∃ finalState,
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave `CertiLeanTest.Heap.OwnedCall.fieldOfOwned
        (pairArguments m n).sources (pairArguments m n).image.source finalState
        (.scalar (.uint32 (CertiLeanTest.Heap.OwnedCall.fieldOfOwned (m, n)))) := by
  have unboxed :
      (m.toNat.toUInt32 : UInt32) = CertiLeanTest.Heap.OwnedCall.fieldOfOwned (m, n) :=
    UInt32.ofNat_toNat
  rw [← unboxed]
  exact ⟨_, CertiLean.Source.closedCall_body (d := fieldOfOwnedDeclaration) (.tail _ (.head _))
    fieldOfOwnedValue_eq rfl
    (.letStep (.fullApply (.cons (.fvar rfl) .nil)
      (CertiLean.Source.closedCall_body (d := fieldDeclaration) (.head _) fieldValue_eq rfl
        (.letStep (.objectProjection rfl (.constructor rfl rfl rfl))
          (.letStep (.unbox rfl .uint32) (.return rfl)))))
      (.decrement rfl
        (CertiLean.Runtime.ReferenceDecrement.genericHeap rfl
          (.tail (CertiLean.Runtime.SynchronousReleaseStep.final rfl .singleThreaded rfl)
            (.tail (CertiLean.Runtime.SynchronousReleaseStep.tagged _ _ _)
              (.tail (CertiLean.Runtime.SynchronousReleaseStep.tagged _ _ _) (.refl _ _)))))
        (.return rfl)))⟩

/-- **`fieldOfOwned` at Lean's spec through the covered route, `ReturnsCorrectly` (neither partial correctness
nor total correctness, one example).** For every base runtime, at the runtime with the reference-count
rules, and every headroom with `1 + headroom < 2 ^ 31`, every call of the generated C function of
`fieldOfOwned` on a pair `p` placed by `pairArguments` in any memory, at a call continuation, has
a run that returns the `int` value of `OwnedCall.fieldOfOwned p`
(`CoveredModule.returnsCorrectly_of_imageArguments` at `fieldOfOwned_coveredModule`, with
`fieldOfOwned_pairArguments_unshared` and `fieldOfOwned_closedCall`). -/
theorem fieldOfOwned_returnsCorrectly (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31) :
    CertiLean.Source.Claim.ReturnsCorrectly
      (CertiLean.Source.Claim.clightRun checked (RefCountRuntimeLayer.extend base)
        fieldOfOwnedLowered.function)
      ((CertiLean.Source.Claim.clightSetupInputs checked (RefCountRuntimeLayer.extend base)
          fun (pair : UInt32 × UInt32) initialMemory =>
            (((pairArguments pair.1 pair.2).image.target initialMemory).1,
              (pairArguments pair.1 pair.2).targets initialMemory)).atCalls
        fun _ _ represented => represented)
      (CertiLean.Source.Claim.clightOutputs checked (RefCountRuntimeLayer.extend base)
        (fun b => CertiLean.EndToEnd.scalarValue (.uint32 b))
        CertiLean.Source.Claim.uint32Value_injective)
      CertiLeanTest.Heap.OwnedCall.fieldOfOwned := by
  refine (fieldOfOwned_coveredModule base constructorLayer setterLayer).returnsCorrectly_of_imageArguments
    (A := UInt32 × UInt32) (B := UInt32)
    (signatures_fieldOfOwned (RefCountRuntimeLayer.extend base))
    (fun pair => pairArguments pair.1 pair.2) ?typed ?unshared ?casted room .uint32
    CertiLean.Source.Claim.uint32Value_injective CertiLeanTest.Heap.OwnedCall.fieldOfOwned
    ?source
  case typed => exact fun _ => fieldOfOwned_pairArguments_typed
  case unshared => exact fun pair => fieldOfOwned_pairArguments_unshared _ pair.1 pair.2
  case casted =>
    exact fun pair initialMemory =>
      fieldOfOwned_pairArguments_casted _ pair.1 pair.2 initialMemory
  case source => exact fun pair => fieldOfOwned_closedCall pair.1 pair.2

end

#print axioms fieldOfOwned_coveredCallsChecked
#print axioms field_checked
#print axioms fieldOfOwned_checked
#print axioms fieldOfOwned_coveredModule
#print axioms fieldOfOwned_coveredCallRuns
#print axioms fieldOfOwned_borrowed_rejected
#print axioms fieldOfOwned_pairArguments_unshared
#print axioms fieldOfOwned_returning_of_imageArguments
#print axioms fieldOfOwned_closedCall
#print axioms fieldOfOwned_returnsCorrectly

/-! ## The signatures built from the checked bodies -/

noncomputable section

/-- The call table of the module over its lowered functions `functions`: the target `field`. -/
def moduleTarget : CallTarget checked functions :=
  CallTarget.ofLookup `CertiLeanTest.Heap.OwnedCall.field fieldIdentifier
    fieldLowered.function (ite_eq_left rfl) lookup_field
    (definitionNamesNodup_of programCertificate checked_input)

/-- The premises of the signatures of `Heap.OwnedCall` built from its checked bodies (one example):
the generated body of each declaration passes `checkCoveredBody` (evaluated by the kernel) with the
call check of the call table `moduleTarget` at cost 0 (`callees`); the names of
`fieldDeclarations` are distinct, every name of `functions` is declared, no primitive is
declared and the parameters of each declaration are distinct. -/
theorem fieldDeclarations_premises :
    (∀ d ∈ fieldDeclarations, ∃ callee : GeneratedCallee checked
        (DataRuntime EndToEnd.dispatcherBase checked
          Program.GeneratedMainInlineHeader.identifiers.projection),
      callee.declaration = d ∧ callee.baseContext = resolved.context runtime ∧
        functions d.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ 0 ∧
          checkCoveredBody callee.directContext
            ((({ targets := [moduleTarget] } : BodyModule checked functions)).coveredCall
              ({} : BodyProfile checked (DataRuntime EndToEnd.dispatcherBase checked
                  Program.GeneratedMainInlineHeader.identifiers.projection)
                Program.GeneratedMainInlineHeader.identifiers.projection
                EndToEnd.Config.lp64InlineClosureFacts.header basePrimitives)
              fieldDeclarations callee fun _ => 0) fuel budget
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            callee.code = true) ∧
      (fieldDeclarations.map (·.name)).Nodup ∧
      (∀ name function, functions name = some function → ∃ d ∈ fieldDeclarations, d.name = name) ∧
      (∀ name arguments state finalState result,
        basePrimitives.call name arguments state finalState result →
          ∀ d ∈ fieldDeclarations, d.name ≠ name) ∧
      ∀ d ∈ fieldDeclarations, (d.params.toList.map (·.fvarId.name)).Nodup := by
  refine ⟨?callees, ?nodup, ?mapped, ?primitive, ?distinct⟩
  case callees =>
    intro d member
    simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine ⟨fieldCallee _, rfl, rfl, ?_, 3, 0, Nat.le_refl _, ?_⟩
      · rw [fieldDeclaration_name]
        exact ite_eq_left rfl
      · rw [field_ownedParameters]
        validate_rfl
    · refine ⟨fieldOfOwnedCallee _, rfl, rfl, ?_, 3, 0, Nat.le_refl _, ?_⟩
      · rw [fieldOfOwnedDeclaration_name]
        exact (ite_eq_right (by decide)).trans (ite_eq_left rfl)
      · rw [fieldOfOwned_ownedParameters]
        validate_rfl
  case nodup =>
    show [fieldDeclaration.name, fieldOfOwnedDeclaration.name].Nodup
    rw [fieldDeclaration_name, fieldOfOwnedDeclaration_name]
    exact List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  case mapped =>
    intro name function lookup
    by_cases isField : name = `CertiLeanTest.Heap.OwnedCall.field
    · exact ⟨fieldDeclaration, by simp, fieldDeclaration_name.trans isField.symm⟩
    · by_cases isFieldOfOwned : name = `CertiLeanTest.Heap.OwnedCall.fieldOfOwned
      · exact ⟨fieldOfOwnedDeclaration, by simp,
          fieldOfOwnedDeclaration_name.trans isFieldOfOwned.symm⟩
      · rw [functions, ite_eq_right isField, ite_eq_right isFieldOfOwned] at lookup
        cases lookup
  case primitive =>
    intro name _ _ _ _ call d member same
    have unmapped : functions name = none :=
      CertiLean.Source.Model.Prim.eq_none (by decide +kernel) call
    obtain ⟨notField, notFieldOfOwned⟩ := names_of_functions_eq_none unmapped
    simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact notField (same.symm.trans fieldDeclaration_name)
    · exact notFieldOfOwned (same.symm.trans fieldOfOwnedDeclaration_name)
  case distinct =>
    intro d member
    simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [fieldParams_eq]
      simp
    · rw [fieldOfOwnedParams_eq]
      simp


/-- **`Heap.OwnedCall` has covered signatures built from its checked bodies (one example).** At
the checked program `checked` of the replacement runtime header, its data runtime at the
generated-main projection identifiers and `basePrimitives`, some signatures that map `field` and
`fieldOfOwned` to callees of their declarations at cost 0 make `fieldDeclarations` a
`CoveredModule` (`CoveredModule.exists_of_header`): the generated body of each declaration passes
`checkCoveredBody` (evaluated by the kernel) with the call check of the call table `moduleTarget`,
fixed before the signatures; the facts of the arms of the check come from the header profile. -/
theorem fieldOfOwned_exists_of_header :
    ∃ signatures : Name → Option (CountedSignature programCertificate checked
        (DataRuntime EndToEnd.dispatcherBase checked
          Program.GeneratedMainInlineHeader.identifiers.projection)),
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
          fieldDeclarations signatures ∧
        ∀ d ∈ fieldDeclarations, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = 0 := by
  obtain ⟨callees, nodup, mapped, primitive, distinct⟩ := fieldDeclarations_premises
  exact (CoveredModule.exists_of_header programCertificate []
    EndToEnd.Config.lp64InlineClosureFacts.header_eq (GlobalInfo.ofDecls fieldDeclarations) {}
    { targets := [moduleTarget] } (fun _ => 0) callees nodup mapped primitive distinct).imp
    fun _ facts => ⟨facts.1, fun d member => (facts.2.1 d member).imp fun _ named =>
      ⟨named.1, named.2.1, named.2.2.1⟩⟩

end

#print axioms fieldOfOwned_exists_of_header

end CertiLeanTest.Heap.OwnedCallCovered
