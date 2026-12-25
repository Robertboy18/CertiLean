/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.Call
import CertiLean.Simulation.Concrete.Body.RunValidate
import CertiLean.Simulation.Concrete.Heap.Covered.Image
import CertiLean.Simulation.Concrete.Heap.Covered.Prim
import CertiLean.EndToEnd.Body.Profile
import CertiLeanTest.Heap.FieldOf

/-!
# A covered module with a signature: `EndToEnd.FieldOf` at `field`

The recorded module `EndToEnd.FieldOf` (`Heap/FieldOf.lean`) as a covered module
(`CoveredModule`, `Heap/CoveredRun.lean`) over the primitives `basePrimitives`, with the signature
of `field` alone (`coveredSignatures`).

* `field_coveredRunReady`: the body of `field`, `let fst.2 := oproj[0] p.1; let _x.3 := unbox
  fst.2; return _x.3`, is covered (`CoveredRunReady`) at no owned parameter, for every caller
  frame: the `projection` of the borrowed `p.1`, the `unbox`, whose result `_x.3` is an owned
  local holding a scalar, and the `return` of `_x.3`.
* `field_coveredModule` and `field_coveredCallRuns`: the module with the signature of `field` is
  a `CoveredModule`, so its closed calls are `CoveredCallRuns` (`CoveredModule.coveredCallRuns`).
* `field_leafContract`: its closed calls keep the call contract at the heaps whose counted
  objects are constructors or big numbers (`CoveredModule.callContractWith` at `Payload.Leaf`).

`fieldOf` has no covered signature: its call passes its borrowed parameter `p.4`, and the `call`
constructor of `CoveredRunReady` takes owned locals only. The body of `field` makes no call and
has no `dec`.

* `fieldOfDec_coveredRunReady`, `fieldOfDec_countedReturnRecursive`, `fieldOfDec_returns`: the
  body `fieldOfDecCode`, `let _x.5 := field p.4; dec p.4; return _x.5`, at the emitted function
  of `fieldOf` and with `p.4` owned, is covered at the runtime with the reference-count rules, and
  so has the target and the source halves over the closed calls, whose call of `field` is a
  covered call run. The compiler does not emit this body (it borrows `p.4` and emits no `dec`):
  the three theorems compose the `call` and the `dec` arms on one body, for every base runtime,
  caller frame and room, and are not a module of generated bodies.
* `field_returning_of_imageArguments`: the covered route from every memory, at `field` on the
  pair `(m, n)` placed by `pairArguments m n` (`Heap/FieldOf.lean`): from every initial memory,
  the call of the generated C function of `field` on the pointer to the pair returns, at every
  call continuation, a value related to the result of the closed call. It is
  `CoveredModule.returning_of_imageArguments` (`Heap/CoveredImage.lean`) at `field_coveredModule`:
  `field` borrows its parameter, so no argument is owned and the pair is unshared
  (`field_pairArguments_unshared`).
* `field_closedCall`, `field_returnsCorrectly`: the closed call of `field` on the placed pair
  `(m, n)` returns `.scalar (.uint32 (field (m, n)))`, so the generated C function of `field`
  returns the `int` value of `EndToEnd.FieldOf.field p` from every placed pair `p`, through the
  covered route (`CoveredModule.returnsCorrectly_of_imageArguments`), the existential form
  `ReturnsCorrectly`, neither partial correctness nor total correctness.
* `inlineObjectSetHeader`: the inline header defines the constructor setter `lean_ctor_set`. The
  three checked bodies below take the constructor and scalar-store rules of the runtime as the
  premises `constructorLayer` and `setterLayer`, which hold at every runtime extended by those rules
  (the `example`s after `inlineObjectSetHeader`).
* `fieldOfDecTail_coveredRunReady`: the tail `dec p.4; return _x.5` of `fieldOfDecCode` passes
  the check `checkCoveredBody` at the call check that accepts no call (`CoveredCallsChecked.none`)
  on the owned locals `[_x.5, p.4]` within the budget 0 (evaluated by the kernel), so it is
  covered by `checkCoveredBody_sound` from the increment and decrement header certificates of the
  inline header, from every final headroom to itself, for every base runtime with the
  constructor rules and caller frame. `fieldOfDecTail_borrowed_rejected`: with `p.4` borrowed, as
  `fieldOf` has it, the check fails.
* `field_checkedCoveredRunReady`: the generated body of `field` passes `checkCoveredBody` at no
  owned local within the budget 0 (its projection, unbox and return arms), so it is covered by
  `checkCoveredBody_sound`, from every final headroom to itself, for every base runtime with the
  constructor rules and caller frame.
* `fieldOfDec_checked`, `fieldOfDec_checkedCoveredRunReady`: the whole body `fieldOfDecCode`, the
  call of `field` and then the `dec p.4`, passes `checkCoveredBody` with the call check of the call
  table of `field` (`BodyModule.coveredCall`, at the cost 0 of `field`, evaluated by the kernel),
  so it is covered by `checkCoveredBody_sound` and `BodyModule.coveredCallsChecked`, from every
  final headroom to itself, for every base runtime with the constructor rules and caller frame.
  `fieldOfDec_borrowed_rejected`: with `p.4` not owned, the same check
  fails. The body is hand-written (one example), not emitted by the compiler.
-/

namespace CertiLeanTest.Heap.FieldOfCovered

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.FieldOf
open CertiLeanTest.Heap.FieldOf

noncomputable section

/-- The signatures of the covered module: `field`, at cost 0, and no other name. -/
def coveredSignatures (runtime : Concrete.Runtime.Interface) (name : Name) :
    Option (CountedSignature programCertificate checked runtime) :=
  if name = `CertiLean.EndToEnd.FieldOf.field then some (fieldSignature runtime) else none

/-- `coveredSignatures` at `field`. -/
theorem coveredSignatures_field (runtime : Concrete.Runtime.Interface) :
    coveredSignatures runtime `CertiLean.EndToEnd.FieldOf.field = some (fieldSignature runtime) :=
  ite_eq_left rfl

/-- `coveredSignatures` at every name other than `field`. -/
theorem coveredSignatures_eq_none (runtime : Concrete.Runtime.Interface) {name : Name}
    (notField : name ≠ `CertiLean.EndToEnd.FieldOf.field) :
    coveredSignatures runtime name = none :=
  ite_eq_right notField

/-- `field` has no owned parameter: its parameter `p.1` is borrowed. -/
theorem field_ownedParameters :
    CertiLean.Runtime.ownedArguments (fieldDeclaration.params.toList.map (·.borrow))
      (fieldDeclaration.params.toList.map (·.fvarId)) = [] := by
  rw [fieldParams_eq]
  rfl

/-- The body of `field` is covered at no owned parameter, for every caller frame: the projection
of the borrowed `p.1`, the `UInt32` unbox, whose result `_x.3` is an owned local that holds a
scalar, and the return of `_x.3`. -/
theorem field_coveredRunReady (runtime : Concrete.Runtime.Interface)
    (frame : List CertiLean.Runtime.Value) (headroom : Nat) :
    CoveredRunReady programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee runtime).directContext (fieldCallee runtime).declaration.type
      (fieldCallee runtime).lowered.function (coveredSignatures runtime) frame headroom
      (headroom + 0) [] (fieldCallee runtime).code :=
  .projection rfl emittedProgram checked_composites rfl rfl (fun _ member => nomatch member)
    (.unbox rfl emittedProgram prims_withPartialApply_boxingRefinement rfl rfl
      (fun _ member => nomatch member)
      (scalarLocal_sound (show scalarLocal fieldContext unboxLet.fvarId = true by kernel_rfl))
      (.return (uniqFVarId 3)
        (fieldCallee runtime).returnTypesReady.letDecl_next.letDecl_next.returned
        (Nat.le_refl _) (List.Mem.head _)))

/-- **`EndToEnd.FieldOf` at the signature of `field` is a covered module.** For every runtime
interface, at the projection identifiers of the generated-main inline header, over
`basePrimitives`, the module `fieldDeclarations` with the signature of `field` alone
(`coveredSignatures`) is a `CoveredModule`: the body of `field` is covered at its owned
parameters, none, for every caller frame and room (`field_coveredRunReady`). -/
theorem field_coveredModule (runtime : Concrete.Runtime.Interface) :
    CoveredModule (certified := programCertificate) (program := checked) (runtime := runtime)
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives fieldDeclarations
      (coveredSignatures runtime) where
  input_eq := checked_input
  declaration_eq name signature signature_eq d member name_eq := by
    by_cases isField : name = `CertiLean.EndToEnd.FieldOf.field
    · subst isField
      rw [coveredSignatures_field] at signature_eq
      cases signature_eq
      simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rfl
      · rw [fieldOfDeclaration_name] at name_eq
        exact absurd name_eq (by decide)
    · rw [coveredSignatures_eq_none runtime isField] at signature_eq
      cases signature_eq
  primitive name _ _ _ _ call := by
    have unmapped : functions name = none :=
      CertiLean.Source.Model.Prim.eq_none (by decide +kernel) call
    exact coveredSignatures_eq_none runtime (names_of_functions_eq_none unmapped).1
  distinct name signature signature_eq := by
    by_cases isField : name = `CertiLean.EndToEnd.FieldOf.field
    · subst isField
      rw [coveredSignatures_field] at signature_eq
      cases signature_eq
      show (fieldDeclaration.params.toList.map (·.fvarId.name)).Nodup
      rw [fieldParams_eq]
      simp
    · rw [coveredSignatures_eq_none runtime isField] at signature_eq
      cases signature_eq
  ready name signature signature_eq frame headroom := by
    by_cases isField : name = `CertiLean.EndToEnd.FieldOf.field
    · subst isField
      rw [coveredSignatures_field] at signature_eq
      cases signature_eq
      have owned :
          CertiLean.Runtime.ownedArguments
              ((fieldSignature runtime).callee.declaration.params.toList.map (·.borrow))
              ((fieldSignature runtime).callee.declaration.params.toList.map (·.fvarId)) =
            [] :=
        field_ownedParameters
      rw [owned]
      exact field_coveredRunReady runtime frame headroom
    · rw [coveredSignatures_eq_none runtime isField] at signature_eq
      cases signature_eq

/-- The closed calls of `fieldDeclarations` over `basePrimitives`. -/
abbrev closedPrimitives : CertiLean.Runtime.Primitives :=
  { basePrimitives with
    call :=
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave }

/-- **The closed calls of `EndToEnd.FieldOf` at the signature of `field` are covered call runs.**
For every runtime interface, the closed calls of `fieldDeclarations` over `basePrimitives.call`
(`closedPrimitives`) are `CoveredCallRuns` of `coveredSignatures`
(`CoveredModule.coveredCallRuns`). -/
theorem field_coveredCallRuns (runtime : Concrete.Runtime.Interface) :
    CoveredCallRuns checked runtime Program.GeneratedMainInlineHeader.identifiers.projection
      closedPrimitives (coveredSignatures runtime) :=
  (field_coveredModule runtime).coveredCallRuns

/-- **The closed calls of `EndToEnd.FieldOf` at the signature of `field` keep the call contract at
leaf payloads.** For every runtime interface, the closed calls of `fieldDeclarations` over
`basePrimitives.call` (`closedPrimitives`) keep `CallContractWith` at
`State.KindHeap Payload.Leaf`, heaps whose counted objects are constructors or big numbers
(`CoveredModule.callContractWith` at `field_coveredModule`). -/
theorem field_leafContract (runtime : Concrete.Runtime.Interface) :
    CertiLean.Runtime.CallContractWith
      (CertiLean.Runtime.State.KindHeap CertiLean.Runtime.Payload.Leaf)
      (signatureFlagsCosts (coveredSignatures runtime))
      (signatureObjects (coveredSignatures runtime)) closedPrimitives.call :=
  (field_coveredModule runtime).callContractWith (closures := false)
    (fun _ _ _ => .inl ⟨_, _, _, rfl⟩)
    fun _ payload => payload.elim .inl fun big => .inr (.inr (.inl ⟨rfl, big⟩))

/-- A body at the function `fieldOf` that its compiler does not emit, since `p.4` is borrowed:
the call `let _x.5 := field p.4` of `fieldOf`, then a final `dec p.4` of the call's argument and the
return of `_x.5`. It composes the arms on one body, a call followed by a final `dec`. -/
abbrev fieldOfDecCode : Code .impure :=
  .let fieldCallLet (.dec (uniqFVarId 4) 1 true false none (.return fieldCallLet.fvarId))

/-- `fieldOfDecCode` is covered on the owned local `p.4` at the covered signatures, at the runtime
with the reference-count rules and over the closed calls, for every caller frame and
`finalHeadroom ≤ headroom`: the call of `field` borrows `p.4`, so `p.4` stays owned after it
(`CoveredRunReady.call`), the `dec p.4` releases it through the external decrement declarations
of the inline header (`CoveredRunReady.decCall`), and the result `_x.5` is the owned local of the
return. -/
theorem fieldOfDec_coveredRunReady (base : Concrete.Runtime.Interface)
    (frame : List CertiLean.Runtime.Value) {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) :
    CoveredRunReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection closedPrimitives
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).declaration.type
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).lowered.function
      (coveredSignatures (RefCountRuntimeLayer.extend base)) frame finalHeadroom (headroom + 0)
      [uniqFVarId 4] fieldOfDecCode := by
  obtain ⟨header⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  refine BodyModule.checkCall_elim (fieldOf_checkCall (RefCountRuntimeLayer.extend base)) ?_ ?_
  · intro call parametersChecked _ _
    have name_eq : call.name = `CertiLean.EndToEnd.FieldOf.field :=
      ((LetValue.fap.inj call.value_eq).1).symm
    have arguments_eq : call.arguments = #[.fvar (uniqFVarId 4)] :=
      ((LetValue.fap.inj call.value_eq).2).symm
    let coveredCall :
        CallLet checked (fieldOfCallee (RefCountRuntimeLayer.extend base)).directContext
          (fieldOfCallee (RefCountRuntimeLayer.extend base)).lowered.function
          (CountedSignature.functions (coveredSignatures (RefCountRuntimeLayer.extend base)))
          fieldCallLet :=
      { call with
        functionLookup := by
          have lookup := call.functionLookup
          show Option.map _ (coveredSignatures _ call.name) = _
          change Option.map _ (signatures _ call.name) = _ at lookup
          rw [name_eq, coveredSignatures_field]
          rw [name_eq, signatures_field] at lookup
          exact lookup }
    refine .call coveredCall (consumed := []) (kept := [uniqFVarId 4])
      (signature := fieldSignature (RefCountRuntimeLayer.extend base)) (ids := [uniqFVarId 4])
      (isTailCall_let_fap call.value_eq
        (by rw [name_eq]; show (fieldOfContext.currentFunction == _) = false; decide))
      ?_ ?_ ?_ ?_ ?_ (fun _ member => member) (List.Perm.refl _) ?_
      (fun _ => scalarLocal_sound
        (show scalarLocal fieldOfContext fieldCallLet.fvarId = true by kernel_rfl))
      (.decCall (RefCountRuntimeLayer.includes_extend base)
        ⟨fun step => step, fun step => step⟩ header (List.Perm.swap _ _ _)
        (.return fieldCallLet.fvarId
          (fieldOfCallee (RefCountRuntimeLayer.extend base)).returnTypesReady.letDecl_next.returned
          le (List.Mem.head _)))
    · show coveredSignatures _ call.name = _
      rw [name_eq]
      exact coveredSignatures_field _
    · show call.arguments.toList = _
      rw [arguments_eq]
      rfl
    · exact CallParameterTypes.of_checkModule parametersChecked fieldDeclaration
        (List.Mem.head _) (fieldDeclaration_name.trans name_eq.symm)
    · intro result typed
      have type_eq :
          (fieldSignature (RefCountRuntimeLayer.extend base)).callee.declaration.type =
            fieldCallLet.type :=
        fieldDeclaration_type
      rw [type_eq] at typed
      exact typed
    · show CertiLean.Runtime.ownedArguments
        (fieldDeclaration.params.toList.map (·.borrow)) [uniqFVarId 4] = []
      rw [fieldParams_eq]
      rfl
    · intro other member
      rw [List.mem_singleton] at member
      subst member
      decide
  · intro call _ _ _ _
    have name_eq : call.name = `CertiLean.EndToEnd.FieldOf.field :=
      ((LetValue.fap.inj call.value_eq).1).symm
    have required := call.infoRequired
    rw [name_eq] at required
    have ordinary := fieldOf_requireField_ordinary required
    rw [call.callMode] at ordinary
    cases ordinary

/-- **The target half for `fieldOfDecCode` over the closed calls.** At the runtime with the
reference-count rules, for every continuation, locals, root world, reserved blocks, root memory,
caller frame and `finalHeadroom ≤ headroom` with `headroom` below the largest count,
`fieldOfDecCode` has a counted simulation from `headroom` to `finalHeadroom` at the covered fact
for the owned local `p.4` and the frame, at the emitted function of `fieldOf`
(`CoveredRunReady.countedReturnRecursive`), whose call of `field` is a covered call run
(`field_coveredCallRuns`). -/
theorem fieldOfDec_countedReturnRecursive (base : Concrete.Runtime.Interface)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked (RefCountRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked (RefCountRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (frame : List CertiLean.Runtime.Value) {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) (bounded : 1 + (headroom + 0) < 2 ^ 31) :
    CountedReturnRecursive checked (RefCountRuntimeLayer.extend base) closedPrimitives
      Program.GeneratedMainInlineHeader.identifiers.projection
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).lowered functionContinuation
      executionContinuation targetLocals rootAllocation reserved rootMemory
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).declaration.type sourceJoins
      sourceResult (headroom + 0) finalHeadroom (CoveredFact frame [uniqFVarId 4])
      fieldOfDecCode :=
  CoveredRunReady.countedReturnRecursive checked_input rfl
    (fieldOfCallee (RefCountRuntimeLayer.extend base)).functionNames
    (programNatLiteralTargetCompatibilityAtDeclaration programCertificate rfl rfl)
    (field_coveredCallRuns (RefCountRuntimeLayer.extend base))
    (fieldOfDec_coveredRunReady base frame le) bounded

/-- **The source half for `fieldOfDecCode` over the closed calls.** Every run of
`fieldOfDecCode` over the closed calls of `fieldDeclarations`, from a state at the covered fact for
the owned local `p.4` and a frame where `p.4` holds no unboxed scalar, with room for `headroom`
below the largest count, returns at `Entry` for the result and the frame, in the heap scope, with
room for every `finalHeadroom ≤ headroom` (`CoveredRunReady.returns`, with the call contract of
`field_coveredCallRuns`). -/
theorem fieldOfDec_returns (base : Concrete.Runtime.Interface)
    {frame : List CertiLean.Runtime.Value} {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) {joins : CertiLean.JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (fact : CoveredFact frame [uniqFVarId 4] state)
    (boxed :
      ObjectLocalsBoxed (fieldOfCallee (RefCountRuntimeLayer.extend base)).directContext
        [uniqFVarId 4] state)
    (fits : CountsFit (headroom + 0) state) (bounded : 1 + (headroom + 0) < 2 ^ 31)
    (execution :
      CertiLean.Exec (CertiLean.Runtime.model closedPrimitives) joins state fieldOfDecCode
        (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit finalHeadroom finalState :=
  let ⟨entry, children, cascade, room, _⟩ :=
    CoveredRunReady.returns (field_coveredCallRuns (RefCountRuntimeLayer.extend base)).contract
      (fieldOfDec_coveredRunReady base frame le) fact boxed fits bounded execution
  ⟨entry, children, cascade, room⟩

/-- The reference to the placed pair has the parameter type of `field` (a helper, no claim
level). -/
theorem field_pairArguments_typed :
    ParametersTyped fieldDeclaration.params.toList [.heap 0] := by
  rw [fieldParams_eq]
  exact
    .cons
      (.heap _ _ (show Direct.ofImpureType CertiLean.EndToEnd.obj =
          .ok Surface.CType.leanObjectPointer by kernel_rfl))
      .nil

/-- The pointer to the placed pair is fixed by the cast to the parameter type of the generated
function of `field`, the one of `fieldOf` (a helper, no compilation claim). -/
theorem field_pairArguments_casted (runtime : Concrete.Runtime.Interface) (m n : UInt32)
    (initialMemory : Memory.State) :
    ArgumentsCasted checked runtime ((pairArguments m n).image.target initialMemory).1
      (fieldLowered.function.parameters.map Prod.snd)
      [.pointer initialMemory.nextBlock Offset.zero] := by
  have casted := pairArguments_casted runtime m n initialMemory
  rw [fieldOfLowered_parameters] at casted
  rw [fieldLowered_parameters]
  exact casted

/-- The pair placed by `pairArguments m n` is unshared at the owned arguments of `field`: `field`
borrows its parameter, so it owns no argument. -/
theorem field_pairArguments_unshared (runtime : Concrete.Runtime.Interface) (m n : UInt32) :
    CertiLean.Source.Ownership.Invariant.ImageUnshared (pairArguments m n).image
      (CertiLean.Runtime.ownedArguments
        ((fieldSignature runtime).callee.declaration.params.toList.map (·.borrow))
        (pairArguments m n).values) := by
  have owned :
      CertiLean.Runtime.ownedArguments
          ((fieldSignature runtime).callee.declaration.params.toList.map (·.borrow))
          (pairArguments m n).values =
        [] := by
    show CertiLean.Runtime.ownedArguments (fieldDeclaration.params.toList.map (·.borrow)) _ = _
    rw [fieldParams_eq]
    rfl
  rw [owned]
  intro _ _
  exact Nat.zero_le _

/-- **`field` on a placed pair, through the covered route (compiler IR → C refinement, one example).** For
every runtime interface, every pair `(m, n)` of `UInt32` placed by `pairArguments m n` in any
initial memory, and every headroom with `1 + headroom < 2 ^ 31`: some world carries the
`HeapBoundary` of the source state of the pair in the placed memory, and every closed call
(`Source.closedCall` over `Runtime.model basePrimitives`) of `field` on the reference to the pair
from that state is matched, at every call continuation (`stop` or a caller frame), by the call of
the generated C function of `field` on the pointer to the pair's block: it returns a result value
related to the source result to the continuation, in a world extending the first. It is
`CoveredModule.returning_of_imageArguments` at `field_coveredModule`: `field` borrows its
parameter, so it owns no argument and the pair is unshared. -/
theorem field_returning_of_imageArguments (runtime : Concrete.Runtime.Interface) (m n : UInt32)
    (initialMemory : Memory.State) {headroom : Nat} (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      CertiLean.Simulation.Concrete.Heap.HeapBoundary
          Program.GeneratedMainInlineHeader.identifiers.projection (LocalBlock HeapImage.noLocals)
          (fun _ => none) headroom allocation (pairArguments m n).image.source
          ((pairArguments m n).image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
              fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
              CertiLean.Source.Model.leave `CertiLean.EndToEnd.FieldOf.field [.heap 0]
              (pairArguments m n).image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel checked runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel checked runtime)
                  (CertiLean.CompCert.V318.Concrete.Laws.Clight1FunctionEntry checked runtime)
                  (.calling (.internal fieldLowered.function)
                    [.pointer initialMemory.nextBlock Offset.zero] continuation
                    ((pairArguments m n).image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  (field_coveredModule runtime).returning_of_imageArguments (coveredSignatures_field runtime)
    (pairArguments m n) initialMemory room field_pairArguments_typed
    (field_pairArguments_unshared runtime m n)
    (field_pairArguments_casted runtime m n initialMemory)

/-- **The closed call of `field` on a placed pair.** For every pair `(m, n)` of `UInt32`, the
closed call (`Source.closedCall` over `Runtime.model basePrimitives`) of `field` on the reference
to the pair placed by `pairArguments m n` returns `.scalar (.uint32 (field (m, n)))`: it projects
the first field `lean_box(m)` and unboxes it. -/
theorem field_closedCall (m n : UInt32) :
    ∃ finalState,
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave `CertiLean.EndToEnd.FieldOf.field
        (pairArguments m n).sources (pairArguments m n).image.source finalState
        (.scalar (.uint32 (CertiLean.EndToEnd.FieldOf.field (m, n)))) := by
  have unboxed : (m.toNat.toUInt32 : UInt32) = CertiLean.EndToEnd.FieldOf.field (m, n) :=
    UInt32.ofNat_toNat
  rw [← unboxed]
  exact ⟨_, CertiLean.Source.closedCall_body (d := fieldDeclaration) (.head _) fieldValue_eq rfl
    (.letStep (.objectProjection rfl (.constructor rfl rfl rfl))
      (.letStep (.unbox rfl .uint32) (.return rfl)))⟩

/-- **`field` at Lean's spec through the covered route, `ReturnsCorrectly` (neither partial correctness nor
total correctness, one example).** For every runtime interface and every headroom with
`1 + headroom < 2 ^ 31`, every call of the generated C function of `field` on a pair `p` placed by
`pairArguments` in any memory, at a call continuation, has a run that returns the `int` value of
`EndToEnd.FieldOf.field p` (`CoveredModule.returnsCorrectly_of_imageArguments` at
`field_coveredModule`, with `field_pairArguments_unshared` and `field_closedCall`). -/
theorem field_returnsCorrectly (runtime : Concrete.Runtime.Interface) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    CertiLean.Source.Claim.ReturnsCorrectly
      (CertiLean.Source.Claim.clightRun checked runtime fieldLowered.function)
      ((CertiLean.Source.Claim.clightSetupInputs checked runtime
          fun (pair : UInt32 × UInt32) initialMemory =>
            (((pairArguments pair.1 pair.2).image.target initialMemory).1,
              (pairArguments pair.1 pair.2).targets initialMemory)).atCalls
        fun _ _ represented => represented)
      (CertiLean.Source.Claim.clightOutputs checked runtime
        (fun b => CertiLean.EndToEnd.scalarValue (.uint32 b))
        CertiLean.Source.Claim.uint32Value_injective)
      CertiLean.EndToEnd.FieldOf.field := by
  refine (field_coveredModule runtime).returnsCorrectly_of_imageArguments (A := UInt32 × UInt32)
    (B := UInt32) (coveredSignatures_field runtime) (fun pair => pairArguments pair.1 pair.2)
    ?typed ?unshared ?casted room .uint32 CertiLean.Source.Claim.uint32Value_injective
    CertiLean.EndToEnd.FieldOf.field ?source
  case typed => exact fun _ => field_pairArguments_typed
  case unshared => exact fun pair => field_pairArguments_unshared runtime pair.1 pair.2
  case casted =>
    exact fun pair initialMemory => field_pairArguments_casted runtime pair.1 pair.2 initialMemory
  case source => exact fun pair => field_closedCall pair.1 pair.2

/-- The inline header defines the constructor setter `lean_ctor_set`. -/
theorem inlineObjectSetHeader :
    Nonempty
      (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context
        CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header) := by
  obtain ⟨ids, initialization⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _
      CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  exact ⟨{ ids, initialization }⟩

/-- The premise `constructorLayer` of the checked bodies below holds at every base runtime that
extends a runtime by the constructor rules. -/
example (base : Concrete.Runtime.Interface) :
    ConstructorRuntimeLayer.Includes
      (RefCountRuntimeLayer.extend
        (ConstructorRuntimeLayer.extend base checked
          Program.GeneratedMainInlineHeader.identifiers.projection))
      checked Program.GeneratedMainInlineHeader.identifiers.projection :=
  (ConstructorRuntimeLayer.includes_extend _ _ _).lift _

/-- The premise `setterLayer` of the checked bodies below holds at every base runtime that extends a
runtime by the scalar-store rules. -/
example (base : Concrete.Runtime.Interface) :
    ScalarSetRuntimeLayer.Includes
      (RefCountRuntimeLayer.extend (ScalarSetRuntimeLayer.extend base checked)) checked :=
  (ScalarSetRuntimeLayer.includes_extend _ _).lift _

/-- The tail `dec p.4; return _x.5` of `fieldOfDecCode` passes `checkCoveredBody`, at the call
check that accepts no call, on the owned locals `[_x.5, p.4]` within the budget 0, so it is
`CoveredRunReady` (`checkCoveredBody_sound`) at the runtime with the reference-count rules, from
the header certificates of the inline header, from every final headroom to itself, for every base
runtime whose extension has the constructor and scalar-store rules (`constructorLayer`,
`setterLayer`) and caller frame. -/
theorem fieldOfDecTail_coveredRunReady (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat) :
    CoveredRunReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection closedPrimitives
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).declaration.type
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).lowered.function
      (coveredSignatures (RefCountRuntimeLayer.extend base)) frame finalHeadroom finalHeadroom
      [fieldCallLet.fvarId, uniqFVarId 4]
      (.dec (uniqFVarId 4) 1 true false none (.return fieldCallLet.fvarId)) := by
  obtain ⟨decrementHeader⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨incrementHeader⟩ := CertiLean.EndToEnd.inlineOwnershipHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  exact checkCoveredBody_sound (budget := 0) (RefCountRuntimeLayer.includes_extend base)
    ⟨fun step => step, fun step => step⟩ incrementHeader decrementHeader
    ⟨rfl, emittedProgram, checked_composites,
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
        CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨⟨_, rfl⟩, fun _ _ _ _ evaluation => evaluation,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨constructorLayer, inlineObjectSetHeader, setterLayer,
      ⟨ScalarSetters.ofInlineBuild CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩, rfl⟩
    CoveredCallsChecked.none
    finalHeadroom
    (.decrement (.return
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).returnTypesReady.letDecl_next.returned))
    (show checkCoveredBody fieldOfContext (fun _ _ => none) 2 0
      [fieldCallLet.fvarId, uniqFVarId 4]
      (.dec (uniqFVarId 4) 1 true false none (.return fieldCallLet.fvarId)) = true by kernel_rfl)

/-- The generated body of `field`, `let fst.2 := oproj[0] p.1; let _x.3 := unbox fst.2; return
_x.3`, passes `checkCoveredBody` at no owned local (evaluated by the kernel): the projection of the
borrowed `p.1`, the `UInt32` unbox, whose local `_x.3` becomes owned, and its return, within the
budget 0. So it is `CoveredRunReady` (`checkCoveredBody_sound`) at the runtime with the
reference-count rules, from every final headroom to itself, for every base runtime whose
extension has the constructor and scalar-store rules (`constructorLayer`, `setterLayer`) and caller
frame. -/
theorem field_checkedCoveredRunReady (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat) :
    CoveredRunReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldCallee (RefCountRuntimeLayer.extend base)).declaration.type
      (fieldCallee (RefCountRuntimeLayer.extend base)).lowered.function
      (coveredSignatures (RefCountRuntimeLayer.extend base)) frame finalHeadroom finalHeadroom []
      (fieldCallee (RefCountRuntimeLayer.extend base)).code := by
  obtain ⟨decrementHeader⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨incrementHeader⟩ := CertiLean.EndToEnd.inlineOwnershipHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  exact checkCoveredBody_sound (budget := 0) (RefCountRuntimeLayer.includes_extend base)
    ⟨fun step => step, fun step => step⟩ incrementHeader decrementHeader
    ⟨rfl, emittedProgram, checked_composites,
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
        CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨⟨_, rfl⟩, fun _ _ _ _ evaluation => evaluation,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨constructorLayer, inlineObjectSetHeader, setterLayer,
      ⟨ScalarSetters.ofInlineBuild CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩, rfl⟩
    CoveredCallsChecked.none
    finalHeadroom (fieldCallee (RefCountRuntimeLayer.extend base)).returnTypesReady
    (show checkCoveredBody fieldContext (fun _ _ => none) 3 0 [] fieldCode = true by kernel_rfl)

/-- The body of `field` with its unbox at `UInt8`: `let fst.2 := oproj[0] p.1; let _x.3 : UInt8 :=
unbox fst.2; return _x.3`. -/
abbrev byteFieldCode : Code .impure :=
  .let projectionLet
    (.let { unboxLet with type := CertiLean.EndToEnd.uint8 } (.return (uniqFVarId 3)))

/-- The return types of `byteFieldCode` are ready in the context of `field`, as those of its body:
the type of the unboxed local is not read. -/
theorem byteFieldCode_ready (runtime : Concrete.Runtime.Interface) :
    ReturnTypeReadiness.CodeReady (fieldCallee runtime).directContext
      (fieldCallee runtime).declaration.type byteFieldCode := by
  have fieldReady : ReturnTypeReadiness.CodeReady _ _ fieldCode :=
    (fieldCallee runtime).returnTypesReady
  cases fieldReady with
  | letDecl next => cases next with
    | letDecl last => exact .letDecl (.letDecl last)

/-- `byteFieldCode` passes `checkCoveredBody` at no owned local (evaluated by the kernel): the
projection of the borrowed `p.1`, the `UInt8` unbox (`NarrowUnbox.uint8`), whose local `_x.3`
becomes owned, and its return, within the budget 0. So it is `CoveredRunReady`
(`checkCoveredBody_sound`, through `CoveredRunReady.unboxNarrow`) at the runtime with the
reference-count rules, from every final headroom to itself, for every base runtime whose extension
has the constructor and scalar-store rules (`constructorLayer`, `setterLayer`) and caller frame.
This body is one example; the check and its soundness hold for every body. -/
theorem byteField_checkedCoveredRunReady (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat) :
    CoveredRunReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldCallee (RefCountRuntimeLayer.extend base)).declaration.type
      (fieldCallee (RefCountRuntimeLayer.extend base)).lowered.function
      (coveredSignatures (RefCountRuntimeLayer.extend base)) frame finalHeadroom finalHeadroom []
      byteFieldCode := by
  obtain ⟨decrementHeader⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨incrementHeader⟩ := CertiLean.EndToEnd.inlineOwnershipHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  exact checkCoveredBody_sound (budget := 0) (RefCountRuntimeLayer.includes_extend base)
    ⟨fun step => step, fun step => step⟩ incrementHeader decrementHeader
    ⟨rfl, emittedProgram, checked_composites,
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
        CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨⟨_, rfl⟩, fun _ _ _ _ evaluation => evaluation,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨constructorLayer, inlineObjectSetHeader, setterLayer,
      ⟨ScalarSetters.ofInlineBuild CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩, rfl⟩
    CoveredCallsChecked.none finalHeadroom (byteFieldCode_ready _)
    (show checkCoveredBody fieldContext (fun _ _ => none) 3 0 [] byteFieldCode = true by kernel_rfl)

/-- `byteFieldCode` is a counted run with calls at floor 0: the projection, the `UInt8` unbox
(`CountedCallRunReady.unboxNarrow` at `NarrowUnbox.uint8`) and the return. This body is one example;
the constructor and its simulation hold for every body. -/
theorem byteField_countedCallRunReady (runtime : Concrete.Runtime.Interface) (headroom : Nat) :
    CountedCallRunReady programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee runtime).directContext (fieldCallee runtime).declaration.type
      (fieldCallee runtime).lowered.function (signatures runtime) headroom (headroom + 0)
      (fun _ => 0) byteFieldCode :=
  .projection rfl emittedProgram checked_composites rfl rfl rfl
    (.unboxNarrow rfl emittedProgram prims_withPartialApply_boxingRefinement rfl .uint8 rfl
      (.return (uniqFVarId 3) (byteFieldCode_ready runtime).letDecl_next.letDecl_next.returned
        (Nat.le_refl _)))

/-- The body of `field` with its unbox at `UInt16` passes `checkCoveredBody` too (evaluated by the
kernel), through the `UInt16` case of the check (`NarrowUnbox.uint16`). -/
theorem halfField_checked :
    checkCoveredBody fieldContext (fun _ _ => none) 3 0 []
      (.let projectionLet
        (.let { unboxLet with type := .const ``UInt16 [] } (.return (uniqFVarId 3)))) = true := by
  kernel_rfl

/-- The same tail fails `checkCoveredBody`, at the fuel that accepts it with `p.4` owned, when
`p.4` is not owned (it is borrowed in `fieldOf`):
the `dec` of a local that is not owned stays outside the covered route. -/
theorem fieldOfDecTail_borrowed_rejected :
    checkCoveredBody fieldOfContext (fun _ _ => none) 2 0 [fieldCallLet.fvarId]
      (.dec (uniqFVarId 4) 1 true false none (.return fieldCallLet.fvarId)) = false := by
  kernel_rfl

/-- The call table of `fieldOf` at the functions of the covered signatures: the target `field`, at
the lowered function of `field`. -/
def coveredFieldTarget (runtime : Concrete.Runtime.Interface) :
    CallTarget checked (CountedSignature.functions (coveredSignatures runtime)) :=
  CallTarget.ofLookup `CertiLean.EndToEnd.FieldOf.field fieldIdentifier
    fieldLowered.function (by simp [CountedSignature.functions, coveredSignatures]; rfl)
    lookup_field (definitionNamesNodup_of programCertificate checked_input)

/-- The call check of the call table `coveredFieldTarget` in the generated function of
`fieldOf`, at the empty profile and the cost 0 of every callee. -/
abbrev fieldOfCoveredCall (runtime : Concrete.Runtime.Interface) :
    LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat) :=
  BodyModule.coveredCall (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
    (runtimeHeader := EndToEnd.Config.lp64InlineClosureFacts.header)
    (primitives := basePrimitives) {} { targets := [coveredFieldTarget runtime] }
    fieldDeclarations (fieldOfCallee runtime) fun _ => 0

/-- `fieldOfDecCode` passes `checkCoveredBody` on the owned local `p.4` at the call check
`fieldOfCoveredCall` (evaluated by the kernel): the call of `field` borrows `p.4`, so it consumes
no owned local and its result `_x.5` becomes owned; then the `dec p.4` consumes `p.4`, and the
return of `_x.5`. -/
theorem fieldOfDec_checked (runtime : Concrete.Runtime.Interface) :
    checkCoveredBody (fieldOfCallee runtime).directContext (fieldOfCoveredCall runtime) 3 0
      [uniqFVarId 4] fieldOfDecCode = true := by
  validate_rfl

/-- **`fieldOfDecCode` is covered through the check with calls.** `fieldOfDecCode`, a call
followed by a `dec` of its argument, passes `checkCoveredBody` with the call check of a call table
(`fieldOfDec_checked`), whose calls are `CoveredCallsChecked` at the covered signatures
(`BodyModule.coveredCallsChecked`: the call table has the functions of the signatures, and the
declarations of the module are the callees' by `field_coveredModule`). So it is `CoveredRunReady`
on `p.4` (`checkCoveredBody_sound`) at the runtime with the reference-count rules, from the header
certificates of the inline header, from every final headroom to itself, for every base runtime
whose extension has the constructor and scalar-store rules (`constructorLayer`, `setterLayer`) and
caller frame: the statement of
`fieldOfDec_coveredRunReady` at `finalHeadroom ≤ finalHeadroom`,
without a hand-built derivation. -/
theorem fieldOfDec_checkedCoveredRunReady (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat) :
    CoveredRunReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection closedPrimitives
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).declaration.type
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).lowered.function
      (coveredSignatures (RefCountRuntimeLayer.extend base)) frame finalHeadroom finalHeadroom
      [uniqFVarId 4] fieldOfDecCode := by
  obtain ⟨decrementHeader⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨incrementHeader⟩ := CertiLean.EndToEnd.inlineOwnershipHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  have calls :
      CoveredCallsChecked (fieldOfCallee (RefCountRuntimeLayer.extend base)).directContext
        (fieldOfCallee (RefCountRuntimeLayer.extend base)).lowered.function
        (coveredSignatures (RefCountRuntimeLayer.extend base))
        (fieldOfCoveredCall (RefCountRuntimeLayer.extend base)) :=
    BodyModule.coveredCallsChecked (fun _ _ found => found)
      (field_coveredModule (RefCountRuntimeLayer.extend base)).declaration_eq
      fun name _ signature_eq => by
        by_cases isField : name = `CertiLean.EndToEnd.FieldOf.field
        · subst isField
          rw [coveredSignatures_field] at signature_eq
          cases signature_eq
          rfl
        · rw [coveredSignatures_eq_none _ isField] at signature_eq
          cases signature_eq
  exact checkCoveredBody_sound (budget := 0) (RefCountRuntimeLayer.includes_extend base)
    ⟨fun step => step, fun step => step⟩ incrementHeader decrementHeader
    ⟨rfl, emittedProgram, checked_composites,
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
        CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨⟨_, rfl⟩, fun _ _ _ _ evaluation => evaluation,
      CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
    ⟨constructorLayer, inlineObjectSetHeader, setterLayer,
      ⟨ScalarSetters.ofInlineBuild CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩, rfl⟩ calls
    finalHeadroom
    (.letDecl (.decrement (.return
      (fieldOfCallee (RefCountRuntimeLayer.extend base)).returnTypesReady.letDecl_next.returned)))
    (fieldOfDec_checked (RefCountRuntimeLayer.extend base))

/-- With `p.4` not owned, as `fieldOf` has it, `fieldOfDecCode` fails `checkCoveredBody` at the
same call check and fuel: the arguments of a covered call are owned locals, and the `dec p.4`
stays outside the covered route. -/
theorem fieldOfDec_borrowed_rejected (runtime : Concrete.Runtime.Interface) :
    checkCoveredBody (fieldOfCallee runtime).directContext (fieldOfCoveredCall runtime) 3 0 []
      fieldOfDecCode = false := by
  validate_rfl

end

#print axioms field_coveredCallRuns
#print axioms field_leafContract
#print axioms fieldOfDec_coveredRunReady
#print axioms fieldOfDec_countedReturnRecursive
#print axioms fieldOfDec_returns
#print axioms field_returning_of_imageArguments
#print axioms field_returnsCorrectly
#print axioms inlineObjectSetHeader
#print axioms fieldOfDecTail_coveredRunReady
#print axioms field_checkedCoveredRunReady
#print axioms byteField_checkedCoveredRunReady
#print axioms byteField_countedCallRunReady
#print axioms fieldOfDec_checked
#print axioms fieldOfDec_checkedCoveredRunReady
#print axioms fieldOfDec_borrowed_rejected

end CertiLeanTest.Heap.FieldOfCovered
