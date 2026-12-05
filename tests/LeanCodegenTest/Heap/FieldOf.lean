/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.FieldOf.Call
import LeanCodegen.Simulation.Concrete.Heap.CountedErase
import LeanCodegen.Simulation.Concrete.Heap.ModuleBoundary

/-!
# A counted module with a call: `fieldOf` calls `field`

The recorded module `EndToEnd.FieldOf` as a counted module (`CountedModule`) over the primitives
`basePrimitives` (`Source.Model.prims` with the partial applications at the arities of
`fieldDeclarations`), with the signatures `signatures`: `field` and `fieldOf`, each at cost `0`
and floor `0`.

* `field_countedCallRunReady`: the body of `field`, `let fst.2 := oproj[0] p.1; let _x.3 :=
  unbox fst.2; return _x.3`, is a counted run by the `projection`, `unbox` and `return`
  constructors of `CountedCallRunReady`.
* `fieldOf_countedCallRunReady`: the body of `fieldOf`, `let _x.5 := field p.4; return _x.5`, is a
  counted run by the `call` constructor at the signature of `field`, then `return`; the call `let`
  is the one that `BodyModule.checkCall` accepts by one kernel evaluation (`fieldOf_checkCall`).
* `fieldOf_countedModule`: the module is a `CountedModule`.
* `fieldOf_heapBoundary_of_closedCall`: `CountedModule.heapBoundary_of_closedCall` at `fieldOf`:
  from a caller whose `HeapBoundary` holds at `headroom`, the generated C function of `fieldOf`
  returns to the caller's frame and the `HeapBoundary` holds again at `headroom` (claim level (1):
  the closed calls of `Source.closedCall` over `Runtime.model basePrimitives`).
* `fieldOf_eraseRC_of_closedCall`: `CountedModule.eraseRC_of_closedCall` at `fieldOf`: a closed
  call of `fieldOf`, which calls `field`, is a closed call of the erased module with the same
  result (claim level (1)); the unbox of `basePrimitives` is `UnboxEvaluation` by definition.
* `pairArguments m n`: the pair `(m, n)` of `UInt32` as arguments placed by a heap image
  (`ImageArguments`), and `fieldOf_heapBoundary_of_imageArguments`:
  `CountedModule.heapBoundary_of_imageArguments` at `fieldOf` on it, for every pair and every
  initial memory, with the parameter types, floors and casts discharged (`pairArguments_typed`,
  `pairArguments_casted`).
* `fieldOf_returning_of_imageArguments`: `CountedModule.returning_of_imageArguments` at `fieldOf`
  on the same placed pairs: at every call continuation the generated C function of `fieldOf`
  steps to a returning state with a value related to the closed call's result (claim level (1)).
-/

namespace LeanCodegenTest.Heap.FieldOf

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd.FieldOf

noncomputable section

/-- The primitives of the module before its calls are closed: `Source.Model.prims` with the
partial applications at the arities of `fieldDeclarations`. -/
abbrev basePrimitives : LeanCodegen.Runtime.Primitives :=
  LeanCodegen.Source.Model.prims.withPartialApply (GlobalInfo.ofDecls fieldDeclarations)

/-- The signature of `field`: cost 0 at floor 0. -/
def fieldSignature (runtime : Concrete.Runtime.Interface) :
    CountedSignature programCertificate checked runtime where
  callee := fieldCallee runtime
  baseContext_eq := rfl
  cost := 0
  floor := fun _ => 0

/-- The signature of `fieldOf`: cost 0 at floor 0. -/
def fieldOfSignature (runtime : Concrete.Runtime.Interface) :
    CountedSignature programCertificate checked runtime where
  callee := fieldOfCallee runtime
  baseContext_eq := rfl
  cost := 0
  floor := fun _ => 0

/-- The signatures of the module: `field` and `fieldOf`, and no other name. -/
def signatures (runtime : Concrete.Runtime.Interface) (name : Name) :
    Option (CountedSignature programCertificate checked runtime) :=
  if name = `LeanCodegen.EndToEnd.FieldOf.field then some (fieldSignature runtime)
  else if name = `LeanCodegen.EndToEnd.FieldOf.fieldOf then some (fieldOfSignature runtime)
  else none

/-- The body of `field` is a counted run at floor 0: the projection, the `UInt32` unbox and the
return. -/
theorem field_countedCallRunReady (runtime : Concrete.Runtime.Interface) (headroom : Nat) :
    CountedCallRunReady programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee runtime).directContext (fieldCallee runtime).declaration.type
      (fieldCallee runtime).lowered.function (signatures runtime) headroom (headroom + 0)
      (fun _ => 0) (fieldCallee runtime).code :=
  .projection rfl emittedProgram checked_composites rfl rfl rfl
    (.unbox rfl emittedProgram prims_withPartialApply_boxingRefinement rfl rfl rfl
      (.return (uniqFVarId 3)
        (fieldCallee runtime).returnTypesReady.letDecl_next.letDecl_next.returned
        (Nat.le_refl _)))

/-- `signatures` at `field`. -/
theorem signatures_field (runtime : Concrete.Runtime.Interface) :
    signatures runtime `LeanCodegen.EndToEnd.FieldOf.field = some (fieldSignature runtime) :=
  ite_eq_left rfl

/-- `signatures` at `fieldOf`. -/
theorem signatures_fieldOf (runtime : Concrete.Runtime.Interface) :
    signatures runtime `LeanCodegen.EndToEnd.FieldOf.fieldOf = some (fieldOfSignature runtime) :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

/-- `signatures` at every name other than `field` and `fieldOf`. -/
theorem signatures_eq_none (runtime : Concrete.Runtime.Interface) {name : Name}
    (notField : name ≠ `LeanCodegen.EndToEnd.FieldOf.field)
    (notFieldOf : name ≠ `LeanCodegen.EndToEnd.FieldOf.fieldOf) :
    signatures runtime name = none :=
  (ite_eq_right notField).trans (ite_eq_right notFieldOf)

/-- `requireFunction` resolves `field` in the context of `fieldOf` to an ordinary call. -/
theorem fieldOf_requireField_ordinary {info : Direct.FunctionInfo}
    (required :
      Direct.requireFunction fieldOfContext `LeanCodegen.EndToEnd.FieldOf.field = .ok info) :
    info.callMode = .ordinary := by
  have computed :
      Direct.requireFunction fieldOfContext `LeanCodegen.EndToEnd.FieldOf.field =
        .ok (EndToEnd.okValue
          (Direct.requireFunction fieldOfContext `LeanCodegen.EndToEnd.FieldOf.field)
          (by decide +kernel)) :=
    EndToEnd.eq_okValue _ _
  have mode :
      (EndToEnd.okValue
          (Direct.requireFunction fieldOfContext `LeanCodegen.EndToEnd.FieldOf.field)
          (by decide +kernel)).callMode = .ordinary := by
    kernel_rfl
  rw [computed] at required
  cases required
  exact mode

/-- The result type of `field` is the type of the call `let` of `fieldOf`. -/
theorem fieldDeclaration_type : fieldDeclaration.type = fieldCallLet.type := by
  kernel_rfl

/-- The call table of `fieldOf`: the target `field`, at the lowered function of `field`. -/
def fieldTarget (runtime : Concrete.Runtime.Interface) :
    CallTarget checked (CountedSignature.functions (signatures runtime)) :=
  CallTarget.ofLookup `LeanCodegen.EndToEnd.FieldOf.field fieldIdentifier
    fieldLowered.function (by simp [CountedSignature.functions, signatures]; rfl) lookup_field
    (definitionNamesNodup_of programCertificate checked_input)

/-- `BodyModule.checkCall` accepts the call `let` of `fieldOf` at the target `field`, by one
kernel evaluation. -/
theorem fieldOf_checkCall (runtime : Concrete.Runtime.Interface) :
    BodyModule.checkCall (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
      (runtimeHeader := EndToEnd.Config.lp64InlineClosureFacts.header)
      (primitives := basePrimitives) {} { targets := [fieldTarget runtime] } fieldDeclarations
      (fieldOfCallee runtime) 0 fieldCallLet (.return (uniqFVarId 5)) = true := by
  validate_rfl

/-- The body of `fieldOf` is a counted run with calls at floor 0: the call of `field`, then the
return. -/
theorem fieldOf_countedCallRunReady (runtime : Concrete.Runtime.Interface) (headroom : Nat) :
    CountedCallRunReady programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldOfCallee runtime).directContext (fieldOfCallee runtime).declaration.type
      (fieldOfCallee runtime).lowered.function (signatures runtime) headroom (headroom + 0)
      (fun _ => 0) (fieldOfCallee runtime).code := by
  refine BodyModule.checkCall_elim (fieldOf_checkCall runtime) ?_ ?_
  · intro call parametersChecked _ _
    have name_eq : call.name = `LeanCodegen.EndToEnd.FieldOf.field :=
      ((LetValue.fap.inj call.value_eq).1).symm
    have arguments_eq : call.arguments = #[.fvar (uniqFVarId 4)] :=
      ((LetValue.fap.inj call.value_eq).2).symm
    have signature_eq : signatures runtime call.name = some (fieldSignature runtime) := by
      rw [name_eq]
      exact signatures_field runtime
    refine .call call (BodyModule.checkCall_isTailCall_eq_false (fieldOf_checkCall runtime))
      signature_eq ?_ ?_ rfl ?_ ?_
      (.return (uniqFVarId 5)
        (fieldOfCallee runtime).returnTypesReady.letDecl_next.returned (Nat.le_refl _))
    · rw [arguments_eq]
      show 1 = fieldDeclaration.params.size
      rw [fieldParams_eq]
      rfl
    · intro ⟨argument, parameter⟩ member
      have first := (List.of_mem_zip member).1
      rw [arguments_eq] at first
      have argument_eq : argument = .fvar (uniqFVarId 4) := by
        simpa using first
      exact ⟨_, argument_eq, Nat.zero_le _⟩
    · exact CallParameterTypes.of_checkModule parametersChecked fieldDeclaration
        (List.Mem.head _) (fieldDeclaration_name.trans name_eq.symm)
    · intro result typed
      have type_eq : (fieldSignature runtime).callee.declaration.type = fieldCallLet.type :=
        fieldDeclaration_type
      rw [type_eq] at typed
      exact typed
  · intro call _ _ _ _
    have name_eq : call.name = `LeanCodegen.EndToEnd.FieldOf.field :=
      ((LetValue.fap.inj call.value_eq).1).symm
    have required := call.infoRequired
    rw [name_eq] at required
    have ordinary := fieldOf_requireField_ordinary required
    rw [call.callMode] at ordinary
    cases ordinary

/-- A name without a Clight function in `functions` is neither `field` nor `fieldOf`. -/
theorem names_of_functions_eq_none {name : Name} (unmapped : functions name = none) :
    name ≠ `LeanCodegen.EndToEnd.FieldOf.field ∧
      name ≠ `LeanCodegen.EndToEnd.FieldOf.fieldOf := by
  constructor
  · intro isField
    subst isField
    rw [functions, ite_eq_left rfl] at unmapped
    cases unmapped
  · intro isFieldOf
    subst isFieldOf
    rw [functions, ite_eq_right (by decide), ite_eq_left rfl] at unmapped
    cases unmapped

/-- **`EndToEnd.FieldOf` is a counted module with a call.** For every runtime interface, at the
projection identifiers of the generated-main inline header, over `basePrimitives`, the module
`fieldDeclarations` with the signatures `signatures` (`field` and `fieldOf`, cost 0, floor 0) is a
`CountedModule`: the body of `field` is a counted run without calls and the body of `fieldOf` a
counted run whose call `let` is the `call` constructor of `CountedCallRunReady` at the signature
of `field`. -/
theorem fieldOf_countedModule (runtime : Concrete.Runtime.Interface) :
    CountedModule (certified := programCertificate) (program := checked) (runtime := runtime)
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives fieldDeclarations
      (signatures runtime) where
  input_eq := checked_input
  declaration_eq name signature signature_eq d member name_eq := by
    simp only [fieldDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [fieldDeclaration_name] at name_eq
      subst name_eq
      rw [signatures_field] at signature_eq
      cases signature_eq
      rfl
    · rw [fieldOfDeclaration_name] at name_eq
      subst name_eq
      rw [signatures_fieldOf] at signature_eq
      cases signature_eq
      rfl
  primitive name _ _ _ _ call := by
    have unmapped : functions name = none :=
      LeanCodegen.Source.Model.Prim.eq_none (by decide +kernel) call
    obtain ⟨notField, notFieldOf⟩ := names_of_functions_eq_none unmapped
    exact signatures_eq_none runtime notField notFieldOf
  ready name signature signature_eq headroom := by
    by_cases isField : name = `LeanCodegen.EndToEnd.FieldOf.field
    · subst isField
      rw [signatures_field] at signature_eq
      cases signature_eq
      exact field_countedCallRunReady runtime headroom
    · by_cases isFieldOf : name = `LeanCodegen.EndToEnd.FieldOf.fieldOf
      · subst isFieldOf
        rw [signatures_fieldOf] at signature_eq
        cases signature_eq
        exact fieldOf_countedCallRunReady runtime headroom
      · rw [signatures_eq_none runtime isField isFieldOf] at signature_eq
        cases signature_eq

/-- **The heap boundary across a closed call of `fieldOf`.** For every runtime interface, every
closed call (`Source.closedCall` over `Runtime.model basePrimitives`, claim level (1)) of `fieldOf`
in `fieldDeclarations` on typed arguments, and every caller state whose `HeapBoundary` holds at
`headroom`, with the reserved blocks valid and the C arguments related and cast to the parameter
types of the lowered `fieldOf`: the call of the generated C function of `fieldOf`, which calls the
one of `field`, steps back to the caller's frame with the result in `temporary`, the block world
extends, the reserved blocks are kept, the `HeapBoundary` of the final state holds at `headroom`
(the cost is 0), the C result is related to the source result, and the source result has the
generated type of the result type of `fieldOf`. -/
theorem fieldOf_heapBoundary_of_closedCall (runtime : Concrete.Runtime.Interface)
    {arguments : List LeanCodegen.Runtime.Value} {state finalState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (call :
      LeanCodegen.Source.closedCall (rt := LeanCodegen.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call LeanCodegen.Source.Model.enter
        LeanCodegen.Source.Model.leave `LeanCodegen.EndToEnd.FieldOf.fieldOf arguments state
        finalState result)
    (typed : ParametersTyped fieldOfDeclaration.params.toList arguments)
    {headroom : Nat} {reserved : _} {shapes : _} {allocation : _} {memory : _} {argumentValues : _}
    {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {continuation : ClightSemantics.Continuation (clightModel checked runtime)}
    {temporary : Clight.Ident}
    (boundary :
      LeanCodegen.Simulation.Concrete.Heap.HeapBoundary
        Program.GeneratedMainInlineHeader.identifiers.projection reserved shapes headroom allocation
        state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted checked runtime memory
        (fieldOfLowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel checked runtime) (Clight1FunctionEntry checked runtime)
        (.calling (.internal fieldOfLowered.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      LeanCodegen.Simulation.Concrete.Heap.HeapBoundary
        Program.GeneratedMainInlineHeader.identifiers.projection reserved shapes headroom
        finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result fieldOfDeclaration.type :=
  (fieldOf_countedModule runtime).heapBoundary_of_closedCall (signatures_fieldOf runtime) call
    typed (ParametersAtLeast.zero _ _ _) boundary valid related casted

/-- **The erased module across a closed call of `fieldOf`.** For every runtime interface (which
fixes the counted module, not the statement), every closed call (`Source.closedCall` over
`Runtime.model basePrimitives`, claim level (1)) of `fieldOf` in `fieldDeclarations` from `state`
to `finalState` with `result` is matched by a closed call of `fieldOf` in the erased module
`fieldDeclarations.map Source.eraseRCDecl` from `state` with `result`, to a state that
`finalState` is up to counts and freed objects (`State.CountErasure`). -/
theorem fieldOf_eraseRC_of_closedCall (runtime : Concrete.Runtime.Interface)
    {arguments : List LeanCodegen.Runtime.Value} {state finalState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (call :
      LeanCodegen.Source.closedCall (rt := LeanCodegen.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call LeanCodegen.Source.Model.enter
        LeanCodegen.Source.Model.leave `LeanCodegen.EndToEnd.FieldOf.fieldOf arguments state
        finalState result) :
    ∃ erasedFinal,
      LeanCodegen.Source.closedCall (rt := LeanCodegen.Runtime.model basePrimitives)
          (fieldDeclarations.map LeanCodegen.Source.eraseRCDecl) basePrimitives.call
          LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave
          `LeanCodegen.EndToEnd.FieldOf.fieldOf arguments state erasedFinal result ∧
        finalState.CountErasure erasedFinal :=
  (fieldOf_countedModule runtime).eraseRC_of_closedCall rfl (signatures_fieldOf runtime) call
    (LeanCodegen.Runtime.State.CountErasure.refl state)

/-- The argument of `fieldOf` on the pair `(m, n)`: the image of the pair, a constructor with tag 0
and the object fields `lean_box(m)` and `lean_box(n)`, and the reference to it. -/
def pairArguments (m n : UInt32) : ImageArguments where
  image := [⟨0, [.tagged m.toNat, .tagged n.toNat]⟩]
  values := [.ref 0]
  wellFormed := by
    have mBound := m.toNat_lt
    have nBound := n.toNat_lt
    simp [HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, LeanCodegen.Runtime.smallNatBound,
      LeanCodegen.RuntimeLimits.lean64] <;>
      omega
  valuesWellFormed := by simp [ImageValue.WellFormed]

/-- The reference to the placed pair has the parameter type of `fieldOf` (a helper, no claim
level). -/
theorem pairArguments_typed : ParametersTyped fieldOfDeclaration.params.toList [.heap 0] := by
  rw [fieldOfParams_eq]
  exact
    .cons
      (.heap _ _ (show Direct.ofImpureType LeanCodegen.EndToEnd.obj =
          .ok Surface.CType.leanObjectPointer by kernel_rfl))
      .nil

/-- The pointer to the placed pair is fixed by the cast to the parameter type of the generated
function of `fieldOf` (a helper, no claim level). -/
theorem pairArguments_casted (runtime : Concrete.Runtime.Interface) (m n : UInt32)
    (initialMemory : Memory.State) :
    ArgumentsCasted checked runtime ((pairArguments m n).image.target initialMemory).1
      (fieldOfLowered.function.parameters.map Prod.snd)
      [.pointer initialMemory.nextBlock Offset.zero] := by
  rw [fieldOfLowered_parameters]
  exact
    .cons
      (Scalar.cast_canonical (Memory.scalarContext checked.composites)
        (memory := ((pairArguments m n).image.target initialMemory).1)
        (show Scalar.CanonicalFor LeanCodegen.EndToEnd.objectType
            (.pointer initialMemory.nextBlock Offset.zero) from trivial))
      .nil

/-- **`fieldOf` on a placed pair (claim level 1).** For every runtime interface, every pair
`(m, n)` of `UInt32` placed by `pairArguments m n` in any initial memory, and every headroom with
`1 + headroom < 2 ^ 31`: some world carries the `HeapBoundary` of the source state of the pair in
the placed memory, and every closed call (`Source.closedCall` over `Runtime.model basePrimitives`)
of `fieldOf` on the reference to the pair from that state is matched, from every caller frame, by
the call of the generated C function of `fieldOf` on the pointer to the pair's block: it steps back
to the caller's frame, the block world extends, the `HeapBoundary` of the final state holds at
`headroom`, the C result is related to the source result, and the source result has the generated
type of the result type of `fieldOf` (`CountedModule.heapBoundary_of_imageArguments`). -/
theorem fieldOf_heapBoundary_of_imageArguments (runtime : Concrete.Runtime.Interface)
    (m n : UInt32) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      LeanCodegen.Simulation.Concrete.Heap.HeapBoundary
          Program.GeneratedMainInlineHeader.identifiers.projection (LocalBlock HeapImage.noLocals)
          (fun _ => none) headroom allocation (pairArguments m n).image.source
          ((pairArguments m n).image.target initialMemory).1 ∧
        ∀ {finalState : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value},
          LeanCodegen.Source.closedCall (rt := LeanCodegen.Runtime.model basePrimitives)
              fieldDeclarations basePrimitives.call LeanCodegen.Source.Model.enter
              LeanCodegen.Source.Model.leave `LeanCodegen.EndToEnd.FieldOf.fieldOf [.heap 0]
              (pairArguments m n).image.source finalState result →
          ∀ (caller : Clight.Function)
            (callerLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime))
            (callerTemps : ClightSemantics.TempEnvironment (clightModel checked runtime))
            (continuation : ClightSemantics.Continuation (clightModel checked runtime))
            (temporary : Clight.Ident),
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel checked runtime)
                (Clight1FunctionEntry checked runtime)
                (.calling (.internal fieldOfLowered.function)
                  [.pointer initialMemory.nextBlock Offset.zero]
                  (.call (some temporary) caller callerLocals callerTemps continuation)
                  ((pairArguments m n).image.target initialMemory).1)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              allocation.Extends finalAllocation ∧
              LeanCodegen.Simulation.Concrete.Heap.HeapBoundary
                Program.GeneratedMainInlineHeader.identifiers.projection
                (LocalBlock HeapImage.noLocals) (fun _ => none) headroom finalAllocation finalState
                finalMemory ∧
              finalAllocation.ValueRelation result resultValue ∧
              GeneratedValueType result fieldOfDeclaration.type :=
  (fieldOf_countedModule runtime).heapBoundary_of_imageArguments (signatures_fieldOf runtime)
    (pairArguments m n) initialMemory room pairArguments_typed (ParametersAtLeast.zero _ _ _)
    (pairArguments_casted runtime m n initialMemory)

/-- **`fieldOf` on a placed pair returns at the top level (claim level 1).** For every runtime
interface, every pair `(m, n)` of `UInt32` placed by `pairArguments m n` in any initial memory, and
every headroom with `1 + headroom < 2 ^ 31`: some world carries the `HeapBoundary` of the source
state of the pair in the placed memory, and every closed call (`Source.closedCall` over
`Runtime.model basePrimitives`) of `fieldOf` on the reference to the pair from that state is
matched, at every call continuation, by the call of the generated C function of `fieldOf` on the
pointer to the pair's block: it steps to a state that returns, to the call continuation, a value
related to the source result in a world extending the first
(`CountedModule.returning_of_imageArguments`). -/
theorem fieldOf_returning_of_imageArguments (runtime : Concrete.Runtime.Interface)
    (m n : UInt32) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      LeanCodegen.Simulation.Concrete.Heap.HeapBoundary
          Program.GeneratedMainInlineHeader.identifiers.projection (LocalBlock HeapImage.noLocals)
          (fun _ => none) headroom allocation (pairArguments m n).image.source
          ((pairArguments m n).image.target initialMemory).1 ∧
        ∀ {finalState : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value},
          LeanCodegen.Source.closedCall (rt := LeanCodegen.Runtime.model basePrimitives)
              fieldDeclarations basePrimitives.call LeanCodegen.Source.Model.enter
              LeanCodegen.Source.Model.leave `LeanCodegen.EndToEnd.FieldOf.fieldOf [.heap 0]
              (pairArguments m n).image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel checked runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel checked runtime)
                  (Clight1FunctionEntry checked runtime)
                  (.calling (.internal fieldOfLowered.function)
                    [.pointer initialMemory.nextBlock Offset.zero] continuation
                    ((pairArguments m n).image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  (fieldOf_countedModule runtime).returning_of_imageArguments (signatures_fieldOf runtime)
    (pairArguments m n) initialMemory room pairArguments_typed (ParametersAtLeast.zero _ _ _)
    (pairArguments_casted runtime m n initialMemory)

end

#print axioms fieldOf_countedModule
#print axioms fieldOf_heapBoundary_of_closedCall
#print axioms fieldOf_eraseRC_of_closedCall
#print axioms fieldOf_heapBoundary_of_imageArguments
#print axioms fieldOf_returning_of_imageArguments

end LeanCodegenTest.Heap.FieldOf
