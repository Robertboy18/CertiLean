/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.FreeRun
public import CertiLean.Simulation.Concrete.Body.Scalar.Member
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedValidate
public import CertiLean.Simulation.Contract.Route

import all Lean.Compiler.LCNF.Basic

/-!
# The scalar heap relation after a step

`ScalarHeapReady` (every source constructor object has its `size_t` and scalar areas related in the
block its address maps to) survives the write of a source local with the assignment of a local block
(`ScalarHeapReady.write_of_assignLocation`, Body/Scalar/Shaped.lean), the release of blocks that the
world avoids (`ScalarHeapReady.freeList`) and the allocation of a constructor object with no
`size_t` and no scalar area (`ScalarHeapReady.allocateConstructor`). It does not survive the
allocation of a constructor object with such an area: the new source object has zero bytes there
while its block is not written yet.

`ScalarHeapSince base` is the form with every law of `TieKeeps` (`ScalarHeapSince.keeps`): the
addresses of the heap `base` stay allocated, and `ScalarHeapReady` holds as soon as every object
at an address outside `base` has no `size_t` and no scalar area (`FreshScalarFree base`). It holds
at every state with `ScalarHeapReady` for `base` its heap (`ScalarHeapReady.since`), and gives
`ScalarHeapReady` back at every state whose new objects have no such area (`ScalarHeapSince.ready`;
`FreshScalarFree.refl`: a heap has none over itself; `ScalarFree` and `FreshScalarFree` are in
Body/Scalar/FreeRun.lean).

`BodyModule.sinceRecursive` is the framed simulation of a body with scalar field reads that passes
`BodyModule.validateScalarShaped` and whose `shaped` parts pass `ContractLine.check`
(`ScalarShapedWitness.contractLine`), from the entry premises `ScalarHeapSince base` and
`ScalarHeapReady`, with `ResultRelationAt (ScalarHeapSince base)` at its returns: the relation
after the body that the caller of a call runs on. Its calls refine under `ScalarHeapSince base` at
the extern links of the header (`ScalarHeapSince.callsRefineAt_externLinks`).
`BodyModule.sinceCallRun` is the call of such a function: a `ClightCallRunAt (ScalarHeapSince
state.heap)` from the caller's state `state` to the state after the return.
`BodyModule.heapReadyCallRun` is that call from and to `ScalarHeapReady` when the body allocates no
object with a scalar area (`Exec.scalarFreeKept`, Body/Scalar/FreeRun.lean): a `FundefCallRunWith
ScalarHeapReady ScalarHeapReady`. At the empty shape and claim contexts every closed call of a
module over the modeled externs keeps the field invariant (`fieldInvariant_closeCallsAt_empty`),
the premise `kept` of `ScalarShapedReadyWith.memberLetCall`.

`BodyModule.memberCallRefines` is the claim of a member whose body passes the checks of
`heapReadyCallRun`, from and to `ScalarHeapReady` (`MemberCallRefines ScalarHeapReady`): the
claim `refines` of `BodyModule.checkMemberLet_sound` (Body/Scalar/Member.lean). All results hold
for every program.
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
open CertiLean.EmitC.Simulation
open CertiLean.Source.Ownership.Invariant (LetsHold)
open CertiLean.Simulation.Concrete.Heap (ClaimContext FieldInvariant ShapeContext)

/-- **Closed calls keep the empty field invariant**: at the empty shape and claim contexts the
field invariant is the heap below `next` (the shapes `none` and the empty claims hold of every
value), which every closed call of a module over the modeled externs keeps
(`closeCallsAt_heapBelowNext`). It is the premise `kept` of `ScalarShapedReadyWith.memberLetCall` at
those contexts and the primitives `Source.Model.prims.withPartialApply globals`, for every module
and call. -/
theorem fieldInvariant_closeCallsAt_empty {globals : GlobalInfo} {P : List (Decl .impure)}
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called :
      (Source.Model.prims.closeCallsAt globals P).call name values state finalState result)
    (holds : FieldInvariant (fun _ => none) (fun _ => []) state) :
    FieldInvariant (fun _ => none) (fun _ => []) finalState :=
  ⟨⟨closeCallsAt_heapBelowNext called holds.heapInvariant.heapBelowNext,
      fun _ _ _ => CertiLean.Simulation.Concrete.Heap.Shaped.none _ _⟩,
    fun _ _ _ _ _ member => nomatch member⟩

/-- `ScalarHeapReady` survives the release of blocks of `reserved`, which the world avoids. -/
theorem ScalarHeapReady.freeList
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (ready : ScalarHeapReady allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    ScalarHeapReady allocation state freed := by
  unfold ScalarHeapReady at ready ⊢
  intro address object objectFields usizeFields scalarBytes found payload
  exact (ready address object objectFields usizeFields scalarBytes found payload).ofAgreesAt
    (memory.freeList_agreesAt_of_blocks_ne
      (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
        (by rw [equal]; exact freedReserved range member)) freedEquation)

/-- `ScalarHeapReady` survives the allocation of a constructor object without a `size_t` or scalar
area and the write of a source local, at every later world and every memory that keeps the block of
each allocated source address: the new object's relation is vacuous. -/
theorem ScalarHeapReady.allocateConstructor
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {info : CtorInfo}
    {fields : List CertiLean.Runtime.Value} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (usize : info.usize = 0) (ssize : info.ssize = 0)
    (ready : ScalarHeapReady allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    ScalarHeapReady laterAllocation
      ((state.allocateConstructor info fields).1.write fvarId value) laterMemory := by
  unfold ScalarHeapReady at ready ⊢
  intro address object objectFields usizeFields scalarBytes found payload
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    simp [CertiLean.Runtime.HeapObject.initialConstructor, usize, ssize] at payload
    obtain ⟨-, rfl, rfl⟩ := payload
    exact ⟨fun _ _ none => by simp at none, fun _ _ none => by simp at none⟩
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact (ready address object objectFields usizeFields scalarBytes old payload).ofAgreesAt
      (agrees old)

/-- `ScalarHeapSince base allocation state memory`: every address of `base` is allocated in the
heap of `state` (`kept`), and `ScalarHeapReady allocation state memory` holds when every object of
that heap outside `base` is `ScalarFree` (`ready`). -/
structure ScalarHeapSince (base : CertiLean.Runtime.Heap) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop where
  /-- Every address of `base` is allocated in `state`. -/
  kept : ∀ address, base address ≠ none → state.heap address ≠ none
  /-- `ScalarHeapReady` holds when every object outside `base` is `ScalarFree`. -/
  ready : FreshScalarFree base state.heap → ScalarHeapReady allocation state memory

/-- `ScalarHeapReady` at a state is `ScalarHeapSince` its heap. -/
theorem ScalarHeapReady.since {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (ready : ScalarHeapReady allocation state memory) :
    ScalarHeapSince state.heap allocation state memory :=
  ⟨fun _ present => present, fun _ => ready⟩

/-- `ScalarHeapSince base` survives target-only activity that preserves every existing block
(`ScalarHeapReady.keepsPreserveTarget`). -/
theorem ScalarHeapSince.keepsPreserveTarget (base : CertiLean.Runtime.Heap) :
    KeepsPreserveTarget (ScalarHeapSince base) :=
  fun relation extension preserved since =>
    ⟨since.kept, fun fresh =>
      ScalarHeapReady.keepsPreserveTarget relation extension preserved (since.ready fresh)⟩

/-- `ScalarHeapSince base` survives a `let` run as a call that keeps the heap and an assignment
into a local block (`ScalarHeapReady.keepsLetAssign`). -/
theorem ScalarHeapSince.keepsLetAssign (base : CertiLean.Runtime.Heap) :
    KeepsLetAssign (ScalarHeapSince base) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ relation laterRelation heap_eq extension preservation
    lookup assignment since
  refine ⟨fun address present => ?_, fun fresh => ?_⟩
  · rw [heap_eq]
    exact since.kept address present
  · exact ScalarHeapReady.keepsLetAssign relation laterRelation heap_eq extension preservation
      lookup assignment (since.ready (by rw [← heap_eq]; exact fresh))

/-- `ScalarHeapSince base` has the laws of `TieKeeps`: target steps keep it
(`ScalarHeapSince.keepsPreserveTarget`), local writes and releases keep the heap
(`ScalarHeapReady.write_of_assignLocation`, `ScalarHeapReady.freeList`), and after the allocation
of a constructor object at the fresh address `state.next` (outside `base`, whose addresses are
allocated below it) the hypothesis `FreshScalarFree` makes the new object `ScalarFree`, so its
`size_t` and scalar areas are empty (`ScalarHeapReady.allocateConstructor`). -/
theorem ScalarHeapSince.keeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (base : CertiLean.Runtime.Heap) : TieKeeps projectionIds (ScalarHeapSince base) where
  preserve := fun _ _ _ _ _ _ since relation extension preserved =>
    ScalarHeapSince.keepsPreserveTarget base relation extension preserved since
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ since laterRelation lookup assignment =>
    ⟨since.kept, fun fresh =>
      (since.ready fresh).write_of_assignLocation laterRelation lookup assignment⟩
  freeList := fun _ _ _ _ _ _ since relation freedReserved freedEquation =>
    ⟨since.kept, fun fresh => (since.ready fresh).freeList relation freedReserved freedEquation⟩
  heap := fun _ _ _ _ since same => by
    obtain ⟨kept, ready⟩ := since
    refine ⟨fun address present => ?_, fun fresh => ?_⟩
    · rw [same]
      exact kept address present
    · unfold ScalarHeapReady
      rw [same]
      exact ready (by rw [← same]; exact fresh)
  allocateConstructor := fun _ _ _ state _ _ info fields _ _ since relation extension agrees => by
    have unused : state.heap state.next = none := by
      cases found : state.heap state.next with
      | none => rfl
      | some object =>
        exact absurd (relation.sourceWellFormed.heapBelowNext _ object found) (Nat.lt_irrefl _)
    have outside : base state.next = none := by
      cases present : base state.next with
      | none => rfl
      | some _ => exact absurd unused (since.kept _ (by simp [present]))
    refine ⟨fun address present => ?_, fun fresh => ?_⟩
    · by_cases fresh : address = state.next
      · subst fresh
        simp [CertiLean.Runtime.State.allocateConstructor_lookup]
      · rw [CertiLean.Runtime.State.write_heap, CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh]
        exact since.kept address present
    · have areas := fresh state.next _
        (by
          rw [CertiLean.Runtime.State.write_heap,
            CertiLean.Runtime.State.allocateConstructor_lookup])
        outside fields _ _ rfl
      simp only [List.replicate_eq_nil_iff] at areas
      refine ScalarHeapReady.allocateConstructor areas.1 areas.2
        (since.ready fun address object found missing => fresh address object ?_ missing)
        relation extension fun _ _ found => (agrees found).agrees _ rfl
      have different : address ≠ state.next := fun equal => by
        rw [equal, unused] at found
        cases found
      rw [CertiLean.Runtime.State.write_heap, CertiLean.Runtime.State.allocateConstructor,
        CertiLean.Runtime.State.allocate_preserves_lookup state _ address different]
      exact found

/-- Both entry premises of a body with scalar field reads after a call, `ScalarHeapSince base` and
`ScalarHeapReady`, survive a `let` run as a call with an assignment into a local block and
target-only activity that preserves every existing block. -/
theorem ScalarHeapSince.keepsBoth (base : CertiLean.Runtime.Heap) :
    (∀ premise ∈ [ScalarHeapSince base, ScalarHeapReady], KeepsLetAssign premise) ∧
      ∀ premise ∈ [ScalarHeapSince base, ScalarHeapReady], KeepsPreserveTarget premise := by
  refine ⟨fun premise member => ?_, fun premise member => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl
  · exact ScalarHeapSince.keepsLetAssign base
  · exact ScalarHeapReady.keepsLetAssign
  · exact ScalarHeapSince.keepsPreserveTarget base
  · exact ScalarHeapReady.keepsPreserveTarget

/-- The header-row and conversion externs refine under `ScalarHeapSince base`: the `keeps` premise
of `Header.callsRefineAt_externLinks` is `ScalarHeapSince.keepsPreserveTarget base`. -/
theorem ScalarHeapSince.callsRefineAt_externLinks
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) (base : CertiLean.Runtime.Heap) :
    CallsRefineAt (ScalarHeapSince base) program runtime projectionIds P
      (fun name => links.lookup name) Source.Model.prim :=
  Header.callsRefineAt_externLinks certified program checkedProgramInput header runtime
    projectionIds linked undeclared
    fun _ _ _ _ _ _ relation since extension preserved =>
      ScalarHeapSince.keepsPreserveTarget base relation extension preserved since

mutual

/-- `witness.contractLine excluded checked code`: every `shaped` node of the witness `witness` of
`code` is a `body` node whose part of `code` passes `ContractLine.check excluded checked`, and every
other node is at a part of `code` of its shape (a `let` for `projection` and `objectProjection`, a
`cases` for `objectTag` and `scalarCases`, with one witness per alternative); a witness with a
`memberLet`, `memberTail`, `scalarLiteral` or `externCall` node does not pass. -/
def ScalarShapedWitness.contractLine (excluded : List Name) (checked : List (Decl .impure)) :
    ScalarShapedWitness → Code .impure → Bool
  | .shaped witness, code =>
      match witness with
      | .body _ => ContractLine.check excluded checked code
      | _ => false
  | .objectTag arms, code =>
      match code with
      | .cases (.mk _ _ _ alternatives) =>
          ScalarShapedWitness.contractLineArms excluded checked arms alternatives.toList
      | _ => false
  | .projection next, code =>
      match code with
      | .let _ rest => ScalarShapedWitness.contractLine excluded checked next rest
      | _ => false
  | .objectProjection next, code =>
      match code with
      | .let _ rest => ScalarShapedWitness.contractLine excluded checked next rest
      | _ => false
  | .scalarCases arms, code =>
      match code with
      | .cases (.mk _ _ _ alternatives) =>
          ScalarShapedWitness.contractLineArms excluded checked arms alternatives.toList
      | _ => false
  | .memberLet _ _, _ | .memberTail _, _ => false
  | .scalarLiteral _, _ | .externCall _ _, _ => false
  | .naturalLiteral _, _ => false
  termination_by structural witness => witness

/-- `ScalarShapedWitness.contractLineArms excluded checked arms alternatives`: one witness of
`arms` for each alternative of `alternatives`, in order, and each passes
`ScalarShapedWitness.contractLine excluded checked`. -/
def ScalarShapedWitness.contractLineArms (excluded : List Name) (checked : List (Decl .impure)) :
    List ScalarShapedWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      ScalarShapedWitness.contractLine excluded checked arm alternative.getCode &&
        ScalarShapedWitness.contractLineArms excluded checked arms alternatives
  | _, _ => false
  termination_by structural arms => arms

end

section

open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime}
  {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext}
  {claims : CertiLean.Simulation.Concrete.Heap.ClaimContext}
  {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
  {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
  {getters : Option (PLift (GetterMembers program))} {calls : Option (ShapedCalls P primitives)}
  {memberCalls : Option (MemberCalls program runtime projectionIds P primitives claims false)}
  {externCalls :
    Option (PLift (CallsRefineAt ScalarHeapReady program runtime projectionIds P functions
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave)))}
  {excluded : List Name} {checked : List (Decl .impure)}

/-- A `body` witness of a `return` passes `ScalarShapedWitness.contractLine`. -/
theorem ScalarShapedWitness.contractLine_return (witness : BodyWitness) (fvarId : FVarId) :
    (ScalarShapedWitness.shaped (.body witness)).contractLine excluded checked (.return fvarId) =
      true := by
  simp [ScalarShapedWitness.contractLine, ContractLine.check]

/-- The witnesses of the alternatives of a `cases`: when the arms `arms` pass
`BodyModule.validateScalarShapedArms` and `ScalarShapedWitness.contractLineArms` against
`alternatives`, every alternative has a witness among `arms` that passes both checks. -/
theorem ScalarShapedWitness.contractLineArms_arm :
    ∀ (arms : List ScalarShapedWitness) (alternatives : List (Alt .impure)),
      module.validateScalarShapedArms false profile layer getters shapes claims P calls memberCalls
          externCalls callee arms alternatives = true →
        ScalarShapedWitness.contractLineArms excluded checked arms alternatives = true →
        ∀ alternative ∈ alternatives, ∃ arm ∈ arms,
          module.validateScalarShaped false profile layer getters shapes claims P calls memberCalls
              externCalls callee arm alternative.getCode = true ∧
            arm.contractLine excluded checked alternative.getCode = true
  | [], [], _, _ => fun _ member => nomatch member
  | [], _ :: _, valid, _ => by simp [BodyModule.validateScalarShapedArms] at valid
  | _ :: _, [], valid, _ => by simp [BodyModule.validateScalarShapedArms] at valid
  | arm :: arms, first :: alternatives, valid, lined => by
      simp only [BodyModule.validateScalarShapedArms, ScalarShapedWitness.contractLineArms,
        Bool.and_eq_true] at valid lined
      intro alternative member
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact ⟨arm, List.mem_cons.mpr (.inl rfl), valid.1, lined.1⟩
      · obtain ⟨found, foundMember, foundValid, foundLined⟩ :=
          ScalarShapedWitness.contractLineArms_arm arms alternatives valid.2 lined.2 alternative
            later
        exact ⟨found, List.mem_cons.mpr (.inr foundMember), foundValid, foundLined⟩

/--
**The framed simulation of a body with scalar field reads, with the scalar heap relation at its
returns.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`), and `base` a source heap. For every call relation `R` contained in
the closed calls of `P` over `primitives` whose calls refine under `ScalarHeapSince base`
(`refined`), every body `code` with a witness `witness` that passes
`BodyModule.validateScalarShaped` (`valid`) and `ScalarShapedWitness.contractLine excluded checked`
(`lined`: its `shaped` parts are bodies of `CalleeBodyReady` made of the `let`s, `inc`s, `if`s
and returns of `ContractLine.check`) whose returns have the representation of `returnType` has, in
`callee.lowered` at `returnType` over the primitives with calls `R`, a framed simulation on the
source states with `FieldInvariant shapes claims` from every located entry with the entry premises
`ScalarHeapSince base` and `ScalarHeapReady`, whose returns relate the result and the final state
under `ResultRelationAt (ScalarHeapSince base)`, at every function and execution continuation,
entry locals allocated by the function entry of `callee.lowered.function` (`allocated`), root
world, `reserved` blocks, root memory, join environment and source result. The `shaped` parts are
`CalleeBodyReadyWith.framedLocatedRecursive_at` at `ScalarHeapSince base`
(`ScalarHeapSince.keeps`); the reads and the `cases` are the steps of
`ScalarShapedReadyWith.scalarHeapRecursive`, under both premises (`ScalarHeapSince.keepsBoth`). The
result holds for every program; a member tail call is not a node of the witness.
-/
theorem BodyModule.sinceRecursive
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (base : CertiLean.Runtime.Heap)
    (refined : CallsRefineAt (ScalarHeapSince base) program runtime projectionIds P functions R)
    (voidChecked :
      ∀ d ∈ P, (∃ parameter ∈ d.params.toList, parameter.type.isVoid = true) →
        ∀ function, functions d.name = some function → ∃ c ∈ checked, c.name = d.name)
    {returnType : Expr}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })} :
    ∀ (witness : ScalarShapedWitness) (code : Code .impure)
      (executionContinuation : ClightSemantics.Continuation (clightModel program runtime)),
      module.validateScalarShaped false profile layer getters shapes claims P calls memberCalls
          externCalls callee witness code = true →
        witness.contractLine excluded checked code = true →
        ReturnTypeReadiness.CodeReady callee.directContext returnType code →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
          (some (CertiLean.Simulation.Concrete.Heap.FieldInvariant shapes claims)) program
          runtime { primitives with call := R } projectionIds callee.directContext callee.lowered
          functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
          sourceResult
          (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
            (ResultRelationAt (ScalarHeapSince base) program runtime
              { primitives with call := R } projectionIds executionContinuation.callContinuation
              targetLocals rootAllocation))
          code [] none [ScalarHeapSince base, ScalarHeapReady]
  | .shaped (.body bodyWitness), code, executionContinuation, valid, lined, returnsReady => by
      have body :
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
            false [] [] false false code :=
        BodyModule.validate_sound (module := { module with statics := [], onces := [] })
          (witness := bodyWitness)
          (by
            simpa only [BodyModule.validateScalarShaped, BodyModule.validateShaped,
              BodyModule.validateShapedWith, Bool.false_and, Bool.or_false] using valid)
      have simulation :=
        CalleeBodyReadyWith.framedLocatedRecursive_at checkedProgramInput baseContext_eq
          (fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
          (ScalarHeapSince.keeps projectionIds base) refined
          (CallsRefineWith.entries_of_voidChecked
            (run := ClightCallRunAt (ScalarHeapSince base) program runtime projectionIds)
            voidChecked refined)
          (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
          body (excluded := excluded) (checked := checked) lined returnsReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell) (functionContinuation := functionContinuation)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult)
      exact LocatedRecursiveWith.append_entryPremises [ScalarHeapReady]
        (LocatedRecursiveWith.intro_entryPremise
          fun premises located entry typed _ extension preserved execution =>
            simulation.elim_entryPremise premises located entry typed trivial extension preserved
              execution)
  | .shaped (.objectTag _), _, _, _, lined, _ | .shaped (.value _), _, _, _, lined, _
  | .shaped (.call _ _), _, _, _, lined, _ | .shaped (.rc _), _, _, _, lined, _
  | .memberLet _ _, _, _, _, lined, _ | .memberTail _, _, _, _, lined, _ => by
      simp [ScalarShapedWitness.contractLine] at lined
  | .objectTag arms, code, executionContinuation, valid, lined, returnsReady => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true] at valid
          obtain ⟨⟨layerSome, objectChecked⟩, armsChecked⟩ := valid
          obtain ⟨objectLayer, _⟩ := Option.isSome_iff_exists.mp layerSome
          obtain ⟨_, _, lookup, objectType, shape⟩ := checkObjectCases_sound objectChecked
          simp only [ScalarShapedWitness.contractLine] at lined
          have directContext_eq :
              callee.directContext = {
                resolved.context runtimeBoundary with
                currentFunction := callee.declaration.name
                currentParameters := callee.declaration.params
              } := by
            rw [callee.context_eq, baseContext_eq]
          have compatibility :
              NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
            programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
          exact
            ObjectTagLayer.casesRecursive objectLayer compatibility allocated lookup objectType
              shape (fun _ holds => holds.heapInvariant)
              (fun alternative member =>
                (BodyModule.validateScalarShapedArms_sound (certified := certified) arms
                  alternatives armsChecked alternative member).emitJoinPoints_eq)
              (fun alternative member armContinuation armCall => by
                obtain ⟨arm, armMember, armValid, armLined⟩ :=
                  ScalarShapedWitness.contractLineArms_arm arms alternatives armsChecked lined
                    alternative member
                have armSize := List.sizeOf_lt_of_mem armMember
                rw [← armCall]
                exact
                  BodyModule.sinceRecursive checkedProgramInput baseContext_eq closed base refined
                    voidChecked allocated arm alternative.getCode armContinuation armValid armLined
                    (returnsReady.alternative member))
              (ScalarHeapSince.keepsBoth base).2
      | _ => simp [BodyModule.validateScalarShaped] at valid
  | .projection next, code, executionContinuation, valid, lined, returnsReady => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true, List.isEmpty_iff]
            at valid
          obtain ⟨⟨readChecked, noClaims⟩, nextValid⟩ := valid
          simp only [ScalarShapedWitness.contractLine] at lined
          have nextRecursive :=
            BodyModule.sinceRecursive (functionContinuation := functionContinuation)
              (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
              (sourceJoins := sourceJoins) (sourceResult := sourceResult) checkedProgramInput
              baseContext_eq closed base refined voidChecked allocated next rest
              executionContinuation nextValid lined returnsReady.letDecl_next
          have directContext_eq :
              callee.directContext = {
                resolved.context runtimeBoundary with
                currentFunction := callee.declaration.name
                currentParameters := callee.declaration.params
              } := by
            rw [callee.context_eq, baseContext_eq]
          have compatibility :
              NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
            programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
          unfold BodyProfile.checkFieldRead at readChecked
          simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none]
            at readChecked
          obtain ⟨⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
            ⟨⟨getterMembers⟩, _⟩⟩, unclaimed⟩, value⟩ := readChecked
          subst projectionIds_eq
          split at value
          · rename_i wordIndex offset objectId valueShape
            split at value
            · rename_i fieldType found
              simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at value
              obtain ⟨⟨⟨⟨littleEndian⟩, _⟩, aligned⟩, fit⟩ := value
              exact
                LocatedRecursiveWith.scalarProjectionLet
                  (primitives := { primitives with call := R })
                  certificate composites_eq getterMembers callee.functionNames compatibility
                  valueShape (scalarFieldTypeOf?_sound found) aligned fit littleEndian
                  (List.mem_cons_of_mem _ (List.mem_singleton_self _))
                  (ScalarHeapSince.keepsBoth base).1
                  (fieldInvariant_letPreserves_unclaimed
                    (heapInvariant_letPreserves_scalarProjection valueShape unclaimed)
                    (fun _ _ _ evaluation => by
                      rw [valueShape] at evaluation
                      obtain ⟨_, _, projection⟩ :=
                        (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp evaluation
                      exact CertiLean.Runtime.ScalarProjection.preservesState projection)
                    noClaims)
                  nextRecursive
            · cases value
          · rename_i index objectId valueShape
            simp only [Bool.and_eq_true, decide_eq_true_eq] at value
            obtain ⟨typed, bound⟩ := value
            exact
              LocatedRecursiveWith.usizeProjectionLet (primitives := { primitives with call := R })
                certificate composites_eq getterMembers callee.functionNames compatibility
                valueShape (isUSizeType_sound typed) bound
                (List.mem_cons_of_mem _ (List.mem_singleton_self _))
                (ScalarHeapSince.keepsBoth base).1
                (fieldInvariant_letPreserves_unclaimed
                  (heapInvariant_letPreserves_usizeProjection valueShape unclaimed)
                  (fun _ _ _ evaluation => by
                    rw [valueShape] at evaluation
                    obtain ⟨_, _, projection⟩ :=
                      (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp evaluation
                    exact CertiLean.Runtime.USizeProjection.preservesState projection)
                  noClaims)
                nextRecursive
          · cases value
      | _ => simp [BodyModule.validateScalarShaped] at valid
  | .objectProjection next, code, executionContinuation, valid, lined, returnsReady => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped] at valid
          split at valid
          · rename_i index objectId valueShape
            simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true,
              Option.isSome_iff_exists] at valid
            obtain ⟨⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
              objectType⟩, claimed⟩, nextValid⟩ := valid
            simp only [ScalarShapedWitness.contractLine] at lined
            have nextRecursive :=
              BodyModule.sinceRecursive (functionContinuation := functionContinuation)
                (rootAllocation := rootAllocation) (reserved := reserved)
                (rootMemory := rootMemory) (sourceJoins := sourceJoins)
                (sourceResult := sourceResult) checkedProgramInput baseContext_eq closed base
                refined voidChecked allocated next rest executionContinuation nextValid lined
                returnsReady.letDecl_next
            subst projectionIds_eq
            have directContext_eq :
                callee.directContext = {
                  resolved.context runtimeBoundary with
                  currentFunction := callee.declaration.name
                  currentParameters := callee.declaration.params
                } := by
              rw [callee.context_eq, baseContext_eq]
            have compatibility :
                NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
              programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
            exact
              LocatedRecursiveWith.objectProjectionLet (primitives := { primitives with call := R })
                certificate composites_eq callee.functionNames compatibility valueShape objectType
                (List.mem_cons_of_mem _ (List.mem_singleton_self _))
                (ScalarHeapSince.keepsBoth base).1
                (CertiLean.Simulation.Concrete.Heap.fieldInvariant_letPreserves_projection
                  valueShape claimed)
                nextRecursive
          · cases valid
      | _ => simp [BodyModule.validateScalarShaped] at valid
  | .scalarCases arms, code, executionContinuation, valid, lined, returnsReady => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true] at valid
          obtain ⟨casesChecked, armsChecked⟩ := valid
          simp only [ScalarShapedWitness.contractLine] at lined
          have armsReady :=
            BodyModule.validateScalarShapedArms_sound (certified := certified) arms alternatives
              armsChecked
          cases route : caseAlternativesUseSwitch alternatives with
          | false =>
              have directContext_eq :
                  callee.directContext = {
                    resolved.context runtimeBoundary with
                    currentFunction := callee.declaration.name
                    currentParameters := callee.declaration.params
                  } := by
                rw [callee.context_eq, baseContext_eq]
              have compatibility :
                  NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
                programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
              exact
                LocatedRecursiveWith.scalarIfRecursive compatibility
                  (checkCases_uint8 casesChecked route) route
                  (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
                  (fun alternative member => by
                    obtain ⟨arm, armMember, armValid, armLined⟩ :=
                      ScalarShapedWitness.contractLineArms_arm arms alternatives armsChecked lined
                        alternative member
                    have armSize := List.sizeOf_lt_of_mem armMember
                    exact
                      BodyModule.sinceRecursive checkedProgramInput baseContext_eq closed base
                        refined voidChecked allocated arm alternative.getCode
                        executionContinuation armValid armLined (returnsReady.alternative member))
          | true =>
              unfold checkCases at casesChecked
              split at casesChecked
              · rename_i type lookup
                split at casesChecked
                · split at casesChecked
                  · rename_i uint8
                    exact
                      LocatedRecursiveWith.byteSwitchRecursive lookup uint8 route
                        (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
                        (fun alternative member armContinuation armCall => by
                          obtain ⟨arm, armMember, armValid, armLined⟩ :=
                            ScalarShapedWitness.contractLineArms_arm arms alternatives armsChecked
                              lined alternative member
                          have armSize := List.sizeOf_lt_of_mem armMember
                          rw [← armCall]
                          exact
                            BodyModule.sinceRecursive checkedProgramInput baseContext_eq closed base
                              refined voidChecked allocated arm alternative.getCode
                              armContinuation armValid armLined (returnsReady.alternative member))
                  · cases casesChecked
                · rename_i other
                  exact absurd (route.symm.trans other) (by decide)
              · cases casesChecked
      | _ => simp [BodyModule.validateScalarShaped] at valid
  | .scalarLiteral _, _, _, _, lined, _ | .externCall _ _, _, _, _, lined, _ => by
      simp [ScalarShapedWitness.contractLine] at lined
  | .naturalLiteral _, _, _, _, lined, _ => by
      simp [ScalarShapedWitness.contractLine] at lined
termination_by witness => witness
decreasing_by all_goals (simp_wf <;> omega)

/--
**The internal call of a generated function whose body reads scalar fields, with the scalar heap
relation after the return.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`), whose body `callee.code` has a witness that passes
`BodyModule.validateScalarShaped` (`valid`) and `ScalarShapedWitness.contractLine excluded checked`
(`lined`). Let `R` be a call relation contained in the closed calls of `P` over `primitives`
(`closed`) whose calls refine under `ScalarHeapSince state.heap` (`refined`). When `bindParams`
binds the parameters of `callee.declaration` to `arguments` in the frame `Source.Model.enter state`
at an entry state typed by the body's context with `FieldInvariant shapes claims`, and the body runs
from it to `result` in `bodyState` over the calls `R`, the call of `callee.lowered.function` has a
`ClightCallRunAt (ScalarHeapSince state.heap)` from `state` to `Source.Model.leave state bodyState`
with `result`, of the generated type `callee.declaration.type`: every address of the caller's heap
stays allocated, and `ScalarHeapReady` holds after the return when the new objects have no scalar
area. The body is `BodyModule.sinceRecursive` at `base := state.heap`, entered with
`ScalarHeapReady` (`ScalarHeapSince.ready` at `FreshScalarFree.refl`); the call is
`ClightCallRunAt.of_locatedRecursive` with that entry premise, from the arguments of the
parameters that are not void, and so from all of the arguments by `ClightCallRunAt.allArguments`
at the callee's C parameter count. The result holds for every program.
-/
theorem BodyModule.sinceCallRun
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (refined :
      CallsRefineAt (ScalarHeapSince state.heap) program runtime projectionIds P functions R)
    (voidChecked :
      ∀ d ∈ P, (∃ parameter ∈ d.params.toList, parameter.type.isVoid = true) →
        ∀ function, functions d.name = some function → ∃ c ∈ checked, c.name = d.name)
    {witness : ScalarShapedWitness}
    (valid :
      module.validateScalarShaped false profile layer getters shapes claims P calls memberCalls
          externCalls callee witness callee.code =
        true)
    (lined : witness.contractLine excluded checked callee.code = true)
    (bound :
      bindParams (CertiLean.Runtime.model { primitives with call := R })
          callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryShapes : CertiLean.Simulation.Concrete.Heap.FieldInvariant shapes claims entryState)
    (execution :
      Exec (CertiLean.Runtime.model { primitives with call := R }) JoinEnv.empty entryState
        callee.code (.returned result bodyState)) :
    ClightCallRunAt (ScalarHeapSince state.heap) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  have keeps := ScalarHeapSince.keeps projectionIds state.heap
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  refine
    ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound) callee.parameters_length ?_
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (pre := fun allocation current memory =>
        ScalarHeapSince state.heap allocation current memory ∧
          ScalarHeapReady allocation current memory ∧
          CertiLean.Simulation.Concrete.Heap.FieldInvariant shapes claims current)
      (fun reserved _ memory _ entryLocals allocated rootAllocation _ =>
        LocatedRecursiveWith.intro_entryPremise
          fun premises located ⟨since, ready, fields⟩ typed _ extension preserved execution =>
            (BodyModule.sinceRecursive checkedProgramInput baseContext_eq closed state.heap
                refined voidChecked allocated witness callee.code .stop valid lined
                callee.returnTypesReady
                (reserved := reserved) (rootMemory := memory) (rootAllocation := rootAllocation)
                (sourceJoins := JoinEnv.empty) (sourceResult := .returned result bodyState))
              premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located
              since ready typed fields extension preserved execution)
      bound typed
      (fun _ _ _ _ _ relation since extension preserved =>
        have kept := keeps.heap (keeps.preserve since relation extension preserved) boundHeap
        ⟨kept, kept.ready (by rw [boundHeap]; exact FreshScalarFree.refl _),
          entryShapes⟩)
      execution fun _ _ since => keeps.heap since rfl

/--
**The internal call of a generated function whose body reads scalar fields and allocates no
object with a scalar area, from and to the scalar heap relation.**

Under the premises of `BodyModule.sinceCallRun`, when the primitives with the calls `R` keep the
fresh objects free of scalar areas (`primitivesKeep`, `Runtime.Primitives.KeepsScalarFree`) and
every `let` value of the body passes `scalarFreeValue` (`free`), the call of
`callee.lowered.function` from every caller with `ScalarHeapReady` returns with `ScalarHeapReady`:
a `FundefCallRunWith ScalarHeapReady ScalarHeapReady` of its internal definition from `state` to
`Source.Model.leave state bodyState` with `result`. The source run keeps `FreshScalarFree
state.heap` (`Exec.scalarFreeKept` from `FreshScalarFree.refl`, as binding the parameters keeps
the heap), which turns the `ScalarHeapSince state.heap` of `sinceCallRun` at the return into
`ScalarHeapReady` (`ScalarHeapSince.ready`). The result holds for every program.
-/
theorem BodyModule.heapReadyCallRun
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (primitivesKeep :
      ({ primitives with call := R } : CertiLean.Runtime.Primitives).KeepsScalarFree)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (refined :
      CallsRefineAt (ScalarHeapSince state.heap) program runtime projectionIds P functions R)
    (voidChecked :
      ∀ d ∈ P, (∃ parameter ∈ d.params.toList, parameter.type.isVoid = true) →
        ∀ function, functions d.name = some function → ∃ c ∈ checked, c.name = d.name)
    {witness : ScalarShapedWitness}
    (valid :
      module.validateScalarShaped false profile layer getters shapes claims P calls memberCalls
          externCalls callee witness callee.code =
        true)
    (lined : witness.contractLine excluded checked callee.code = true)
    (free : LetsHold (fun declaration => scalarFreeValue declaration.value = true) callee.code)
    (bound :
      bindParams (CertiLean.Runtime.model { primitives with call := R })
          callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryShapes : CertiLean.Simulation.Concrete.Heap.FieldInvariant shapes claims entryState)
    (execution :
      Exec (CertiLean.Runtime.model { primitives with call := R }) JoinEnv.empty entryState
        callee.code (.returned result bodyState)) :
    FundefCallRunWith ScalarHeapReady ScalarHeapReady program runtime projectionIds
      (.internal callee.lowered.function) (callee.lowered.function.parameters.map Prod.snd)
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation ready validBlocks related casted
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have fresh : FreshScalarFree state.heap bodyState.heap :=
    Exec.scalarFreeKept primitivesKeep execution free (JoinsLetsHold.empty _)
      (by rw [boundHeap]; exact FreshScalarFree.refl _)
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      since, valueRelated, resultTyped⟩ :=
    BodyModule.sinceCallRun checkedProgramInput baseContext_eq closed refined voidChecked valid
      lined bound typed entryShapes execution reserved allocation memory argumentValues caller
      callerLocals callerTemps continuation temporary relation ready.since validBlocks related
        casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    since.ready fresh, valueRelated, resultTyped⟩

end

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {functions members : Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
  {shapes : ShapeContext} {claims : ClaimContext}

/--
**The claim of a member whose body reads scalar fields and allocates no object with a scalar
area, from and to the scalar heap relation.** Under the premises of `BodyModule.heapReadyCallRun`
at the primitives `base` with the partial applications at the arities of `P` and the calls of
the closed-call model of `P` over `base` (`primitivesKeep`; `refined` at every heap; `valid`,
`lined`, `free` for the body of `callee`), `callee.lowered.function` refines the body of
`callee` in the model of the closed calls of `P` from `ScalarHeapReady` to `ScalarHeapReady`
(`MemberCallRefines ScalarHeapReady`): the entry state is typed (`SourceStateTyped.of_bindParams`)
and meets the field invariant (`FieldInvariant.bindParams_enter`). It is the claim `refines` of
`BodyModule.checkMemberLet_sound` for such a member. The result holds for every program.
-/
theorem BodyModule.memberCallRefines {base : CertiLean.Runtime.Primitives}
    {profile :
      BodyProfile program runtime projectionIds runtimeHeader
        (base.withPartialApply (GlobalInfo.ofDecls P))}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {getters : Option (PLift (GetterMembers program))}
    {calls : Option (ShapedCalls P (base.withPartialApply (GlobalInfo.ofDecls P)))}
    {memberCalls :
      Option (MemberCalls program runtime projectionIds P
        (base.withPartialApply (GlobalInfo.ofDecls P)) claims false)}
    {externCalls :
      Option (PLift (CallsRefineAt ScalarHeapReady program runtime projectionIds P functions
        (Source.closedCall
          (rt := CertiLean.Runtime.model (base.withPartialApply (GlobalInfo.ofDecls P))) P
          (base.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
          Source.Model.leave)))}
    {excluded : List Name} {checked : List (Decl .impure)}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (primitivesKeep : (base.closeCalls P).KeepsScalarFree)
    (refined :
      ∀ heap, CallsRefineAt (ScalarHeapSince heap) program runtime projectionIds P functions
        (base.closeCalls P).call)
    (voidChecked :
      ∀ d ∈ P, (∃ parameter ∈ d.params.toList, parameter.type.isVoid = true) →
        ∀ function, functions d.name = some function → ∃ c ∈ checked, c.name = d.name)
    {witness : ScalarShapedWitness}
    (valid :
      module.validateScalarShaped false profile layer getters shapes claims P calls memberCalls
          externCalls callee witness callee.code =
        true)
    (lined : witness.contractLine excluded checked callee.code = true)
    (free : LetsHold (fun declaration => scalarFreeValue declaration.value = true) callee.code) :
    MemberCallRefines ScalarHeapReady program runtime projectionIds base shapes claims P
      callee.lowered.function callee.declaration callee.code :=
  fun _ state _ _ _ typedArguments shaped claimed below bound execution =>
    BodyModule.heapReadyCallRun (primitives := base.withPartialApply (GlobalInfo.ofDecls P))
      checkedProgramInput baseContext_eq (R := (base.closeCalls P).call) primitivesKeep
      (fun _ _ _ _ _ call => call)
      (refined state.heap) voidChecked valid lined free bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (CertiLean.Simulation.Concrete.Heap.FieldInvariant.bindParams_enter shaped claimed below
        bound)
      execution

end

end CertiLean.CompCert.V318.Concrete.Runtime
