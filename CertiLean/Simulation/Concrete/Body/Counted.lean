/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Shaped
import CertiLean.Simulation.Concrete.Body.Validate
import CertiLean.Simulation.Concrete.Heap.AtLeast
import CertiLean.Simulation.Concrete.Heap.DecrementCall
import CertiLean.Simulation.Concrete.Heap.Run

/-!
# Certified bodies that begin with counted reference-count instructions

`CountedBodyReady … shapes shapedBody headroom floor code`: `code` is a run of reference-count
instructions followed by a body certified by `CalleeBodyReady` (`shapedBody = false`), or by
`ShapedBodyReady` at the shapes `shapes` (`shapedBody = true`). The instructions are

* `inc x n c false`, a nonpersistent increment by `n ≤ LEAN_RC_INC_MAX`, which uses `n` of the
  headroom of the counts;
* `dec x 1 false false none` (`lean_dec_ref`), a single nonpersistent decrement of a local with
  `0 < floor x`, after which the floor is `fun y => floor y - 1`, when the decrement and deletion
  steps of the primitives are the concrete relations (`DecrementRefinement`);
* `dec x 1 true false none` (`lean_dec`), the same on a runtime `IsScalarRuntimeLayer.extend base`;
* `inc x n c true` and `dec x n c true k`, persistent, which change nothing.

`CountedBodyReady.countedFramedLocatedRecursive`: under the premises of
`CalleeBodyReady.framedLocatedRecursive`, and of `ShapedBodyReady.framedLocatedRecursiveOn` when
`shapedBody = true`, such a body has a `CountedFramedLocatedRecursive`
simulation at `headroom` and the fact `HeapInvariant shapes ∧ CountsAbove floor`: from every entry
whose counts have room for `headroom` more increments, whose source state has the shapes `shapes`
and whose every local `x` has a count above `floor x`. The counted steps are those of
`Heap/Boundary.lean` (`framedIncHeapRecursive`, `framedDecHeapRecursive`,
`framedCheckedDecHeapRecursive`), the persistent ones those of `Heap/Counted.lean`; the certified
body runs through `CountedFramedLocatedRecursive.of_framed`, and the shaped one through
`CountedFramedLocatedRecursive.of_framedOn`, as the counted steps keep `HeapInvariant shapes`.

`EntryCountedCallRun` (`Heap/Call.lean`): `ClightCallRun` from the callers whose memory also has the
counts (`CountsReady headroom`, the `counts` field of a `HeapBoundary`); the relation after the
return is that of `ClightCallRun`, without counts.
`EntryCountedCallRun.of_countedFramedLocatedRecursive` gives it for a generated callee whose body
has a counted simulation (the counts of the caller reach the callee's entry; the proof is
`GeneratedCallee.callRun_of_bodyRecursiveWith` of `Call/Callee.lean`), and
`lower_entryCountedCallRun` for a callee whose body is `CountedBodyReady` over a module whose
callees are ready (`lower_refines_of_callsRefine`), at an entry source state with the shapes and the
counts above the floor. `lower_entryCountedCallRun_of_arguments` derives that entry from the call:
arguments of the parameter types, with the parameter shapes (`ParametersShaped`) and the count
floors (`ParametersAbove`) in the caller's heap (`CountsAbove.bindParams_enter`).
`lower_countedCallRun` adds the counts after the return when the final heap holds only counted
constructors whose counts have room for the final headroom (`EntryCountedCallRun.counted_of_constructors` of
`Heap/Call.lean`): a `CountedClightCallRun`, which `CountedClightCallRun.heapBoundary` takes from
the caller's `HeapBoundary` back to one. The callees of the module are not counted: a knot of
counted callees needs `CountsReady` at every call site, which the framed steps do not carry; it is
open.

`CountedRunReady … finalHeadroom headroom floor code`: `code` is a run of object projections,
reference-count instructions in any order and a final return, whose steps keep the counts of every
heap object, of every kind (`Heap/Run.lean`), at the count floors `floor` of `CountsAtLeast`
(`Heap/AtLeast.lean`): an increment raises the positive floor of its local, so a later decrement
of that local is admitted. `CountedRunReady.countedReturnRecursive` gives its
counted simulation with the counts at the return (`CountedReturnRecursive`),
`lower_countedClightCallRun` the `CountedClightCallRun` of a generated callee with such a body,
with no condition on the objects of the heap, and `lower_countedClightCallRun_heapBoundary` takes
the caller's `HeapBoundary` through the call back to one.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
`CountedBodyReady complete program runtime projectionIds P primitives functions callee shapes
shapedBody headroom floor code`: the body `code` of the generated callee `callee` is a run of
reference-count instructions followed by a body certified by `CalleeBodyReady` (`shapedBody` is
`false`) or by `ShapedBodyReady` at `shapes` (`shapedBody` is `true`), whose nonpersistent
increments use at most `headroom` of the counts in total and whose single decrements are of locals
`x` with `0 < floor x`, each lowering the floor of every local by one. See the module
documentation.
-/
inductive CountedBodyReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (shapes : ShapeContext) :
    Bool → Nat → (FVarId → Nat) → Code .impure → Prop where
  /-- A body certified by `CalleeBodyReady`, at every headroom and floor. -/
  | ready {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
      (ready :
        CalleeBodyReady certified program runtime projectionIds P primitives functions callee
          code) :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes false headroom floor code
  /-- A body certified by `ShapedBodyReady` at the shapes `shapes`, at every headroom and
  floor. -/
  | shaped {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
      (ready :
        ShapedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes code) :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes true headroom floor code
  /-- `inc x n c false; next` with `n ≤ LEAN_RC_INC_MAX` uses `n` of the headroom. -/
  | inc {shapedBody : Bool}
      {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        CountedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes shapedBody headroom floor next) :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody (headroom + count) floor (.inc objectId count check false next)
  /-- `dec x 1 false false none; next` (`lean_dec_ref`) with `0 < floor x`, with `next` at the
  floor `fun y => floor y - 1`, at the projection identifiers of the release header `ids`. -/
  | dec {shapedBody : Bool}
      {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {next : Code .impure}
      {ids : CtorReleaseHeaderClight.Identifiers}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some ids.projection.objectLayout)
      (positive : 0 < floor objectId)
      (nextReady :
        CountedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes shapedBody headroom (fun fvarId => floor fvarId - 1) next) :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody headroom floor (.dec objectId 1 false false none next)
  /-- `dec x 1 true false none; next` (`lean_dec`) with `0 < floor x`, with `next` at the floor
  `fun y => floor y - 1`, on a runtime `IsScalarRuntimeLayer.extend base`, at the projection
  identifiers of the release header `ids`. -/
  | checkedDec {shapedBody : Bool}
      {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId}
      {next : Code .impure} {ids : CtorReleaseHeaderClight.Identifiers}
      {base : Runtime.Interface}
      (runtime_eq : runtime = IsScalarRuntimeLayer.extend base)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some ids.projection.objectLayout)
      (positive : 0 < floor objectId)
      (nextReady :
        CountedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes shapedBody headroom (fun fvarId => floor fvarId - 1) next) :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody headroom floor (.dec objectId 1 true false none next)
  /-- `inc x n c true; next`, persistent, for every count and check flag. -/
  | persistentInc {shapedBody : Bool}
      {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextReady :
        CountedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes shapedBody headroom floor next) :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody headroom floor (.inc objectId count check true next)
  /-- `dec x n c true k; next`, persistent, for every count, check flag and object count, when
  the decrement and deletion steps of the primitives are the concrete relations. -/
  | persistentDec {shapedBody : Bool}
      {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {objects : Option Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        CountedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes shapedBody headroom floor next) :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody headroom floor (.dec objectId count check true objects next)

namespace CountedBodyReady

/--
**The counted framed simulation of a body that begins with reference-count instructions.**

Under the premises of `CalleeBodyReady.framedLocatedRecursive` (the callee `callee` of the module
`P` in the program assembled from `certified`, and a call relation `R` of closed calls whose typed
calls refine), and, when the certified body is `ShapedBodyReady` (`shapedBody = true`), entry
locals allocated by the function entry of `callee.lowered.function` (the further premise of
`ShapedBodyReady.framedLocatedRecursiveOn`), every body `code` with
`CountedBodyReady … shapes shapedBody headroom floor code` whose returns have the
representation of `returnType` has a `CountedFramedLocatedRecursive` simulation in
`callee.lowered` at `returnType` over the primitives with calls `R`, at `headroom` and the fact
`HeapInvariant shapes ∧ CountsAbove floor`, at every function and execution continuation, root
world, `reserved` blocks, root memory, join environment and source result.
-/
theorem countedFramedLocatedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {shapes : ShapeContext}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {shapedBody : Bool} {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (ready :
      CountedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes shapedBody headroom floor code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      shapedBody = true →
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
          callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })} :
    CountedFramedLocatedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult headroom
      (fun source => HeapInvariant shapes source ∧ CountsAbove floor source) code := by
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  induction ready with
  | ready ready =>
      exact CountedFramedLocatedRecursive.of_framed _ _
        (CalleeBodyReady.framedLocatedRecursive checkedProgramInput baseContext_eq closed
          refined (fun _ _ => entries) ready returnsReady)
  | shaped ready =>
      exact CountedFramedLocatedRecursive.of_framedOn _ (fun _ holds => holds.1)
        (ShapedBodyReady.framedLocatedRecursiveOn checkedProgramInput baseContext_eq closed
          refined entries ready returnsReady (allocated rfl))
  | inc includes header small _ nextRecursive =>
      exact
        LocatedEntryRelation.framedIncHeapRecursive (certified := certified)
          includes checkedProgramInput header directTarget callee.functionNames small
          (nextRecursive returnsReady.increment_next allocated)
  | dec decrementRefinement release projectionIds_eq objectLayout positive _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.framedDecHeapRecursive (certified := certified)
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput
          release objectLayout (definitionNamesNodup_of certified checkedProgramInput)
          callee.functionNames positive (nextRecursive returnsReady.decrement_next allocated)
  | checkedDec runtime_eq decrementRefinement release projectionIds_eq objectLayout positive _
      nextRecursive =>
      subst runtime_eq projectionIds_eq
      exact
        LocatedEntryRelation.framedCheckedDecHeapRecursive (certified := certified)
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput
          release objectLayout (definitionNamesNodup_of certified checkedProgramInput)
          callee.functionNames positive (nextRecursive returnsReady.decrement_next allocated)
  | persistentInc _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentIncRecursive
          (nextRecursive returnsReady.increment_next allocated)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          (nextRecursive returnsReady.decrement_next allocated)

end CountedBodyReady

/-! ## Counted call runs -/

/--
**The internal call of a generated function whose body has a counted simulation.**

Let `callee` be a generated function whose body `callee.code` has a counted framed simulation
called with `stop` at `headroom` and the fact `fact` (`CountedFramedLocatedRecursive`), for every
entry locals allocated by the function entry of `callee.lowered.function`, root world, `reserved`
blocks and root memory, of the source run to `.returned result bodyState`, with returned values of
the declaration's result type. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has an `EntryCountedCallRun` at `headroom` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`: the counts of the caller's memory reach the callee's entry, as the
function entry preserves every existing block and binding the parameters keeps the heap
(`CountsReady.of_bindParams`). It is `GeneratedCallee.callRun_of_bodyRecursiveWith` at the entry
premise `CountsReady headroom`.
-/
theorem EntryCountedCallRun.of_countedFramedLocatedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {headroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          CountedFramedLocatedRecursive program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            headroom fact callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    EntryCountedCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts valid related casted =>
    callee.callRun_of_bodyRecursiveWith recursive bound typed entryFact execution reserved
      allocation memory argumentValues caller callerLocals callerTemps continuation temporary
      relation (fun _ _ => counts.of_bindParams relation bound) valid
      (related.nonvoid (bindParams_length_eq_of_some bound) callee.parameters_length casted) casted

/--
**A counted body over a module whose callees are ready (claim level 1).**

Under the premises of `lower_refines_of_callsRefine` (the checked program `program` assembled
from `certified`, every declaration of the module `P` a `ReadyCallee` of `functions` over the
primitives `primitives` with the partial applications at the arities of `P`, and the typed
primitive calls of `primitives` refining over `functions`, `CallsRefine`), let `callee` be a
generated callee emitted in the context of the function section `resolved` whose body
`callee.code` is `CountedBodyReady` over `P` at the shapes `shapes`, `headroom` and `floor`. Then
every terminating run of `callee.code` in the model `closeCalls P primitives`, the closed calls of
`P`, entered with arguments of the parameter types bound in the frame `Source.Model.enter state`
at a source state with the shapes `shapes` and every local `x` with a count above `floor x`, to
`result` in `bodyState`, is an `EntryCountedCallRun` of `callee.lowered.function` at `headroom`
from `state` to `Source.Model.leave state bodyState` with `result`, which has the generated type of
the declaration's result type. When the certified body is `ShapedBodyReady`
(`shapedBody = true`) the entry allocation premise is supplied by the function entry.
-/
theorem lower_entryCountedCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {shapes : ShapeContext} {shapedBody : Bool} {headroom : Nat} {floor : FVarId → Nat}
    (ready :
      CountedBodyReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes shapedBody
        headroom floor callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model (primitives.closeCalls P)) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (entryShapes : HeapInvariant shapes entryState)
    (entryAbove : CountsAbove floor entryState)
    (execution :
      Exec (Runtime.model (primitives.closeCalls P)) .empty entryState callee.code
        (.returned result bodyState)) :
    EntryCountedCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom arguments state
      (Source.Model.leave state bodyState) result := by
  have refined := (lower_refines_of_callsRefine checkedProgramInput callees outside primitiveRuns).1
  have entries :=
    callsRefineEntries_of_entriesCallees outside primitiveRuns fun d member =>
      (callees d member).entriesCallee checkedProgramInput
  have entryTyped : SourceStateTyped callee.directContext entryState :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound
  exact EntryCountedCallRun.of_countedFramedLocatedRecursive callee
    (primitives := primitives.closeCalls P)
    (fun _ allocated _ _ _ =>
      ready.countedFramedLocatedRecursive checkedProgramInput baseContext_eq
        (fun _ _ _ _ _ call => call) refined entries callee.returnTypesReady
        (fun _ => allocated))
    bound entryTyped ⟨entryShapes, entryAbove⟩ execution

/-! ## Counted call runs from the caller's side -/

/--
`ParametersAbove floor heap parameters arguments`: every argument bound to a parameter `x` with
`0 < floor x` that is a heap address names an object of `heap` whose count is single-threaded and
above `floor x`; the call-site companion of `CountsAbove`, as `ParametersShaped` is of
`HeapInvariant`. The zero floor constrains nothing (`ParametersAbove.zero`).
-/
def ParametersAbove (floor : FVarId → Nat) (heap : Runtime.Heap) :
    List (Param .impure) → List Runtime.Value → Prop
  | parameter :: parameters, argument :: arguments =>
      (∀ address, 0 < floor parameter.fvarId → argument = .heap address →
        ∃ object references, heap address = some object ∧
          object.header.references = .singleThreaded references ∧
            floor parameter.fvarId < references) ∧
        ParametersAbove floor heap parameters arguments
  | _, _ => True

/-- The zero floor holds of all arguments. -/
theorem ParametersAbove.zero (heap : Runtime.Heap) :
    ∀ (parameters : List (Param .impure)) (arguments : List Runtime.Value),
      ParametersAbove (fun _ => 0) heap parameters arguments
  | _ :: parameters, _ :: arguments =>
      ⟨fun _ positive => absurd positive (Nat.lt_irrefl 0), zero heap parameters arguments⟩
  | [], _ => trivial
  | _ :: _, [] => trivial

/-- Writing a local `x` keeps `CountsAbove floor` when the written value meets the floor of `x`. -/
theorem CountsAbove.write {floor : FVarId → Nat} {state : Runtime.State} {written : FVarId}
    {value : Runtime.Value} (above : CountsAbove floor state)
    (meets : ∀ address, 0 < floor written → value = .heap address →
      ∃ object references, state.heap address = some object ∧
        object.header.references = .singleThreaded references ∧
          floor written < references) :
    CountsAbove floor (state.write written value) := by
  intro fvarId address positive read
  rw [Runtime.State.read_write] at read
  split at read
  · rename_i same
    cases read
    cases CertiLean.EmitC.SemanticBridge.fvarId_eq_of_name_eq same
    exact meets address positive rfl
  · exact above fvarId address positive read

/-- Binding arguments that meet the floor of their parameters (`ParametersAbove`) keeps
`CountsAbove floor`, over every primitive set. -/
theorem CountsAbove.bindParams {primitives : Runtime.Primitives} {floor : FVarId → Nat} :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value}
      {state entryState : Runtime.State},
      CertiLean.bindParams (Runtime.model primitives) parameters arguments state =
        some entryState →
      ParametersAbove floor state.heap parameters arguments →
      CountsAbove floor state → CountsAbove floor entryState
  | [], [], state, entryState, bound, _, above => by
      simp only [CertiLean.bindParams] at bound
      cases bound
      exact above
  | [], _ :: _, _, _, bound, _, _ => by simp [CertiLean.bindParams] at bound
  | _ :: _, [], _, _, bound, _, _ => by simp [CertiLean.bindParams] at bound
  | parameter :: parameters, argument :: arguments, state, entryState, bound, meets, above => by
      simp only [CertiLean.bindParams] at bound
      exact CountsAbove.bindParams (state := state.write parameter.fvarId argument) bound
        meets.2 (above.write meets.1)

/-- **Entry.** Binding arguments that meet the floor of their parameters in the fresh frame
`Source.Model.enter state` gives a state with `CountsAbove floor`. -/
theorem CountsAbove.bindParams_enter {primitives : Runtime.Primitives} {floor : FVarId → Nat}
    {parameters : List (Param .impure)} {arguments : List Runtime.Value}
    {state entryState : Runtime.State}
    (meets : ParametersAbove floor state.heap parameters arguments)
    (bound : CertiLean.bindParams (Runtime.model primitives) parameters arguments
      (Source.Model.enter state) = some entryState) :
    CountsAbove floor entryState :=
  CountsAbove.bindParams (state := Source.Model.enter state) bound meets
    (fun _ _ _ read => nomatch read)

/--
**The counted call of a generated function of a ready module, from the caller's side.**

`lower_entryCountedCallRun` with the entry facts derived from conditions on the call: when the
arguments `arguments` have the generated types of the parameters of `callee.declaration`
(`typedArguments`), the parameter shapes of `shapes` (`shaped`) and the count floors of `floor`
(`meets`) in the heap of the caller's source state `state`, and that heap lies below its
allocation frontier (`below`), `bindParams` binds the parameters to the arguments in the frame
`Source.Model.enter state`, giving a state `entryState`, and every run of the body from
`entryState` to `result` in `bodyState` in the closed model of `P` gives an
`EntryCountedCallRun` of `callee.lowered.function` at headroom `headroom` from `state` to
`Source.Model.leave state bodyState` with `result`.
-/
theorem lower_entryCountedCallRun_of_arguments
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {shapes : ShapeContext} {shapedBody : Bool} {headroom : Nat} {floor : FVarId → Nat}
    (ready :
      CountedBodyReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes shapedBody
        headroom floor callee.code)
    {arguments : List Runtime.Value} {state : Runtime.State}
    (typedArguments : ParametersTyped callee.declaration.params.toList arguments)
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (meets : ParametersAbove floor state.heap callee.declaration.params.toList arguments)
    (below : state.HeapBelowNext) :
    ∃ entryState,
      bindParams (Runtime.model (primitives.closeCalls P)) callee.declaration.params.toList
          arguments (Source.Model.enter state) = some entryState ∧
        ∀ {bodyState : Runtime.State} {result : Runtime.Value},
          Exec (Runtime.model (primitives.closeCalls P)) .empty entryState callee.code
              (.returned result bodyState) →
            EntryCountedCallRun program runtime projectionIds callee.lowered.function
              (GeneratedValueType · callee.declaration.type) headroom arguments state
              (Source.Model.leave state bodyState) result := by
  obtain ⟨entryState, bound⟩ :=
    typedArguments.bindParams_exists (primitives := primitives.closeCalls P)
      (Source.Model.enter state)
  exact ⟨entryState, bound, fun execution =>
    lower_entryCountedCallRun checkedProgramInput callees outside primitiveRuns callee
      baseContext_eq ready
      typedArguments bound (HeapInvariant.bindParams_enter shaped below bound)
      (CountsAbove.bindParams_enter meets bound) execution⟩

/-! ## Counts after the return -/

/--
**A counted body over a module whose callees are ready, with the counts after the return
(claim level 1).**

`lower_entryCountedCallRun` and `EntryCountedCallRun.counted_of_constructors`: under the premises
of `lower_entryCountedCallRun`, when every object of the heap of `bodyState` is a counted
constructor (not `.uncounted`) whose count has room for increments by `finalHeadroom`, the run of `callee.code` to `result` in
`bodyState` is a `CountedClightCallRun` of `callee.lowered.function` from `headroom` to
`finalHeadroom`, from `state` to `Source.Model.leave state bodyState` (whose heap is that of
`bodyState`). With `CountedClightCallRun.heapBoundary`, a call from the caller's `HeapBoundary`
that is a shape step in the source returns to the caller in the `HeapBoundary` at
`finalHeadroom`.
-/
theorem lower_countedCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {shapes : ShapeContext} {shapedBody : Bool} {headroom finalHeadroom : Nat}
    {floor : FVarId → Nat}
    (ready :
      CountedBodyReady certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes shapedBody
        headroom floor callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model (primitives.closeCalls P)) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (entryShapes : HeapInvariant shapes entryState)
    (entryAbove : CountsAbove floor entryState)
    (execution :
      Exec (Runtime.model (primitives.closeCalls P)) .empty entryState callee.code
        (.returned result bodyState))
    (constructors :
      ∀ address object, bodyState.heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes) ∧
          object.header.references.IncrementFits finalHeadroom ∧
            object.header.references ≠ .uncounted) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  (lower_entryCountedCallRun checkedProgramInput callees outside primitiveRuns callee baseContext_eq
    ready typed bound entryShapes entryAbove execution).counted_of_constructors constructors

/-! ## Counted runs to the return -/

/--
`CountedRunReady complete program runtime projectionIds primitives directContext returnType
finalHeadroom headroom floor code`: `code` is a run of projections, reference-count instructions
and a final return whose steps keep the counts of every heap object, whatever its kind, from the
entry at `headroom` to the return at `finalHeadroom`, from an entry where every local `x` with
`0 < floor x` names a single-threaded object of count at least `floor x` (`CountsAtLeast floor`).
The instructions are

* `let y := x.i` (`oproj`) with an object result type, with `floor y = 0`, at the projection
  identifiers of the generated-main inline header;
* `inc x n c false`, a nonpersistent increment by `n ≤ LEAN_RC_INC_MAX`, which uses `n` of the
  headroom and raises the floor of `x` by `n` when it is positive
  (`CountsAtLeast.raiseFloor floor x n`);
* `dec x 1 false false none` (`lean_dec_ref`) and `dec x 1 true false none` (`lean_dec`, on a
  runtime `IsScalarRuntimeLayer.extend base`) with `1 < floor x`, so that the count of `x` is
  above `1` and the decrement is not final, after which every floor above `1` is lowered by one
  (`CountsAtLeast.lowerFloor floor`), when the decrement and deletion steps of the primitives are
  the concrete relations (`DecrementRefinement`), at the projection identifiers of a release
  header;
* `dec x 1 c false none` with `1 < floor x`, emitted as a call of the external decrement
  declarations of the runtime header, under a runtime with the reference-count layer;
* `inc x n c true` and `dec x n c true k`, persistent, which change nothing;
* `return x` with the representation of `returnType`, when `finalHeadroom ≤ headroom`.

The instructions can come in any order, so reference-count instructions can follow projections and
precede the return. Not covered: calls, allocations, branches, a final decrement (count `1`), and
a decrement of a local at floor `0` or `1` (its object may be uncounted, multi-threaded or at
count `1`, and only the single-threaded `count > 1` path of `lean_dec_ref` is proved).
-/
inductive CountedRunReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (finalHeadroom : Nat) :
    Nat → (FVarId → Nat) → Code .impure → Prop where
  /-- `return x` with the representation of `returnType`, at every headroom above
  `finalHeadroom` and every floor. -/
  | «return» {headroom : Nat} {floor : FVarId → Nat}
      (fvarId : FVarId)
      (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
      (le : finalHeadroom ≤ headroom) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor (.return fvarId)
  /-- `let y := x.i; next` (`oproj`) with an object result type and `floor y = 0`, at the
  projection identifiers of the generated-main inline header, in an exact program whose
  composites are the generated-main layout. -/
  | projection {headroom : Nat} {floor : FVarId → Nat} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (unclaimed : floor declaration.fvarId = 0)
      (nextReady :
        CountedRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom floor next) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor (.let declaration next)
  /-- `inc x n c false; next` with `n ≤ LEAN_RC_INC_MAX` uses `n` of the headroom and raises the
  floor of `x` by `n` when it is positive. -/
  | inc {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        CountedRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom (CountsAtLeast.raiseFloor floor objectId count)
          next) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom (headroom + count) floor (.inc objectId count check false next)
  /-- `dec x 1 false false none; next` (`lean_dec_ref`) with `1 < floor x`, with `next` at the
  floor `CountsAtLeast.lowerFloor floor`, at the projection identifiers of the release header
  `ids`. -/
  | dec {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {next : Code .impure}
      {ids : CtorReleaseHeaderClight.Identifiers}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some ids.projection.objectLayout)
      (shared : 1 < floor objectId)
      (nextReady :
        CountedRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom (CountsAtLeast.lowerFloor floor) next) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor (.dec objectId 1 false false none next)
  /-- `dec x 1 true false none; next` (`lean_dec`) with `1 < floor x`, with `next` at the floor
  `CountsAtLeast.lowerFloor floor`, on a runtime `IsScalarRuntimeLayer.extend base`, at the
  projection identifiers of the release header `ids`. -/
  | checkedDec {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId}
      {next : Code .impure} {ids : CtorReleaseHeaderClight.Identifiers}
      {base : Runtime.Interface}
      (runtime_eq : runtime = IsScalarRuntimeLayer.extend base)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some ids.projection.objectLayout)
      (shared : 1 < floor objectId)
      (nextReady :
        CountedRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom (CountsAtLeast.lowerFloor floor) next) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor (.dec objectId 1 true false none next)
  /-- `dec x 1 c false none; next` (`lean_dec` or `lean_dec_ref`, emitted as a call of the
  external declarations `header`) with `1 < floor x`, with `next` at the floor
  `CountsAtLeast.lowerFloor floor`, under a runtime that includes the reference-count layer. -/
  | decCall {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {check : Bool}
      {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (shared : 1 < floor objectId)
      (nextReady :
        CountedRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom (CountsAtLeast.lowerFloor floor) next) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor (.dec objectId 1 check false none next)
  /-- `inc x n c true; next`, persistent, for every count and check flag. -/
  | persistentInc {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextReady :
        CountedRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom floor next) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor (.inc objectId count check true next)
  /-- `dec x n c true k; next`, persistent, for every count, check flag and object count, when
  the decrement and deletion steps of the primitives are the concrete relations. -/
  | persistentDec {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {objects : Option Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        CountedRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom floor next) :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor (.dec objectId count check true objects next)

/--
**The counted simulation of a run to the return (claim level 1).**

Every body `code` with `CountedRunReady complete program runtime projectionIds primitives
directContext returnType finalHeadroom headroom floor code` has a counted simulation in `lowered`
from `headroom` to `finalHeadroom` at the fact `CountsAtLeast floor` whose result relation keeps the
counts (`CountedReturnRecursive`), at every function and execution continuation, root world,
`reserved` blocks, root memory, join environment and source result, when the program is the one of
`certified` (`checkedProgramInput`), `directContext` targets LP64 (`directTarget`), the emitted
function names of `lowered.function` are certified (`functionNames`) and the natural literals of
`directContext` fit the target (`compatibility`). The fact is `CountsAtLeast floor`. The steps are those of `Heap/Run.lean`: each
keeps `CountsReady` for every heap object, so the counts at the return are those of the entry after
the increments and decrements of the run; an increment raises the floor of its local
(`CountsAtLeast.increment`) and a decrement takes `CountsAbove (fun y => floor y - 1)`
(`CountsAtLeast.countsAbove`).
-/
theorem CountedRunReady.countedReturnRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom : Nat}
    {lowered : ToClight.LoweredFunction}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (ready :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)} :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CountsAtLeast floor) code := by
  induction ready with
  | «return» fvarId ready le =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId ready le
  | projection projectionIds_eq certificate composites_eq valueShape objectType unclaimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursive certificate
          composites_eq functionNames compatibility valueShape objectType
          (fun atLeast _ _ => atLeast.write_of_eq_zero unclaimed)
          nextRecursive
  | inc includes header small _ nextRecursive =>
      exact
        LocatedEntryRelation.countedIncRecursive (certified := certified)
          includes checkedProgramInput header directTarget functionNames small
          (fun atLeast read step room => atLeast.increment read step room) nextRecursive
  | @dec _ floor _ _ _ decrementRefinement release projectionIds_eq objectLayout shared _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedDecRecursive (certified := certified)
          (floor := fun fvarId => floor fvarId - 1)
          decrementRefinement checkedProgramInput release objectLayout
          (definitionNamesNodup_of certified checkedProgramInput) functionNames
          (Nat.sub_pos_of_lt shared) (fun _ atLeast => atLeast.countsAbove)
          (fun atLeast _ step => atLeast.decrementNonfinal step) nextRecursive
  | @checkedDec _ floor _ _ _ _ runtime_eq decrementRefinement release projectionIds_eq
      objectLayout shared _ nextRecursive =>
      subst runtime_eq projectionIds_eq
      exact
        LocatedEntryRelation.countedCheckedDecRecursive (certified := certified)
          (floor := fun fvarId => floor fvarId - 1)
          decrementRefinement checkedProgramInput release objectLayout
          (definitionNamesNodup_of certified checkedProgramInput) functionNames
          (Nat.sub_pos_of_lt shared) (fun _ atLeast => atLeast.countsAbove)
          (fun atLeast _ step => atLeast.decrementNonfinal step) nextRecursive
  | @decCall _ floor _ _ _ decrementRefinement header includes shared _ nextRecursive =>
      exact
        LocatedEntryRelation.countedDecCallRecursive (certified := certified)
          includes decrementRefinement checkedProgramInput header functionNames
          (fun atLeast =>
            DecrementReady.of_countsAbove (floor := fun fvarId => floor fvarId - 1)
              atLeast.countsAbove (Nat.sub_pos_of_lt shared))
          (fun atLeast read step =>
            atLeast.decrementNonfinal
              (CountsAbove.decrementNonfinal_of_referenceDecrement atLeast.countsAbove
                (floor := fun fvarId => floor fvarId - 1) (Nat.sub_pos_of_lt shared) read
                step))
          nextRecursive
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive nextRecursive
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive decrementRefinement
          nextRecursive

/--
`RunKeepsShapes primitives headroom floor code`: every run of `code` over `primitives`, in every
join environment, from a source state with `CountsAtLeast floor` whose objects lie below `next` and
have room for `headroom` more references (`CountsFit`), keeps every shape of the heap and, when it
returns, ends with the objects below `next` (`ReturnShaped none`).
-/
def RunKeepsShapes (primitives : Runtime.Primitives) (headroom : Nat) (floor : FVarId → Nat)
    (code : Code .impure) : Prop :=
  ∀ {joins : JoinEnv} {state : Runtime.State} {outcome : ExecResult (Runtime.model primitives)},
    CountsAtLeast floor state → CountsFit headroom state → state.HeapBelowNext →
      Exec (Runtime.model primitives) joins state code outcome →
        ReturnShaped (primitives := primitives) none state outcome

namespace RunKeepsShapes

/-- `return x` keeps the shapes at every headroom and floor. -/
theorem «return» {primitives : Runtime.Primitives} {headroom : Nat} {floor : FVarId → Nat}
    (fvarId : FVarId) :
    RunKeepsShapes primitives headroom floor (.return fvarId) := by
  intro joins state outcome _ _ below execution
  obtain ⟨value, -, rfl⟩ := (Exec.return_iff _ _ _ _ _).1 execution
  exact ⟨ShapesKept.refl _, below, Shaped.none _ _⟩

/-- `let y := v; next` keeps the shapes when every evaluation of `v` keeps the source state
(`keeps`), `floor y = 0` and `next` keeps them, at every headroom and floor. -/
theorem letKeep {primitives : Runtime.Primitives} {headroom : Nat} {floor : FVarId → Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    (keeps :
      ∀ {state evaluated : Runtime.State} {value : Runtime.Value},
        EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluated
          value →
        evaluated = state)
    (unclaimed : floor declaration.fvarId = 0)
    (nextShaped : RunKeepsShapes primitives headroom floor next) :
    RunKeepsShapes primitives headroom floor (.let declaration next) := by
  intro joins state outcome above fits below execution
  obtain ⟨evaluated, value, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
  cases keeps evaluation
  have shaped := nextShaped (above.write_of_eq_zero unclaimed) (fits.write _ _) below next
  exact ReturnShaped.prepend (ShapesKept.refl _) shaped

/-- `let y := x.i; next` (`oproj`) keeps the shapes when `floor y = 0` and `next` keeps them, at
every headroom and floor. -/
theorem projection {primitives : Runtime.Primitives} {headroom : Nat} {floor : FVarId → Nat}
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (unclaimed : floor declaration.fvarId = 0)
    (nextShaped : RunKeepsShapes primitives headroom floor next) :
    RunKeepsShapes primitives headroom floor (.let declaration next) :=
  letKeep
    (fun evaluation => by
      rw [valueShape] at evaluation
      obtain ⟨object, -, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 evaluation
      cases projection
      rfl)
    unclaimed nextShaped

/-- `inc x n c false; next` keeps the shapes at the headroom `headroom + n` and every floor when
`next` keeps them at `headroom` and the floor `CountsAtLeast.raiseFloor floor x n`. -/
theorem inc {primitives : Runtime.Primitives} {headroom : Nat} {floor : FVarId → Nat}
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
    (nextShaped :
      RunKeepsShapes primitives headroom (CountsAtLeast.raiseFloor floor objectId count) next) :
    RunKeepsShapes primitives (headroom + count) floor (.inc objectId count check false next) := by
  intro joins state outcome above fits below execution
  obtain ⟨value, incremented, read, increment, next⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).1 execution
  have step := ShapeStep.increment increment
  have room := fits.mono (Nat.le_add_left _ _)
  exact ReturnShaped.prepend step.kept
    (nextShaped (above.increment read increment room) (fits.increment increment)
      (step.belowNext below) next)

/-- `dec x 1 c false none; next` with `1 < floor x` keeps the shapes when the decrement step of
the primitives is the concrete relation and `next` keeps them at the floor
`CountsAtLeast.lowerFloor floor`, at every headroom and check flag. -/
theorem dec {primitives : Runtime.Primitives} {headroom : Nat} {floor : FVarId → Nat}
    {objectId : FVarId} {check : Bool} {next : Code .impure}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (shared : 1 < floor objectId)
    (nextShaped : RunKeepsShapes primitives headroom (CountsAtLeast.lowerFloor floor) next) :
    RunKeepsShapes primitives headroom floor (.dec objectId 1 check false none next) := by
  intro joins state outcome above fits below execution
  obtain ⟨value, decremented, read, decrement, next⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).1 execution
  have nonfinal :=
    CountsAbove.decrementNonfinal_of_referenceDecrement above.countsAbove
      (floor := fun fvarId => floor fvarId - 1) (Nat.sub_pos_of_lt shared) read
      (decrementRefinement.decrement decrement)
  have step := ShapeStep.decrementNonfinal nonfinal
  exact ReturnShaped.prepend step.kept
    (nextShaped (above.decrementNonfinal nonfinal) (fits.decrementNonfinal nonfinal)
      (step.belowNext below) next)

/-- `inc x n c true; next`, persistent, keeps the shapes when `next` keeps them, at every
headroom, floor, count and check flag. -/
theorem persistentInc {primitives : Runtime.Primitives} {headroom : Nat} {floor : FVarId → Nat}
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
    (nextShaped : RunKeepsShapes primitives headroom floor next) :
    RunKeepsShapes primitives headroom floor (.inc objectId count check true next) := by
  intro joins state outcome above fits below execution
  obtain ⟨value, incremented, -, increment, next⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).1 execution
  have step := ShapeStep.increment increment
  exact ReturnShaped.prepend step.kept
    (nextShaped (above.increment_keep increment nofun) (by cases increment; exact fits)
      (step.belowNext below) next)

/-- `dec x n c true k; next`, persistent, keeps the shapes when the decrement step of the
primitives is the concrete relation and `next` keeps them, at every headroom, floor, count, check
flag and object count. -/
theorem persistentDec {primitives : Runtime.Primitives} {headroom : Nat} {floor : FVarId → Nat}
    {objectId : FVarId} {count : Nat} {check : Bool} {objects : Option Nat} {next : Code .impure}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (nextShaped : RunKeepsShapes primitives headroom floor next) :
    RunKeepsShapes primitives headroom floor (.dec objectId count check true objects next) := by
  intro joins state outcome above fits below execution
  obtain ⟨value, decremented, -, decrement, next⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).1 execution
  obtain rfl := decrementRefinement.persistent_state_eq decrement
  exact nextShaped above fits below next

end RunKeepsShapes

/--
A counted run keeps the shapes of the heap: from a source state with `CountsAtLeast floor` whose
objects lie below `next` and have room for `headroom` more references (`CountsFit`), every run of
`code` with `CountedRunReady … headroom floor code`, in
every join environment, keeps every shape of the heap and, when it returns, ends with the objects
below `next` (`ReturnShaped none`). A projection keeps the heap, an increment and a decrement of a
local above its floor change one count (`ShapeStep.increment`, `ShapeStep.decrementNonfinal`), and
a persistent decrement changes nothing.
-/
theorem CountedRunReady.returnShaped
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom : Nat}
    {headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (ready :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor code) :
    ∀ {joins : JoinEnv} {state : Runtime.State}
      {outcome : ExecResult (Runtime.model primitives)},
      CountsAtLeast floor state → CountsFit headroom state → state.HeapBelowNext →
        Exec (Runtime.model primitives) joins state code outcome →
          ReturnShaped (primitives := primitives) none state outcome := by
  induction ready with
  | «return» fvarId => exact RunKeepsShapes.return fvarId
  | projection _ _ _ valueShape _ unclaimed _ nextShaped =>
      exact RunKeepsShapes.projection valueShape unclaimed nextShaped
  | inc _ _ _ _ nextShaped => exact RunKeepsShapes.inc nextShaped
  | dec decrementRefinement _ _ _ shared _ nextShaped
  | checkedDec _ decrementRefinement _ _ _ shared _ nextShaped
  | decCall decrementRefinement _ _ shared _ nextShaped =>
      exact RunKeepsShapes.dec decrementRefinement shared nextShaped
  | persistentInc _ nextShaped => exact RunKeepsShapes.persistentInc nextShaped
  | persistentDec decrementRefinement _ nextShaped =>
      exact RunKeepsShapes.persistentDec decrementRefinement nextShaped

/--
**The counted call of a generated function whose body is a counted run, for heaps of every object
kind (claim level 1).**

Let `callee` be a generated function of the program of `certified` whose body is
`CountedRunReady … callee.directContext callee.declaration.type finalHeadroom headroom floor`.
When `arguments` have the generated types of the parameters of `callee.declaration`
(`typed`) and meet the count floors `floor` in the heap of the caller's source state `state`
(`meets`, `ParametersAtLeast`), `bindParams` binds the parameters to `arguments` in `Source.Model.enter state` giving
`entryState`, and the body runs from `entryState` to `result` in `bodyState`, the Clight function
`callee.lowered.function` has a `CountedClightCallRun` from `headroom` to `finalHeadroom` from
`state` to `Source.Model.leave state bodyState` with `result`, which has the generated type of
`callee.declaration.type`. There is no condition on the kinds of the objects of the heap: the
counts of every object, constructor or not, go from the caller's memory through the body to the
return (`CountedRunReady.countedReturnRecursive`, `CountedClightCallRun.of_countedReturnRecursive`).
-/
theorem lower_countedClightCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {headroom finalHeadroom : Nat} {floor : FVarId → Nat}
    (ready :
      CountedRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom headroom floor callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (meets : ParametersAtLeast floor state.heap callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  exact CountedClightCallRun.of_countedReturnRecursive callee
    (fun _ _ _ _ _ =>
      ready.countedReturnRecursive checkedProgramInput directTarget callee.functionNames
        compatibility)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    (CountsAtLeast.bindParams_enter meets bound) execution

/--
**The caller's heap boundary through a counted call of a counted run (claim level 1).**

`lower_countedClightCallRun`, `CountedRunReady.returnShaped` and
`CountedClightCallRun.heapBoundary_of_returned`: under the premises of
`lower_countedClightCallRun`, the call of `callee.lowered.function` from a caller whose
`HeapBoundary` holds at `headroom` between `state` and `memory` in `allocation`, with every `reserved`
block valid and argument values related to `arguments` and fixed by the cast to the parameter
types, steps to the caller's frame with the result in the temporary, in a world extending `allocation`
and a memory that keeps the `reserved` blocks, where the `HeapBoundary` under the caller's shapes
holds again at `finalHeadroom` with `Source.Model.leave state bodyState`. The heap can hold
objects of every kind; those the body does not touch keep their source objects, and so their
counts.
-/
theorem lower_countedClightCallRun_heapBoundary
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {headroom finalHeadroom : Nat} {floor : FVarId → Nat}
    (ready :
      CountedRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom headroom floor callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (meets : ParametersAtLeast floor state.heap callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState))
    {reserved : Block → Prop} {shapes : ShapeContext} {allocation : BlockAllocation}
    {memory : Memory.State} {argumentValues : List Value} {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {temporary : Clight.Ident}
    (boundary : HeapBoundary projectionIds reserved shapes headroom allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory
        (callee.lowered.function.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal callee.lowered.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      HeapBoundary projectionIds reserved shapes finalHeadroom finalAllocation
        (Source.Model.leave state bodyState) finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result callee.declaration.type := by
  have entryBelow : entryState.HeapBelowNext := by
    obtain ⟨heap_eq, next_eq⟩ := Runtime.State.heap_next_of_bindParams bound
    intro address object lookup
    rw [heap_eq] at lookup
    rw [next_eq]
    exact boundary.invariant.heapBelowNext address object lookup
  exact
    (lower_countedClightCallRun checkedProgramInput callee baseContext_eq ready typed meets bound
      execution).heapBoundary_of_returned boundary valid related casted bound
      (ready.returnShaped (CountsAtLeast.bindParams_enter meets bound)
        ((CountsFit.of_countsReady boundary.counts).of_heap_eq
          (Runtime.State.heap_next_of_bindParams bound).1)
        entryBelow execution)

end CertiLean.CompCert.V318.Concrete.Runtime
