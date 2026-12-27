/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ReleaseKnown
public import CertiLean.Simulation.Concrete.Heap.Covered.Locals

/-!
# `lean_dec_ref_known` calls of the reference-count layer

The counted step of a nonpersistent single decrement `dec x 1 c false (some n)` of a constructor
whose first `n` fields are its object fields, as `LCNF.EmitC` emits it: the call
`lean_dec_ref_known(x, n)` of the runtime header, under any runtime that includes the
reference-count layer (`RefCountRuntimeLayer.Includes`), whose rules are
`Call.heapDecKnownShared` and `Call.heapDecKnownExclusive`:

* `OwnershipDecrement.knownCall_lowering`: the emitted statement is the void call of the
  `lean_dec_ref_known` designator on the local of `x` and the emitted literal of `n`, and the
  designator lowers to the header identifier `OwnershipDecrement.selectedIdentifier header c
  (some n)`;
* `OwnershipDecrementExecution.selectedExternal_known_eq`: the external payload that the header
  declaration resolves to is `RefCountRuntimeLayer.knownExternal`;
* `ReleaseReady.of_ownedLocalsCoveredWith`: the worklist of the object of an owned local of
  `OwnedLocalsCovered` is `ReleaseReady` at the flags `closures`, `bigs` and `scalars`, at every
  count, when the objects that the owned locals reach are uncounted or single-threaded with a
  payload of `Payload.Cascades closures bigs scalars`;
* `ReleaseReady.of_kindHeap`: its case of a heap with present synchronous children
  (`ChildrenPresent`) whose objects satisfy `State.KindHeap kind`, at every payload kind that the
  cascade frees at the flags; `ReleaseReady.of_cascadeHeap` is its case of the heap scope
  (`State.CascadeHeap`, single-threaded constructors);
* `ReferenceDecrement.exists_release_of_known` and `OwnedLocalsCovered.decrementKnownWith`: the
  source decrement is a synchronous release of the value that leaves the object fields past the
  count on the worklist, so it keeps `OwnedLocalsCovered` for the other owned locals and
  `ChildrenPresent`, at a worklist of any flags; `OwnedLocalsCovered.decrementKnown` is its case of
  the heap scope, which it keeps;
* `LocatedEntryRelation.countedDecKnownCallFreeingRecursiveWith`: the step under the entry premises
  `CountsReady`, a pair of facts and one further premise that count writes, releases, erasures,
  frees and target-only activity keep (`KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`,
  `KeepsPreserveTarget`), at every result relation, headroom, frame, Clight tail and lexical root,
  for every `n < 2 ^ 32`, when the objects that the release of the object of `x` may touch are of
  kinds that the cascade frees at every entry of the fact and the further premise (`live`,
  `ReleaseKindsAt`), at the flags `closures`, `bigs`, `scalars` and `containers`, with the closure
  blocks (`closureHeap`), the big-number headers (`bigHeaders`, `MpzHeaders`) and the headers of the
  strings, scalar arrays, files and locks that are not persistent (`scalarHeaders`,
  `PayloadHeaders`), for a file and a lock with the word of a plain class at byte 8, that the
  further premise gives when the flags are set. It asks nothing of the counts of the heap, of
  what `x` holds or of its fields. The call is `GeneratedFunctionStateRelation.exists_knownCall`:
  `lean_dec_ref` of the object when its count is not exclusive, and when it is, the drops of the
  first `n` fields and the free of the block.
* `LocatedEntryRelation.countedDecKnownCallAtRecursiveWith`: its case of a fact that makes the
  worklist `ReleaseReady` (`ReleaseReady.kinds`), with no string, scalar array, file or lock, and
  `countedDecKnownCallRecursiveWith`, the case `bigs := false` of that one. At the premise `True`
  it is a step of `CountedLocatedRecursiveWith` (`countedOfTrueStep`).

All results are operational refinement statements (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
On the LP64 context, the statement emitted for `dec x 1 check false (some objects)`, when `x` is
emitted as the Surface-C local `name` of type `surfaceType`, is the void call of the
`lean_dec_ref_known` designator on that local and the literal that `Direct.natLiteral` emits for
`objects`; under the decrement declarations `header` of the runtime header the designator lowers,
without setup and without changing the lowering state, to the header identifier
`selectedIdentifier header check (some objects)` at the type `void (lean_object *, unsigned)`.
-/
theorem _root_.CertiLean.EmitC.OwnershipDecrement.knownCall_lowering
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {directContext : Direct.Context} {objectId : FVarId} {check : Bool} {objects : Nat}
    {name : String} {surfaceType : Surface.CType} {statement : Surface.Statement}
    (localEmission : directContext.local objectId = .ok (.local name surfaceType))
    (emission : Direct.emitDecrement directContext objectId 1 check (some objects) = .ok statement)
    (loweringState : ToClight.State) :
    ∃ literal, Direct.natLiteral directContext objects = .ok literal ∧
      statement =
        .expression
          (.call
            (Direct.runtimeFunctionWithPrototype OwnershipDecrement.knownLayoutOperation
              .void Direct.objectIndexParameterTypes)
            [.local name surfaceType, literal] .void) ∧
      (ToClight.lowerExpr LP64ClightContext.context
          (Direct.runtimeFunctionWithPrototype OwnershipDecrement.knownLayoutOperation
            .void Direct.objectIndexParameterTypes)).run loweringState =
        .ok
          ({ setup := [],
             value :=
              .variable (OwnershipDecrement.selectedIdentifier header check (some objects))
                (.function
                  (OwnershipDecrement.clightParameters LP64ClightContext.context (some objects))
                  .void Clight.defaultCallingConvention) },
            loweringState) := by
  simp only [Direct.emitDecrement, localEmission, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at emission
  cases literalEmission : Direct.natLiteral directContext objects with
  | error error =>
      rw [literalEmission] at emission
      cases emission
  | ok literal =>
      rw [literalEmission] at emission
      cases emission
      refine ⟨literal, rfl, rfl, ?_⟩
      have typeLowering :
          ToClight.ofType LP64ClightContext.context
              (.function .void Direct.objectIndexParameterTypes) =
            .ok (.function
              (OwnershipDecrement.clightParameters LP64ClightContext.context (some objects))
              .void Clight.defaultCallingConvention) := by
        simp [Direct.objectIndexParameterTypes, OwnershipDecrement.clightParameters,
          OwnershipDecrement.knownLayoutClightParameters, ToClight.ofType, ToClight.ofTypes,
          CertiLean.EmitC.RuntimeHeaderClight.ofType_leanObjectPointer,
          RuntimeHeaderClight.uint32Type, leanObjTagResultType, ToClight.intType,
          Bind.bind, Pure.pure, Except.bind, Except.pure]
      simpa [Direct.runtimeFunctionWithPrototype, ToClight.decayArray, Clight.Expr.typeOf] using
        ToClight.lower_global_expression LP64ClightContext.context loweringState
          OwnershipDecrement.knownLayoutOperation
          (.function .void Direct.objectIndexParameterTypes)
          (OwnershipDecrement.selectedIdentifier header check (some objects))
          (.function
            (OwnershipDecrement.clightParameters LP64ClightContext.context (some objects))
            .void Clight.defaultCallingConvention)
          (OwnershipDecrement.selectedIdentifier_eq header check (some objects)) typeLowering

/-- The external payload of the header declaration that a decrement
`dec x 1 check false (some objects)` calls is `RefCountRuntimeLayer.knownExternal`, the payload of
the rules `Call.heapDecKnownShared` and `Call.heapDecKnownExclusive`. -/
theorem _root_.CertiLean.EmitC.OwnershipDecrementExecution.selectedExternal_known_eq
    (check : Bool) (objects : Nat) :
    (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context check
        (some objects)).external =
      RefCountRuntimeLayer.knownExternal LP64ClightContext.context := rfl

/-- The worklist of the object of an owned local of `OwnedLocalsCovered` is `ReleaseReady` at the
flags `closures`, `bigs` and `scalars`, at every count, when every object that the owned locals
reach is uncounted or single-threaded with a payload of `Payload.Cascades closures bigs scalars`:
the counts cover the owned values and the synchronous heap edges, among which are the references
from constructor fields and closure arguments (`State.heapRefs_le_heapOwnedCount`); a string or a
scalar array names nothing. -/
theorem _root_.CertiLean.Runtime.ReleaseReady.of_ownedLocalsCoveredWith
    {closures bigs scalars : Bool}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {objectId : FVarId}
    {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned) (read : source.read objectId = some (.heap address))
    (scope : ∀ address,
      CertiLean.Runtime.Reaches source (owned.filterMap source.read) address →
        ∃ object, source.heap address = some object ∧
          (object.header.references = .uncounted ∨
            ∃ references, object.header.references = .singleThreaded references ∧
              object.payload.Cascades closures bigs scalars)) :
    CertiLean.Runtime.ReleaseReady source [.heap address] closures bigs scalars := by
  have root : CertiLean.Runtime.Value.heap address ∈ owned.filterMap source.read :=
    List.mem_filterMap.mpr ⟨objectId, member, read⟩
  intro reached reaches
  have reaches' : CertiLean.Runtime.Reaches source (owned.filterMap source.read) reached :=
    reaches.mono fun named named_member => by
      rw [List.mem_singleton] at named_member
      rw [named_member]
      exact root
  obtain ⟨object, lookup, kind⟩ := scope reached reaches'
  refine ⟨object, lookup, ?_⟩
  rcases kind with uncounted | ⟨references, single, cascades⟩
  · exact .inl uncounted
  · refine .inr (.inr ⟨references, single, cascades, ?_⟩)
    have cover := ready.covers reached object references lookup (by rw [single]; rfl)
    have edges := source.heapRefs_le_heapOwnedCount reached
    have roots : [CertiLean.Runtime.Value.heap address].count (.heap reached) ≤
        CertiLean.Runtime.ownedAddressCount reached (owned.filterMap source.read ++ frame) := by
      by_cases same : address = reached
      · subst same
        simp only [List.count_singleton_self]
        exact CertiLean.Runtime.ownedAddressCount_pos_of_mem (List.mem_append_left _ root)
      · simp [same]
    simp only [CertiLean.Runtime.ownedAddressCount_nil, Nat.add_zero] at cover
    omega

/-- The worklist of the object of an owned local of `OwnedLocalsCovered` is `ReleaseReady` at the
flags `closures`, `bigs` and `scalars` in a heap whose objects have present synchronous children
(`Source.Ownership.Invariant.ChildrenPresent`) and satisfy `State.KindHeap kind`, at every payload
kind `kind` whose payloads the release cascade frees at these flags (`cascades`,
`Payload.Cascades`): every object that the owned locals reach is allocated, so
`ReleaseReady.of_ownedLocalsCoveredWith` applies. -/
theorem _root_.CertiLean.Runtime.ReleaseReady.of_kindHeap
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {objectId : FVarId}
    {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
    {kind : CertiLean.Runtime.Payload → Prop} {closures bigs scalars : Bool}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned) (read : source.read objectId = some (.heap address))
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (heap : source.KindHeap kind)
    (cascades : ∀ payload, kind payload → payload.Cascades closures bigs scalars) :
    CertiLean.Runtime.ReleaseReady source [.heap address] closures bigs scalars :=
  CertiLean.Runtime.ReleaseReady.of_ownedLocalsCoveredWith ready member read
    fun reached reaches => by
      have present : (source.heap reached).isSome :=
        reaches.allocated (fun _ root => ready.live _ (List.mem_append_left _ root))
          fun lookup named => by
            obtain ⟨_, synchronous, field⟩ := CertiLean.Runtime.Payload.refsTo_pos named
            obtain ⟨_, synchronous', present⟩ := children _ _ lookup
            rw [synchronous] at synchronous'
            cases synchronous'
            exact present _ field
      obtain ⟨object, lookup⟩ := Option.isSome_iff_exists.mp present
      exact ⟨object, lookup, (heap reached object lookup).imp_right
        fun ⟨references, single, payload⟩ => ⟨references, single, cascades _ payload⟩⟩

/-- The worklist of the object of an owned local of `OwnedLocalsCovered` is `ReleaseReady` in a
heap whose objects have present synchronous children
(`Source.Ownership.Invariant.ChildrenPresent`) and are uncounted or single-threaded constructors
(`State.CascadeHeap`): `ReleaseReady.of_kindHeap` at constructor payloads. -/
theorem _root_.CertiLean.Runtime.ReleaseReady.of_cascadeHeap
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {objectId : FVarId}
    {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned) (read : source.read objectId = some (.heap address))
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (cascade : source.CascadeHeap) :
    CertiLean.Runtime.ReleaseReady source [.heap address] :=
  CertiLean.Runtime.ReleaseReady.of_kindHeap ready member read children cascade.kindHeap
    fun _ constructor => .inl constructor

/-- A nonpersistent single decrement with a known object count of a value whose object, if any,
has a `ReleaseReady` worklist at any flags `closures` and `bigs`, on a heap below its frontier,
is a synchronous release of the value that leaves the object fields past the count on the
worklist: none when the count is not exclusive (`ReferenceDecrement.knownShared`), and when it is,
the final step on the constructor followed by the release of its first `objects` fields
(`ReferenceDecrement.knownExclusive_release`). The release needs neither premise (`_ready`,
`_bounded`): `knownExclusive_release` holds on every heap. -/
theorem _root_.CertiLean.Runtime.ReferenceDecrement.exists_release_of_known
    {value : CertiLean.Runtime.Value} {check : Bool} {objects : Nat} {closures bigs : Bool}
    {state later : CertiLean.Runtime.State}
    (_ready : ∀ address, value = .heap address →
      CertiLean.Runtime.ReleaseReady state [.heap address] closures bigs)
    (_bounded : state.HeapBelowNext)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) state later) :
    ∃ rest, CertiLean.Runtime.SynchronousRelease [value] state rest later := by
  have known := step
  cases step with
  | knownShared _ _ _ release => exact ⟨[], release⟩
  | @knownExclusive _ _ _ _ _ _ _ objectFields _ _ _ lookup payload single _ _ =>
      obtain ⟨_, run⟩ := known.knownExclusive_release lookup payload single
      refine ⟨objectFields.drop objects, .tail (.final lookup (single ▸ .singleThreaded)
        (by rw [payload]; rfl)) ?_⟩
      rw [List.append_nil]
      simpa only [List.take_append_drop, List.nil_append] using
        run.append (objectFields.drop objects)

/-- A nonpersistent single decrement with a known object count of the value of the first owned
local `objectId`, at `OwnedLocalsCovered` with present synchronous children (`ChildrenPresent`),
when the worklist of its object is `ReleaseReady` at any flags `closures` and `bigs` (`worklist`),
keeps `OwnedLocalsCovered` for the other owned locals `kept` and `ChildrenPresent`, and is a
synchronous release of the value (`ReferenceDecrement.exists_release_of_known`).
`OwnedLocalsCovered` after it is `OwnedLocalsCovered.decrement`, which holds at every known object
count. -/
theorem _root_.CertiLean.Runtime.OwnedLocalsCovered.decrementKnownWith
    {frame : List CertiLean.Runtime.Value} {objectId : FVarId} {kept : List FVarId}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {check : Bool}
    {objects : Nat} {closures bigs : Bool}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame (objectId :: kept) state)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent state)
    (worklist : ∀ address, value = .heap address →
      CertiLean.Runtime.ReleaseReady state [.heap address] closures bigs)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) state later) :
    CertiLean.Runtime.OwnedLocalsCovered frame kept later ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent later ∧
      ∃ rest, CertiLean.Runtime.SynchronousRelease [value] state rest later := by
  have entry : CertiLean.Source.Ownership.Invariant.Entry
      (value :: (kept.filterMap state.read ++ frame)) state state := by
    have h : CertiLean.Source.Ownership.Invariant.Entry _ state state := ready
    rw [List.filterMap_cons_some read, List.cons_append] at h
    exact h
  obtain ⟨address, rfl⟩ : ∃ address, value = .heap address := by
    cases step <;> exact ⟨_, rfl⟩
  obtain ⟨rest, release⟩ := step.exists_release_of_known worklist entry.below
  have covers : state.Covers (kept.filterMap state.read ++ frame) [.heap address] := by
    intro address object references lookup counted
    have h := entry.covers address object references lookup counted
    simp only [CertiLean.Runtime.ownedAddressCount_cons,
      CertiLean.Runtime.ownedAddressCount_nil] at h ⊢
    omega
  have releasable := CertiLean.Source.Ownership.Invariant.ReleasableExcept.release
    (.of_covers entry.below covers children fun value' member => by
      rw [List.mem_singleton.mp member]
      exact entry.live address List.mem_cons_self) release
  exact ⟨ready.decrement read step, releasable.childrenPresent, rest, release⟩

/-- A nonpersistent single decrement with a known object count of the value of the first owned
local `objectId`, at `OwnedLocalsCovered` in the heap scope (`ChildrenPresent` and
`State.CascadeHeap`), keeps `OwnedLocalsCovered` for the other owned locals `kept` and the heap
scope, and is a synchronous release of the value: `OwnedLocalsCovered.decrementKnownWith`, whose
worklist is `ReleaseReady.of_cascadeHeap`. -/
theorem _root_.CertiLean.Runtime.OwnedLocalsCovered.decrementKnown
    {frame : List CertiLean.Runtime.Value} {objectId : FVarId} {kept : List FVarId}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {check : Bool}
    {objects : Nat} (ready : CertiLean.Runtime.OwnedLocalsCovered frame (objectId :: kept) state)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent state)
    (cascade : state.CascadeHeap) (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) state later) :
    CertiLean.Runtime.OwnedLocalsCovered frame kept later ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent later ∧ later.CascadeHeap ∧
      ∃ rest, CertiLean.Runtime.SynchronousRelease [value] state rest later := by
  obtain ⟨kept', children', rest, release⟩ := ready.decrementKnownWith children
    (fun address heap => CertiLean.Runtime.ReleaseReady.of_cascadeHeap ready
      List.mem_cons_self (heap ▸ read) children cascade) read step
  exact ⟨kept', children', cascade.release release, rest, release⟩

namespace LocatedEntryRelation

section DecKnownCall

variable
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {objects : Nat}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}

include includes decrementRefinement checkedProgramInput header directTarget functionNames

/--
**The known-layout decrement of an object of a freed kind.** A nonpersistent single decrement
`dec x 1 check false (some objects)` with `objects < 2 ^ 32`, emitted as
`lean_dec_ref_known(x, objects)` and lowered to the external declaration of the runtime header
`header`, extends a simulation of its continuation `next` under the entry premises
`CountsReady headroom`, `nextFact` and `extra` to one of `dec x 1 check false (some objects); next`
under `CountsReady headroom`, `fact` and `extra`, at every result relation `resultRelation` and
frame, at every Clight tail `clightTail` after the decrement and every lexical root `root`, under
any runtime that includes the reference-count layer (`includes`).

At every entry with `fact` and `extra` where `x` names a heap object, every object that its release
may free is of a kind that the cascade frees (`live`,
`ReleaseKindsAt ... closures bigs scalars containers`: a
constructor or of a kind of a flag that is set; at `containers = true` the arrays, thunks and
references of the heap have their words at their blocks, `ContainersHeld`), and every source
decrement of the value of `x` from a state with `fact` reaches a state with `nextFact`
(`transport`). There is no premise on the counts of the heap, on the value of `x` or on its fields.
In particular the C code frees the constructor after its fields and the source release of the
fields may be run with the constructor already erased, whatever the counts are: the source rule
looks the constructor up after the release of each field, so none of them freed it
(`ReferenceDecrement.knownExclusive_release`).

The premise `extra` is kept by count writes (`KeepsDecrement`, `extraDecrement`), releases
(`KeepsRelease`, `extraRelease`), the erasure of a live source object (`KeepsErase`, `extraErase`),
the free of a block that no live source object embeds into (`KeepsFree`, `extraFree`) and
target-only activity that preserves every existing block (`KeepsPreserveTarget`, `extraPreserve`),
and it gives, for each flag that is set, what the C release reads: at `closures = true` the source
closures are related to their blocks (`closureHeap`, `EmbeddedClosureHeapRelation`), at
`bigs = true` the big numbers of the heap have their headers (`bigHeaders`, `MpzHeaders`), and at
`scalars = true` its strings, scalar arrays, files and locks that are not persistent have theirs, a
file and a lock with the word of a plain class at byte 8 (`scalarHeaders`, `PayloadHeaders`); at a
flag that is `false` the premise is `nofun`.

The source decrement names a heap object (`ReferenceDecrement.knownShared` or `.knownExclusive`),
and the target call is `GeneratedFunctionStateRelation.exists_knownCall`:
`Call.heapDecKnownShared` when the count is not exclusive, and `Call.heapDecKnownExclusive`, the
drops of the first `objects` fields and the free of the block, when it is; both branches carry every
premise of the five classes, and the final memory keeps every reserved block of the frame, since the
caller reserves no block of a live object. The primitive decrement refines the concrete one
(`decrementRefinement`), `checkedProgramInput` fixes the checked program, `directTarget` the
emitter target and `functionNames` the function's emitted names.
-/
theorem countedDecKnownCallFreeingRecursiveWith
    {closures bigs scalars containers : Bool}
    (fit : objects < 2 ^ 32)
    (live :
      ∀ {allocation : BlockAllocation} {source : Runtime.State} {memory : Memory.State}
        {address : SourceAddress}, fact source → extra allocation source memory →
          source.read objectId = some (.heap address) →
            ReleaseKindsAt allocation source memory [.heap address] closures bigs scalars
              containers)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source
            later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraErase : KeepsErase extra)
    (extraFree : KeepsFree extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (bigHeaders :
      bigs = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          MpzHeaders allocation source memory)
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false (some objects) next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  have decrement := decrementRefinement.decrement decrementStep
  obtain ⟨address, rfl⟩ : ∃ address, value = .heap address := by
    cases decrement <;> exact ⟨_, rfl⟩
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead (by intro _ equality; cases equality)
      read.argumentEmission
  obtain ⟨literal, literalEmission, statement_eq, functionLowering⟩ :=
    OwnershipDecrement.knownCall_lowering header read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    NatLiteralTargetSupport.toCompatibility NatLiteralTargetSupport.lp64 directTarget
  have argumentsLowering :=
    OwnershipIncrement.lower_two_expression_list LP64ClightContext.context loweringState
      (.local read.sourceName read.sourceSurfaceType) literal
      (ToClight.decayArray (ToClight.localExpr read.sourceBinding))
      (emittedNatLiteralClightExpr LP64ClightContext.context objects)
      read.toTargetRead.lowerExpression
      (lowerEmittedNatLiteral directContext LP64ClightContext.context compatibility objects
        literal loweringState literalEmission)
  have pointer :
      read.targetValue = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp read.valueRelated).2
  have wordNat : (UInt32.ofNat objects).toNat = objects := by
    simp [Nat.mod_eq_of_lt fit]
  have relation := located.entry.invariant.state
  have released := (live holds extraHolds valueRead).kinds
  obtain ⟨finalMemory, known, finalRelation, finalCounts, keeps, agree, frame⟩ :=
    relation.exists_knownCall runtime counts released.1
      (by rw [wordNat]; exact decrement) (fun isTrue => closureHeap isTrue extraHolds)
      (fun isTrue => bigHeaders isTrue extraHolds) (fun isTrue => scalarHeaders isTrue extraHolds)
      released.2
  have preservation := Memory.State.PreservesExistingBlocks.refl finalMemory
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    finalRelation.preserveTarget preservation
  have childLocated :=
    located.afterDecrement reads agree finalRelation.callerLocals extension preservation
      laterRelation parentEmission childEmission functionLowering argumentsLowering
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (finalCounts.preserveTarget finalRelation.runtime extension preservation)
      (transport holds valueRead decrement)
      (extraPreserve finalRelation.runtime extension preservation
        (keeps extra extraDecrement extraRelease extraErase extraFree extraHolds))
      (sourceTyped.ofReads reads)
      (rootExtension.trans extension)
      (rootFrame.trans (frame reserved (relation.runtime.avoidsLive allocationAvoids)))
      nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let selected :=
    OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context check
      (some objects)
  let target :=
    OwnershipDecrementExecution.resolvedDecrementTarget (temps := targetTemps)
      certified header globalLaws (functionClassification program runtime) check (some objects)
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (functionNames.runtimeIdentifierAbsent (OwnershipDecrement.operation check (some objects))
          (OwnershipDecrement.selectedIdentifier header check (some objects))
          (OwnershipDecrementFunctionNames.generatedNameSeparation check (some objects))
          (OwnershipDecrement.selectedIdentifier_eq header check (some objects)))))
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some
          (.external selected.external
            (OwnershipDecrement.clightParameters LP64ClightContext.context (some objects)) .void
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq]
    exact congrArg some selected.fundef_eq
  have literalCast :
      (clightModel program runtime).cast
          (emittedNatLiteralValue (clightModel program runtime) LP64ClightContext.context
            objects)
          (emittedNatLiteralClightExpr LP64ClightContext.context objects).typeOf
          RuntimeHeaderClight.uint32Type targetMemory =
        some (.int (UInt32.ofNat objects)) := by
    have cast := emittedConstructorNaturalCast program runtime objects targetMemory
    rw [emittedConstructorNaturalValue_of_lt (by omega)] at cast
    exact cast
  have arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
        targetMemory
        [ToClight.decayArray (ToClight.localExpr read.sourceBinding),
          emittedNatLiteralClightExpr LP64ClightContext.context objects]
        (OwnershipDecrement.clightParameters LP64ClightContext.context (some objects))
        [read.targetValue, .int (UInt32.ofNat objects)] :=
    ClightSemantics.EvalExprList.cons read.evaluation
      (read.toTargetRead.objectPointerCast objectType)
      (ClightSemantics.EvalExprList.cons
        (evalEmittedNatLiteral _ _ _ _ _ objects) literalCast
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program runtime) (locals := targetLocals)
          (temps := targetTemps) (memory := targetMemory)))
  have call :
      runtime.externalCall selected.external [read.targetValue, .int (UInt32.ofNat objects)]
        targetMemory runtime.emptyTrace .undefined finalMemory := by
    rw [pointer, OwnershipDecrementExecution.selectedExternal_known_eq]
    exact includes.call known
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.externalCall child.simulation
      (.decrement valueRead decrementStep child.simulation.sourceExecution)
      parentEmission functionLowering argumentsLowering target.target.classify
      target.target.evaluateFunction arguments findFunction call
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .decrement resources
    }⟩

/--
`countedDecKnownCallFreeingRecursiveWith` at a fact that makes the worklist of the object of `x`
`ReleaseReady` at the flags `closures` and `bigs` (`live`: the counts cover the references of the
heap and the worklist, `ReleaseReady.kinds`), with no string, scalar array, file or lock in the
release.
-/
theorem countedDecKnownCallAtRecursiveWith
    {closures bigs : Bool}
    (fit : objects < 2 ^ 32)
    (live :
      ∀ {source : Runtime.State} {address : SourceAddress}, fact source →
        source.read objectId = some (.heap address) →
          CertiLean.Runtime.ReleaseReady source [.heap address] closures bigs)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source
            later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraErase : KeepsErase extra)
    (extraFree : KeepsFree extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (bigHeaders :
      bigs = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          MpzHeaders allocation source memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false (some objects) next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedDecKnownCallFreeingRecursiveWith (scalars := false) (containers := false) includes
    decrementRefinement checkedProgramInput header directTarget functionNames fit
    (fun holds _ read => (live holds read).kinds) transport extraDecrement extraRelease extraErase
    extraFree extraPreserve closureHeap bigHeaders nofun nextRecursive

/--
`countedDecKnownCallAtRecursiveWith` at `bigs := false`: the release frees no big number, so the
step needs no header premise.
-/
theorem countedDecKnownCallRecursiveWith
    {closures : Bool}
    (fit : objects < 2 ^ 32)
    (live :
      ∀ {source : Runtime.State} {address : SourceAddress}, fact source →
        source.read objectId = some (.heap address) →
          CertiLean.Runtime.ReleaseReady source [.heap address] closures)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source
            later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraErase : KeepsErase extra)
    (extraFree : KeepsFree extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false (some objects) next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedDecKnownCallAtRecursiveWith includes decrementRefinement checkedProgramInput header
    directTarget functionNames fit live transport extraDecrement extraRelease extraErase extraFree
    extraPreserve closureHeap nofun nextRecursive

end DecKnownCall

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
