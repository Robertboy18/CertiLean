/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CallRun
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Simulation.Concrete.Heap.CoveredLocals
import CertiLean.Simulation.Concrete.Heap.CoveredShare
import CertiLean.Simulation.Concrete.Heap.CoveredStore
import CertiLean.Simulation.Concrete.Heap.DecrementKnown
import CertiLean.Simulation.Concrete.SelfTail.Bind

/-!
# Counted runs whose `inc` and `dec` run at every count, on owned locals covered by their counts

The counted body recursion on the fact `CoveredFact frame owned`: `OwnedLocalsCovered frame owned`
(`Heap/CoveredLocals.lean`) with the heap scope `Source.Ownership.Invariant.ChildrenPresent` and
`State.CascadeHeap`. Unlike `CountsAtLeast floor` (`CountedCallRunReady`), it fixes no count of a
local, so a nonpersistent `dec` of an owned local runs at every count, the final one included,
and unlike `OwnedLocalsReady` (`LocalsRunReady`) it is kept across calls.

* `Source.Ownership.Invariant.Entry.sublist`: `Entry` holds for every sublist of its tokens.
* `CallContract signature objects call`: the ownership contract of a call relation of the counted
  model, at the borrow flags and the increment cost that `signature` gives the callee and the
  object positions `objects`. A call from a state at `Source.Ownership.Invariant.Entry` (at the
  state itself) for the arguments at the owned positions of the borrow flags (`ownedArguments`)
  and a frame of values the caller keeps, in the heap scope, whose counts have room for
  `headroom + cost` (`CountsFit`), with every argument allocated and no unboxed scalar at an
  object parameter (`ObjectArgumentsBoxed`), keeps the caller's reads and returns in a state at
  `Entry` for the result and the same frame, in the heap scope, with room for `headroom`, and
  with no unboxed scalar result when the callee's result is an object. The room is in the
  contract because the heap scope alone is not kept by a callee's `inc`: a single-threaded count
  without room saturates to the stuck count, which `State.CascadeHeap` excludes.
* `OwnedLocalsCovered.call_frame`: under `CallContract`, a call whose owned arguments are the
  values of the consumed locals keeps `OwnedLocalsCovered`, the heap scope and the room less the
  cost for the kept locals and the result, bound to a new local.
* `OwnedLocalsCovered.returned`: at `return x` of an owned local, `Entry` for its value and the
  frame (the other owned references are leaked, `Entry.sublist`).
* `OwnedLocalsCovered.writeOwned` and `writeOwnedShared` (`Heap/CoveredShare.lean`): a new local
  whose value is not a heap reference is an owned local, any number of times, since it owns no
  address.
* `LocatedEntryRelation.coveredDecCallRecursive`, `.coveredDecKnownCallRecursive`,
  `.coveredIncRecursive`, `.coveredProjectionLetRecursive` and `.coveredCallLetRecursive`: the
  node rules of `countedDecCallRecursive`, `countedDecKnownCallRecursiveWith` (at `True`),
  `countedIncRecursive`, `countedProjectionLetRecursive` and `countedCallLetRecursive` at
  `CoveredFact`, whose inputs are the steps of `Heap/CoveredLocals.lean`,
  `OwnedLocalsCovered.decrementKnown` and `OwnedLocalsCovered.call_frame`.
* `coveredArguments`: the argument premise of the call rule for variable arguments that are
  owned locals or locals whose heap values are allocated.
* `scalarLiteralLet_unheaped`, `unboxLet_unheaped`, `naturalLet_unheaped`: the `let` of an
  unboxed scalar literal, an unbox at every type and the `let` of a `Nat` literal below
  `UInt32.size` keep the state and give a value that is not a heap reference.
* `CoveredCallRuns program runtime projectionIds primitives signatures`: the calls of the counted
  declarations `signatures` at `CoveredFact`: runs that keep the caller's reads and are counted
  Clight runs of their generated functions (`run`), and that keep `CallContract` at the borrow
  flags of their parameters and their costs (`contract`).
* `ObjectLocalsBoxed context owned state`: no owned local of an object type in `context` holds
  an unboxed scalar; it holds at a callee's entry (`ObjectLocalsBoxed.bindParams`) and is kept by
  every node of `CoveredRunReady`, so a constructor of owned object locals gets no scalar field
  (`CoveredFact.constructorLet`).
* `CoveredRunReady`: the bodies of `return` of an owned local, projection, nonpersistent and
  persistent `inc` and `dec`, call, scalar literal, `UInt8`, `UInt16` and `UInt32` unbox,
  `uint8_t` `cases` nodes (on the C `if` and the switch routes), `Nat` literals below
  `UInt32.size` and constructors of owned object locals, whose soundness
  `CoveredRunReady.countedReturnRecursive` is a counted simulation at `CoveredFact` when the calls
  are `CoveredCallRuns`.
* `LocatedEntryRelation.coveredCallLetRecursiveAbove`, `CoveredCallRunsAbove above`,
  `CoveredCallRuns.above` and `CoveredRunReady.countedReturnRecursiveAbove`: the call rule and the
  soundness of `CoveredRunReady` when the callees run only from caller worlds of a premise `above`
  (`CountedClightCallRunAbove`), which holds at every world and memory reached from the root;
  `coveredCallLetRecursive` and `CoveredRunReady.countedReturnRecursive` are their instances at the
  premise that always holds.
* `CoveredRunReady.returns`: the source half of `CoveredCallRuns.contract`, for all programs: a
  run of a `CoveredRunReady` body from the covered fact, `ObjectLocalsBoxed` and room for its
  headroom returns at `Entry` for the result and the frame, in the heap scope, with room for its
  final headroom, and with no unboxed scalar result at an object result type.
* `lower_coveredCallClightCallReturn`, `lower_coveredCallClightCallRun`: a `CoveredRunReady`
  body of a generated callee, entered at `CoveredFact`, is a counted Clight call of the callee:
  the target half of `CoveredCallRuns.run` for the calls of a module.
* `CoveredRunReady.withCall`: `CoveredRunReady` at another call relation.
* `CoveredFact.bindParams`: the covered fact at the callee's entry, for its owned parameters, from
  `Entry` for the owned arguments and a frame, in the heap scope (`filterMap_ownedArguments`).
* `CountsFit.release`, `CountsFit.decrement`: a synchronous release and a nonpersistent `dec`
  with no known object count keep `CountsFit`, the room of `State.CascadeHeap.increment`.
* `CoveredCall projectionIds signature values state finalState result`: the outcome of one call
  of a counted declaration: it keeps the reads, and from `Entry` for the owned arguments and a
  frame, in the heap scope, with the arguments allocated, it is a top-level counted Clight call
  of the generated function (`CountedClightCallReturn`) and returns at `Entry` for the result and
  the frame, in the heap scope, with room for `headroom` from room for `headroom + cost`.
* `CoveredCallRuns.of_calls`: a call relation whose calls of the signatures have the outcome
  `CoveredCall` is `CoveredCallRuns`.
* `CoveredModule projectionIds primitives P signatures`: the module `P` whose declarations of
  the signatures are their callees, with distinct parameter names, no primitive call of their
  names, and bodies `CoveredRunReady` at their owned parameters for every frame and room.
* `CoveredModule.coveredCalls` and `CoveredModule.coveredCallRuns`, for all programs: the closed
  calls of a covered module (`Source.closedCall`) have the outcome `CoveredCall`, so they are
  `CoveredCallRuns`. By `Source.closedCall_induction`: the callee's body runs from
  `CoveredFact.bindParams` at its entry, its target half is `lower_coveredCallClightCallReturn` and
  its source half `CoveredRunReady.returns`, and leaving the callee's frame keeps the heap.

The instances in the tests are the module with no signature, the module `EndToEnd.FieldOf` at
the signature of `field`, whose body makes no call (the argument of the call in `fieldOf` is a
borrowed parameter), the module `EndToEnd.ToneOf` at the signature of `tone`, a `cases` on a
`uint8_t` parameter with literal alternatives, whose caller `toneOf` is covered by the `call`
constructor, and the module of `field` and `fieldOfOwned`, whose body releases its owned argument
with a `dec` after the call (`Heap.OwnedCallCovered`; certify proves such modules by the covered
route, `Tactic.Certify.CoveredRoute`). A body with another node (a box, a `cases` on an object, a
join point, a constructor with a borrowed or scalar argument) or with
a call argument that is not an owned local of the caller is not `CoveredRunReady`. The release of
objects other than constructors and of thread-shared counts, which `State.CascadeHeap` excludes, is
not covered. `return` of a borrowed local is not covered: the caller would receive a reference that
no count covers.
-/

namespace CertiLean.Source.Ownership.Invariant

/-- `Entry` holds for every sublist of its tokens: dropping owned references lowers the owned
count of each address (`ownedAddressCount_le_of_sublist`), and `State.Covers` is a `≤`. The
dropped references are leaked, not released. -/
theorem Entry.sublist {tokens tokens' : List Runtime.Value} {logical counted : Runtime.State}
    (entry : Entry tokens logical counted) (sublist : tokens'.Sublist tokens) :
    Entry tokens' logical counted :=
  ⟨entry.rel, entry.below, fun address object references lookup count => by
      have le := Runtime.ownedAddressCount_le_of_sublist sublist address
      have cover := entry.covers address object references lookup count
      omega,
    fun address member => entry.live address (sublist.subset member)⟩

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.Runtime

open Lean

/-- The arguments `arguments` at the owned positions of the borrow flags `flags` (`false` is
owned), in order. -/
def ownedArguments {α : Type} (flags : List Bool) (arguments : List α) : List α :=
  (flags.zip arguments).filterMap fun (borrow, value) => if borrow then none else some value

/-- The owned arguments are a sublist of the arguments. -/
theorem ownedArguments_sublist {α : Type} :
    ∀ (flags : List Bool) (arguments : List α), (ownedArguments flags arguments).Sublist arguments
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.Sublist.refl _
  | borrow :: flags, argument :: arguments => by
      have rest := ownedArguments_sublist flags arguments
      unfold ownedArguments at rest ⊢
      cases borrow
      · simpa [List.zip_cons_cons] using rest.cons_cons argument
      · simpa [List.zip_cons_cons] using rest.cons argument

/-- No argument at an object position is an unboxed scalar: `objects` says, position by position,
whether the parameter has an object type. -/
def ObjectArgumentsBoxed (objects : List Bool) (arguments : List Value) : Prop :=
  ∀ argument, (true, argument) ∈ objects.zip arguments → ∀ scalar, argument ≠ .scalar scalar

/-- The ownership contract of a call relation `call` of the counted model, at the borrow flags
and the increment cost that `signature` gives its callees: a call of a callee with flags `flags`
and cost `cost`, from a state at `Source.Ownership.Invariant.Entry` (at the state itself) for the
owned arguments and any frame `frame` of values the caller keeps, whose objects have present
synchronous children and are uncounted or single-threaded constructors, whose counts have room
for increments by `headroom + cost` in total (`CountsFit`) below the largest count
(`1 + (headroom + cost) < 2 ^ 31`), with every argument allocated and no unboxed scalar at a
parameter of object type (`ObjectArgumentsBoxed`, at the object positions `(objects callee).1`),
keeps the caller's reads and returns in a state at `Entry` for the result
and `frame` with the same two heap conditions and room for `headroom`, and returns no unboxed
scalar when the result has an object type (`(objects callee).2`). The room is a premise because a
single-threaded count without room saturates at an increment to the stuck count, which
`State.CascadeHeap` excludes. -/
def CallContract (signature : Name → Option (List Bool × Nat))
    (objects : Name → List Bool × Bool)
    (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ (callee : Name) (flags : List Bool) (cost : Nat) (arguments : List Value)
    (state state' : State) (result : Value) (frame : List Value) (headroom : Nat),
    signature callee = some (flags, cost) → call callee arguments state state' result →
    Source.Ownership.Invariant.Entry (ownedArguments flags arguments ++ frame) state state →
    Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
    CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state →
    (∀ address, Value.heap address ∈ arguments → (state.heap address).isSome) →
    ObjectArgumentsBoxed (objects callee).1 arguments → 1 + (headroom + cost) < 2 ^ 31 →
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
        Source.Ownership.Invariant.Entry (result :: frame) state' state' ∧
        Source.Ownership.Invariant.ChildrenPresent state' ∧ state'.CascadeHeap ∧
        CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom state' ∧
        ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar)

/-- The frame of a call on `OwnedLocalsCovered`: under `CallContract`, a call whose arguments at
the owned positions are the values of the locals `consumed`, from room for `headroom + cost`
below the largest count,
keeps `OwnedLocalsCovered` for the result, bound to `resultId`, and the locals `kept`, with the
same frame, the heap conditions `ChildrenPresent` and `State.CascadeHeap`, and room for
`headroom`; the call keeps the reads, and its result is no unboxed scalar when `objects` gives
the callee an object result. -/
theorem OwnedLocalsCovered.call_frame {signature : Name → Option (List Bool × Nat)}
    {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop} {callee : Name}
    {flags : List Bool} {cost headroom : Nat} {consumed kept : List FVarId}
    {frame arguments : List Value} {state later : State} {result : Value} {resultId : FVarId}
    (ready : OwnedLocalsCovered frame (consumed ++ kept) state)
    (contract : CallContract signature objects call)
    (flags_eq : signature callee = some (flags, cost))
    (scope : Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state)
    (owned : ownedArguments flags arguments = consumed.filterMap state.read)
    (allocated : ∀ address, Value.heap address ∈ arguments → (state.heap address).isSome)
    (boxedArguments : ObjectArgumentsBoxed (objects callee).1 arguments)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (run : call callee arguments state later result)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    OwnedLocalsCovered frame (resultId :: kept) (later.write resultId result) ∧
      Source.Ownership.Invariant.ChildrenPresent (later.write resultId result) ∧
      (later.write resultId result).CascadeHeap ∧
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom
        (later.write resultId result) ∧
      (∀ fvarId, later.read fvarId = state.read fvarId) ∧
      ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar) := by
  have entry :
      Source.Ownership.Invariant.Entry ((consumed ++ kept).filterMap state.read ++ frame) state
        state := ready
  rw [List.filterMap_append, List.append_assoc, ← owned] at entry
  obtain ⟨reads, entry', children', cascade', fits', boxedResult⟩ :=
    contract callee flags cost arguments state later result (kept.filterMap state.read ++ frame)
      headroom flags_eq run entry scope fits allocated boxedArguments bounded
  have same : later.read = state.read := funext reads
  have head : (later.write resultId result).read resultId = some result := by
    rw [State.read_write]
    simp
  have values : (resultId :: kept).filterMap (later.write resultId result).read =
      result :: kept.filterMap state.read := by
    rw [List.filterMap_cons, head, Source.Ownership.Invariant.filterMap_read_write fresh, same]
  refine ⟨?_, children'.write resultId result, cascade'.write resultId result, fits', reads,
    boxedResult⟩
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [values, List.cons_append]
  exact entry'.write resultId result

/-- At `return x` of an owned local `x` that reads `value`, `OwnedLocalsCovered frame owned`
gives `Entry` for `value` and the frame: `x` brings its token to the front and the tokens of the
other owned locals are dropped (`Entry.sublist`). -/
theorem OwnedLocalsCovered.returned {frame : List Value} {owned : List FVarId}
    {fvarId : FVarId} {state : State} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (owned_mem : fvarId ∈ owned) (read : state.read fvarId = some value) :
    Source.Ownership.Invariant.Entry (value :: frame) state state := by
  have member : value ∈ owned.filterMap state.read :=
    List.mem_filterMap.mpr ⟨fvarId, owned_mem, read⟩
  have entry : Source.Ownership.Invariant.Entry
      (value :: ((owned.filterMap state.read).erase value ++ frame)) state state :=
    Source.Ownership.Invariant.Entry.perm ready
      ((List.perm_cons_erase member).append (List.Perm.refl frame))
  exact entry.sublist ((List.sublist_append_right _ frame).cons_cons value)

end CertiLean.Runtime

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

/-- The covered fact: `OwnedLocalsCovered` for the owned locals and the frame, and the heap scope
(`ChildrenPresent` and `State.CascadeHeap`). -/
def CoveredFact (frame : List CertiLean.Runtime.Value) (owned : List FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
    CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap

/-- A scalar store keeps the covered fact (`OwnedLocalsCovered.scalarSet`,
`ChildrenPresent.scalarSet`, `State.CascadeHeap.scalarSet`). -/
theorem CoveredFact.scalarSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {byteOrder : CertiLean.Runtime.ByteOrder} {object value : CertiLean.Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {state later : CertiLean.Runtime.State}
    (holds : CoveredFact frame owned state)
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state later) :
    CoveredFact frame owned later :=
  ⟨holds.1.scalarSet step, holds.2.1.scalarSet step, holds.2.2.scalarSet step⟩

/-- A machine-word store keeps the covered fact (`OwnedLocalsCovered.usizeSet`,
`ChildrenPresent.usizeSet`, `State.CascadeHeap.usizeSet`). -/
theorem CoveredFact.usizeSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {object value : CertiLean.Runtime.Value} {index : Nat}
    {state later : CertiLean.Runtime.State} (holds : CoveredFact frame owned state)
    (step : CertiLean.Runtime.USizeSet object index value state later) :
    CoveredFact frame owned later :=
  ⟨holds.1.usizeSet step, holds.2.1.usizeSet step, holds.2.2.usizeSet step⟩

/-- A nonpersistent `dec x 1 check false knownObjects` of the value of a local `x` of `owned`
reaches the covered fact of the other owned locals `kept`, for every frame, check, known object
count and state: at `none`, `OwnedLocalsCovered.decrement`, `Entry.releasable_of_decrement` and
`State.CascadeHeap.decrement`; at `some n`, `OwnedLocalsCovered.decrementKnown`. -/
theorem CoveredFact.decrement {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {check : Bool} {knownObjects : Option Nat} {source later : CertiLean.Runtime.State}
    (holds : CoveredFact frame owned source) (reorder : owned.Perm (objectId :: kept))
    (read : source.read objectId = some value)
    (step :
      CertiLean.Runtime.ReferenceDecrement value 1 check false knownObjects source later) :
    CoveredFact frame kept later := by
  have ready := holds.1.perm reorder
  cases knownObjects with
  | some objects =>
    have after := ready.decrementKnown holds.2.1 holds.2.2 read step
    exact ⟨after.1, after.2.1, after.2.2.1⟩
  | none =>
    have entry :
        CertiLean.Source.Ownership.Invariant.Entry
          (value :: (kept.filterMap source.read ++ frame)) source source := by
      have h : CertiLean.Source.Ownership.Invariant.Entry _ source source := ready
      rw [List.filterMap_cons_some read, List.cons_append] at h
      exact h
    exact ⟨ready.decrement read step,
      (CertiLean.Source.Ownership.Invariant.Entry.releasable_of_decrement entry holds.2.1
        step).childrenPresent,
      holds.2.2.decrement step⟩

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- A nonpersistent `dec x 1 check false none` of an owned local `x` at the covered fact: the
`live` input of `countedDecCallRecursive` is `DecrementReady.of_cascadeHeap`, and its `transport`
is `CoveredFact.decrement`. The owned locals other than `x` are `kept`; the Clight code after the
block, `clightTail`, is any. -/
theorem LocatedEntryRelation.coveredDecCallRecursive
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    (reorder : owned.Perm (objectId :: kept))
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame kept) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (CoveredFact frame owned) (.dec objectId 1 check false none next) root clightTail :=
  LocatedEntryRelation.countedDecCallRecursive (certified := certified) includes
    decrementRefinement checkedProgramInput header functionNames
    (fun holds =>
      DecrementReady.of_cascadeHeap holds.1 (reorder.symm.mem_iff.mp List.mem_cons_self)
        holds.2.1 holds.2.2)
    (fun holds read step => holds.decrement reorder read step)
    nextRecursive

/-- A nonpersistent `dec x 1 check false (some objects)` with `objects < 2 ^ 32` of an owned local
`x` at the covered fact: `countedDecKnownCallRecursiveWith` at the premise `True`
(`countedOfTrueStep`), whose `live` input is `ReleaseReady.of_cascadeHeap` and whose `transport`
is `CoveredFact.decrement`. The owned locals other than `x` are `kept`. -/
theorem LocatedEntryRelation.coveredDecKnownCallRecursive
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
    {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    (fit : objects < 2 ^ 32) (reorder : owned.Perm (objectId :: kept))
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame kept) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (CoveredFact frame owned) (.dec objectId 1 check false (some objects) next) root :=
  countedOfTrueStep
    (LocatedEntryRelation.countedDecKnownCallRecursiveWith (certified := certified) includes
      decrementRefinement checkedProgramInput header directTarget functionNames fit
      (fun holds read =>
        CertiLean.Runtime.ReleaseReady.of_cascadeHeap holds.1
          (reorder.symm.mem_iff.mp List.mem_cons_self) read holds.2.1 holds.2.2)
      (fun holds read step => holds.decrement reorder read step)
      (extra := fun _ _ _ => True)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsErase; intros; trivial) (by unfold KeepsFree; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial) (fun freed => nomatch freed))
    nextRecursive

/-- A nonpersistent `inc x n check false` with `n ≤ LEAN_RC_INC_MAX` at the covered fact: `x`
gains `n` owned copies. The `transport` of `countedIncRecursive` is
`OwnedLocalsCovered.increment`, `ChildrenPresent.increment` and `State.CascadeHeap.increment`,
whose room is the `CountsFit n` that the rule supplies, before every Clight tail. -/
theorem LocatedEntryRelation.coveredIncRecursive
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (small : count ≤ 0x10000)
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame (List.replicate count objectId ++ owned)) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation (headroom + count)
      (CoveredFact frame owned) (.inc objectId count check false next) root clightTail :=
  LocatedEntryRelation.countedIncRecursive (certified := certified) includes
    checkedProgramInput header directTarget functionNames small
    (fun holds read step fits =>
      ⟨holds.1.increment read step, holds.2.1.increment step,
        holds.2.2.increment step fun address object references _ lookup single => by
          have room := fits address object lookup
          rw [single] at room
          exact room⟩)
    nextRecursive

/-- A projection `let y := x.i` with an object result type at the covered fact, when no owned
local has the name of `y` (`fresh`): `y` is borrowed, and the `transport` of
`countedProjectionLetRecursive` is `OwnedLocalsCovered.write`, `ChildrenPresent.write` and
`State.CascadeHeap.write`. -/
theorem LocatedEntryRelation.coveredProjectionLetRecursive
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
        next root) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.let declaration next) root :=
  LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq functionNames
    compatibility valueShape objectType
    (fun holds _ _ => ⟨holds.1.write fresh, holds.2.1.write _ _, holds.2.2.write _ _⟩)
    nextRecursive

/-- **The covered call `let` of a callee that runs from the caller worlds of `above`.**
`coveredCallLetRecursive` with the callee's run a `CountedClightCallRunAbove above`: the call
runs in a world and memory reached from the root, with the caller's locals added to the reserved
blocks, where `above` holds (`aboveAt`). It is `countedCallLetRecursiveWith_of_lowering` at the
further premise that always holds, with the lowering of the call `let` of a module declaration
(`CallLet.lowering_setup`) and the covered fact after the call (`Entry.call_frame`). -/
theorem LocatedEntryRelation.coveredCallLetRecursiveAbove
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {headroom nextHeadroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {flags : List Bool} {cost : Nat}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (calls :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        primitives.call call.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            call.function (fun value => GeneratedValueType value declaration.type) headroom
            nextHeadroom values sourceState evaluatedState result)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (flags_eq : signature call.name = some (flags, cost)) (cost_le : cost ≤ headroom)
    (reorder : owned.Perm (consumed ++ kept))
    (arguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ownedArguments flags values = consumed.filterMap sourceState.read ∧
          ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
            (sourceState.heap address).isSome)
    (boxedArguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState → SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ObjectArgumentsBoxed (objects call.name).1 values)
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + headroom < 2 ^ 31)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation nextHeadroom
        (CoveredFact frame (declaration.fvarId :: kept)) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.let declaration next) root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    sourceTyped
  exact countedCallLetRecursiveWith_of_lowering (extra := fun _ _ _ => True)
    (fact := fun sourceState =>
      CoveredFact frame owned sourceState ∧ SourceStateTyped directContext sourceState)
    (nextExtra := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) aboveAt call.toCallLetTarget
    notTail argumentsSetup
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩)
    (fun holds typed evaluation called => calls holds.1 typed evaluation called)
    (fun {sourceState evaluatedState value} holds fits evaluation => by
      rw [call.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      obtain ⟨ownedValues, allocated⟩ := arguments holds.1 argumentsEvaluation
      rw [← Nat.sub_add_cancel cost_le] at fits
      obtain ⟨covered, children, cascade, -⟩ :=
        (holds.1.1.perm reorder).call_frame contract flags_eq holds.1.2 fits ownedValues
          allocated (boxedArguments holds.1 holds.2 argumentsEvaluation) (by omega) called fresh
      exact ⟨covered, children, cascade⟩)
    (nextRecursive.append_entryPremises [fun _ _ _ => True]) reservedValid rootAvoids rootBelow
    localsUnreserved located counts ⟨holds, sourceTyped⟩ trivial sourceTyped

/-- A call `let y := f args` of a module function at the covered fact: under
`CertiLean.Runtime.CallContract` at the borrow flags `flags` and the cost `cost ≤ headroom` of
`f`, when the owned arguments are the values of the owned locals `consumed` and every argument is
allocated (`arguments`), the owned locals after the call are `y` and the others, `kept`. The room
of the contract is the `CountsFit headroom` that `countedCallLetRecursive` supplies, below the
largest count (`bounded`), and the
counted Clight run of the callee is its `calls` premise. It is `coveredCallLetRecursiveAbove` at
the premise that always holds. -/
theorem LocatedEntryRelation.coveredCallLetRecursive
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {headroom nextHeadroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {flags : List Bool} {cost : Nat}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (calls :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        primitives.call call.name values sourceState evaluatedState result →
        (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
          CountedClightCallRun program runtime projectionIds call.function
            (fun value => GeneratedValueType value declaration.type) headroom nextHeadroom values
            sourceState evaluatedState result)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (flags_eq : signature call.name = some (flags, cost)) (cost_le : cost ≤ headroom)
    (reorder : owned.Perm (consumed ++ kept))
    (arguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ownedArguments flags values = consumed.filterMap sourceState.read ∧
          ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
            (sourceState.heap address).isSome)
    (boxedArguments :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState → SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
        CertiLean.Runtime.ObjectArgumentsBoxed (objects call.name).1 values)
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + headroom < 2 ^ 31)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation nextHeadroom
        (CoveredFact frame (declaration.fvarId :: kept)) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.let declaration next) root :=
  LocatedEntryRelation.coveredCallLetRecursiveAbove (above := fun _ _ _ => True) call notTail
    argumentsSetup (fun _ _ => trivial)
    (fun holds sourceTyped evaluation called =>
      let ⟨reads, run⟩ := calls holds sourceTyped evaluation called
      ⟨reads, (CountedClightCallRunAt.true_iff.2 run).above⟩)
    contract flags_eq cost_le reorder arguments boxedArguments fresh bounded nextRecursive

/-- The owned argument values of variable arguments are the values of their owned identifiers. -/
theorem ownedArguments_of_evalArgs {primitives : Runtime.Primitives}
    {state : CertiLean.Runtime.State} :
    ∀ {ids : List FVarId} {flags : List Bool} {values : List CertiLean.Runtime.Value},
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
          values →
        CertiLean.Runtime.ownedArguments flags values =
          (CertiLean.Runtime.ownedArguments flags ids).filterMap state.read
  | [], flags, [], .nil => by
      simp [CertiLean.Runtime.ownedArguments]
  | _ :: _, [], _ :: _, .cons _ _ => by
      simp [CertiLean.Runtime.ownedArguments]
  | id :: ids, borrow :: flags, value :: values, .cons head tail => by
      have read : state.read id = some value := EvalArg.fvar_read head
      have rest := ownedArguments_of_evalArgs (flags := flags) tail
      cases borrow with
      | true =>
          simpa [CertiLean.Runtime.ownedArguments, List.zip_cons_cons]
            using rest
      | false =>
          have rest' : (flags.zip values).filterMap
                (fun (borrow, value) => if borrow then none else some value) =
              ((flags.zip ids).filterMap
                (fun (borrow, id) => if borrow then none else some id)).filterMap state.read :=
            rest
          simp [CertiLean.Runtime.ownedArguments, List.zip_cons_cons, read, rest']

/-- Every value of variable arguments is the value of one of their identifiers. -/
theorem read_of_mem_evalArgs {primitives : Runtime.Primitives}
    {state : CertiLean.Runtime.State} :
    ∀ {ids : List FVarId} {values : List CertiLean.Runtime.Value},
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
          values →
        ∀ value ∈ values, ∃ id ∈ ids, state.read id = some value
  | [], [], .nil => fun _ member => by cases member
  | id :: ids, value :: values, .cons head tail => fun candidate member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨id, List.mem_cons_self, EvalArg.fvar_read head⟩
      · obtain ⟨other, otherMember, read⟩ := read_of_mem_evalArgs tail candidate member
        exact ⟨other, List.mem_cons_of_mem _ otherMember, read⟩

/-- The `arguments` premise of `coveredCallLetRecursive` from the syntax of the call: the
arguments are the variables `ids`, the owned ones are `consumed`, and every argument is an owned
local, so its value is a token of `OwnedLocalsCovered` and is allocated, or a local whose heap
value is allocated at `state` (`live`), such as a local that is not owned and is passed at a
borrowed position. -/
theorem coveredArguments {primitives : Runtime.Primitives} {frame : List CertiLean.Runtime.Value}
    {owned consumed : List FVarId} {flags : List Bool} {ids : List FVarId}
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (consumed_eq : CertiLean.Runtime.ownedArguments flags ids = consumed)
    (live :
      ∀ id ∈ ids, id ∈ owned ∨
        ∀ address, state.read id = some (.heap address) → (state.heap address).isSome)
    (holds : CoveredFact frame owned state)
    (evaluation :
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
        values) :
    CertiLean.Runtime.ownedArguments flags values = consumed.filterMap state.read ∧
      ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome := by
  refine ⟨consumed_eq ▸ ownedArguments_of_evalArgs evaluation, fun address member => ?_⟩
  obtain ⟨id, idMember, read⟩ := read_of_mem_evalArgs evaluation _ member
  rcases live id idMember with ownedMember | allocated
  · exact holds.1.live address
      (List.mem_append_left _ (List.mem_filterMap.mpr ⟨id, ownedMember, read⟩))
  · exact allocated address read

/-- The borrow flags of the parameters and the increment cost of the counted callees
`signatures`. -/
def signatureFlagsCosts
    (signatures : Name → Option (CountedSignature certified program runtime)) :
    Name → Option (List Bool × Nat) :=
  fun name => (signatures name).map fun signature =>
    (signature.callee.declaration.params.toList.map (·.borrow), signature.cost)

/-- Whether the parameters and the result of the counted callees `signatures` have object types
(`Direct.isObjectType`); a name without a signature has none. -/
def signatureObjects
    (signatures : Name → Option (CountedSignature certified program runtime)) :
    Name → List Bool × Bool :=
  fun name => match signatures name with
    | some signature =>
        (signature.callee.declaration.params.toList.map fun parameter =>
          Direct.isObjectType parameter.type, Direct.isObjectType signature.callee.declaration.type)
    | none => ([], false)

/-- `signatureObjects` at a name of a signature. -/
theorem signatureObjects_of_eq
    {signatures : Name → Option (CountedSignature certified program runtime)} {name : Name}
    {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) :
    signatureObjects signatures name =
      (signature.callee.declaration.params.toList.map fun parameter =>
        Direct.isObjectType parameter.type,
        Direct.isObjectType signature.callee.declaration.type) := by
  simp only [signatureObjects, signature_eq]

/--
`CoveredCallRuns program runtime projectionIds primitives signatures`: the calls by
`primitives.call` of the names of `signatures`, at the covered fact of the caller. A call of a
name that `signatures` maps to `signature`, on arguments of the parameter types of the callee,
from a state at `Entry` (at the state itself) for the owned arguments and a frame, in the heap
scope, with every argument allocated:

* keeps the caller's reads and is a `CountedClightCallRun` of the generated function from
  `headroom + signature.cost` to `headroom`, at every headroom with
  `1 + (headroom + signature.cost) < 2 ^ 31` (`run`);
* keeps the caller's reads and, from room for `headroom + signature.cost`, returns at `Entry` for
  the result and the frame, in the heap scope, with room for `headroom` (`contract`,
  `CertiLean.Runtime.CallContract` at the parameters' borrow flags and the cost).
-/
structure CoveredCallRuns (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call is a counted run of the generated function. -/
  run :
    ∀ {name : Name} {signature : CountedSignature certified program runtime}
      {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
      {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value},
      signatures name = some signature →
      ParametersTyped signature.callee.declaration.params.toList values →
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      primitives.call name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallRun program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result
  /-- A call keeps the caller's reads, the covered fact for the result and the frame, the heap
  scope, and the room of the counts less the cost. -/
  contract :
    CertiLean.Runtime.CallContract (signatureFlagsCosts signatures) (signatureObjects signatures)
      primitives.call

/-- `CoveredCallRunsAbove above program runtime projectionIds primitives signatures`:
`CoveredCallRuns` with each call a counted run from the caller worlds of `above` only
(`CountedClightCallRunAbove`). -/
structure CoveredCallRunsAbove (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- A call is a counted run of the generated function from the caller worlds of `above`. -/
  run :
    ∀ {name : Name} {signature : CountedSignature certified program runtime}
      {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
      {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value},
      signatures name = some signature →
      ParametersTyped signature.callee.declaration.params.toList values →
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      primitives.call name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result
  /-- A call keeps the caller's reads, the covered fact for the result and the frame, the heap
  scope, and the room of the counts less the cost. -/
  contract :
    CertiLean.Runtime.CallContract (signatureFlagsCosts signatures) (signatureObjects signatures)
      primitives.call

/-- `CoveredCallRuns` run from the caller worlds of every `above`. -/
theorem CoveredCallRuns.above
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures) :
    CoveredCallRunsAbove above program runtime projectionIds primitives signatures :=
  ⟨fun signature_eq typed entry scope allocated called =>
    let ⟨reads, run⟩ := runs.run signature_eq typed entry scope allocated called
    ⟨reads, fun headroom bounded =>
      (CountedClightCallRunAt.true_iff.2 (run headroom bounded)).above⟩,
    runs.contract⟩

/-- The `let` of an unboxed scalar literal (`uint8` to `usize`) keeps the state and gives a value
that is not a heap reference, when the literal step of the primitives is the concrete relation. -/
theorem scalarLiteralLet_unheaped {primitives : Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∀ address, value ≠ .heap address := by
  rw [valueShape] at evaluation
  have concrete := literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation)
  cases scalarLiteral <;> cases concrete <;> exact ⟨rfl, nofun⟩

/-- The unbox `let` keeps the state and gives a value that is not a heap reference, a scalar, at
every unbox type, when the unbox of the primitives is the concrete relation. -/
theorem unboxLet_unheaped {primitives : Runtime.Primitives}
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure} {valueId : FVarId}
    (valueShape : declaration.value = .unbox valueId)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∀ address, value ≠ .heap address := by
  rw [valueShape] at evaluation
  obtain ⟨_, _, unboxing⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).mp evaluation
  have refined := boxing.unbox _ _ _ _ _ unboxing
  refine ⟨refined.preservesState, ?_⟩
  generalize declaration.type = type at refined
  cases refined <;> nofun

/-- The `let` of a `Nat` literal below `UInt32.size` keeps the state and gives a value that is not
a heap reference, a tagged scalar, when the literal step of the primitives is the concrete
relation. -/
theorem naturalLet_unheaped {primitives : Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal)) (range : literal < UInt32.size)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∀ address, value ≠ .heap address := by
  rw [valueShape] at evaluation
  cases literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation) with
  | natImmediate => exact ⟨rfl, nofun⟩
  | natMPZ large =>
      rw [CertiLean.Runtime.smallNatBound_lean64] at large
      exact absurd (Nat.lt_trans range (by decide : UInt32.size < 2 ^ 63)) (Nat.not_lt.mpr large)

/-- The values of variable arguments are the values of their identifiers. -/
theorem filterMap_read_of_evalArgs {primitives : Runtime.Primitives}
    {state : CertiLean.Runtime.State} :
    ∀ {ids : List FVarId} {values : List CertiLean.Runtime.Value},
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
          values →
        values = ids.filterMap state.read
  | [], [], .nil => rfl
  | id :: ids, value :: values, .cons head tail => by
      have read : state.read id = some value := EvalArg.fvar_read head
      rw [List.filterMap_cons, read, ← filterMap_read_of_evalArgs tail]

/-- An impure type that `Direct.ofImpureType` emits as `lean_object *` has `Direct.isObjectType`
(the converse of `Direct.ofImpureType_of_isObjectType`). -/
theorem _root_.CertiLean.EmitC.Direct.isObjectType_of_ofImpureType {type : Expr}
    (emitted : Direct.ofImpureType type = .ok .leanObjectPointer) :
    Direct.isObjectType type = true := by
  unfold Direct.ofImpureType Direct.ofImpureType? at emitted
  unfold Direct.isObjectType
  supported_cases at emitted ⊢ <;> first | rfl | cases emitted

/-- The local `id` has no object type in `context`. -/
def ScalarLocal (context : Direct.Context) (id : FVarId) : Prop :=
  ∀ type, context.localType id = some type → Direct.isObjectType type = false

/-- No owned local of object type holds an unboxed scalar: every local of `owned` whose value is
a scalar has no object type in `context`. -/
def ObjectLocalsBoxed (context : Direct.Context) (owned : List FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃id : FVarId⦄ ⦃scalar : CertiLean.Runtime.Scalar⦄ ⦃type : Expr⦄, id ∈ owned →
    state.read id = some (.scalar scalar) → context.localType id = some type →
      Direct.isObjectType type = false

/-- A typed state holds no unboxed scalar in a local of object type: the type of a scalar local is
the impure type of the scalar (`SourceStateTyped.localType_of_scalar`), which is no object type. -/
theorem SourceStateTyped.objectLocalsBoxed {context : Direct.Context} {owned : List FVarId}
    {state : CertiLean.Runtime.State} (typed : SourceStateTyped context state) :
    ObjectLocalsBoxed context owned state := by
  intro id scalar type _ read lookup
  rw [typed.localType_of_scalar read] at lookup
  cases lookup
  cases scalar <;> rfl

/-- Writing a new owned local keeps `ObjectLocalsBoxed` when the value is no unboxed scalar or the
local has no object type. -/
theorem ObjectLocalsBoxed.write {context : Direct.Context} {owned : List FVarId}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (boxed : ObjectLocalsBoxed context owned state)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      value = .scalar scalar → context.localType localId = some type →
        Direct.isObjectType type = false) :
    ObjectLocalsBoxed context (localId :: owned) (state.write localId value) := by
  intro id scalar type member read lookup
  rw [CertiLean.Runtime.State.read_write] at read
  split at read
  · rename_i same
    obtain ⟨name⟩ := id
    obtain ⟨localName⟩ := localId
    dsimp only at same
    subst same
    exact valueBoxed (Option.some.inj read) lookup
  · rename_i other
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl other
    · exact boxed member read lookup

/-- Writing a local whose name no owned local has keeps `ObjectLocalsBoxed`. -/
theorem ObjectLocalsBoxed.write_fresh {context : Direct.Context} {owned : List FVarId}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (boxed : ObjectLocalsBoxed context owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) :
    ObjectLocalsBoxed context owned (state.write localId value) := by
  intro id scalar type member read lookup
  rw [CertiLean.Runtime.State.read_write] at read
  split at read
  · rename_i same
    exact absurd same (fresh id member)
  · exact boxed member read lookup

/-- `ObjectLocalsBoxed` holds for fewer owned locals. -/
theorem ObjectLocalsBoxed.subset {context : Direct.Context} {owned kept : List FVarId}
    {state : CertiLean.Runtime.State} (boxed : ObjectLocalsBoxed context owned state)
    (sub : ∀ id ∈ kept, id ∈ owned) : ObjectLocalsBoxed context kept state :=
  fun _ _ _ member read lookup => boxed (sub _ member) read lookup

/-- A step that keeps the value of every local keeps `ObjectLocalsBoxed`: a constructor allocation
(`State.read_allocateConstructor`), an `inc` (`Increment.preserves_read`), a `dec`
(`ReferenceDecrement.preserves_read`), and a call under `CallContract`. -/
theorem ObjectLocalsBoxed.of_read {context : Direct.Context} {owned : List FVarId}
    {state later : CertiLean.Runtime.State} (boxed : ObjectLocalsBoxed context owned state)
    (same : ∀ id, later.read id = state.read id) :
    ObjectLocalsBoxed context owned later := by
  intro id scalar type member read lookup
  rw [same] at read
  exact boxed member read lookup

/-- The values of call arguments that are owned locals of `ObjectLocalsBoxed` are no unboxed
scalars at the parameters of object type: a variable argument emits to the type of its parameter
(`CallParameterTypes`), so it has an object type when the parameter has one
(`Direct.isObjectType_of_ofImpureType`), and an erased argument is the tagged `lean_box(0)`. -/
theorem CallParameterTypes.objectArgumentsBoxed {context : Direct.Context}
    {primitives : Runtime.Primitives} {owned : List FVarId} {state : CertiLean.Runtime.State}
    (boxed : ObjectLocalsBoxed context owned state) :
    ∀ {arguments : List (Arg .impure)} {parameters : List (Param .impure)}
      {values : List CertiLean.Runtime.Value},
      CallParameterTypes context arguments parameters →
      (∀ id, (.fvar id : Arg .impure) ∈ arguments → id ∈ owned) →
      EvalArgs (Runtime.model primitives) state arguments values →
      CertiLean.Runtime.ObjectArgumentsBoxed
        (parameters.map fun parameter => Direct.isObjectType parameter.type) values
  | _, _, _, .nil, _, .nil => by
      intro argument member
      cases member
  | _, parameter :: _, _, .fvar typeLookup sameEmission tail, inside,
      .cons (.fvar read) evaluations => by
      have rest := objectArgumentsBoxed boxed tail
        (fun id member => inside id (List.mem_cons_of_mem _ member)) evaluations
      intro argument member scalar isScalar
      rcases List.mem_cons.mp member with head | member
      · obtain ⟨object, rfl⟩ := Prod.mk.inj head
        subst isScalar
        have objectType := boxed (inside _ List.mem_cons_self) read typeLookup
        have emitted := Direct.ofImpureType_of_isObjectType _ object.symm
        rw [sameEmission] at emitted
        rw [Direct.isObjectType_of_ofImpureType emitted] at objectType
        cases objectType
      · exact rest argument member scalar isScalar
  | _, parameter :: _, _, .erased _ tail, inside, .cons .erased evaluations => by
      have rest := objectArgumentsBoxed boxed tail
        (fun id member => inside id (List.mem_cons_of_mem _ member)) evaluations
      intro argument member scalar isScalar
      rcases List.mem_cons.mp member with head | member
      · obtain ⟨_, rfl⟩ := Prod.mk.inj head
        cases isScalar
      · exact rest argument member scalar isScalar

/-- `ObjectLocalsBoxed` at the entry of a callee: binding parameters with distinct names, typed
in `context` at their types, to arguments with no unboxed scalar at a parameter of object type
(`ObjectArgumentsBoxed`), for owned locals among the parameters. -/
theorem ObjectLocalsBoxed.bindParams {primitives : Runtime.Primitives} {context : Direct.Context}
    {params : List (Param .impure)} {owned : List FVarId}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (types : ∀ parameter ∈ params, context.localType parameter.fvarId = some parameter.type)
    (inside : ∀ id ∈ owned, id ∈ params.map (·.fvarId))
    (boxedArguments :
      CertiLean.Runtime.ObjectArgumentsBoxed
        (params.map fun parameter => Direct.isObjectType parameter.type) arguments)
    (bound : bindParams (Runtime.model primitives) params arguments state = some entryState) :
    ObjectLocalsBoxed context owned entryState := by
  intro id scalar type member read lookup
  obtain ⟨parameter, parameterMember, rfl⟩ := List.mem_map.mp (inside id member)
  obtain ⟨value, zipMember⟩ :=
    exists_mem_zip_of_length_eq (bindParams_length_eq_of_some bound) parameterMember
  rw [bindParams_read_of_mem_zip distinct bound zipMember] at read
  cases read
  rw [types parameter parameterMember] at lookup
  cases lookup
  cases objectType : Direct.isObjectType parameter.type
  · rfl
  · refine absurd rfl (boxedArguments _ ?_ scalar)
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨_, zipMember, Prod.ext objectType rfl⟩

/-- A projection from a state whose objects have present children (`ChildrenPresent`) reads a
tagged value or a present object, never an unboxed scalar. -/
theorem _root_.CertiLean.Runtime.ObjectProjection.present_of_childrenPresent {index : Nat}
    {object result : CertiLean.Runtime.Value} {state evaluated : CertiLean.Runtime.State}
    (projection : CertiLean.Runtime.ObjectProjection index object state evaluated result)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent state) :
    CertiLean.Source.Ownership.Invariant.PresentValue state result := by
  cases projection with
  | constructor lookup payload field =>
      obtain ⟨fields, synchronous, present⟩ := children _ _ lookup
      rw [payload] at synchronous
      cases synchronous
      exact present _ (List.mem_of_getElem? field)

/-- A constructor allocation keeps room for increments by `headroom` in total when the count 1 of
the new object has it (`1 + headroom < 2 ^ 31`). -/
theorem CountsFit.allocateConstructor {headroom : Nat} {state : CertiLean.Runtime.State}
    (fits : CountsFit headroom state) (room : 1 + headroom < 2 ^ 31) (info : CtorInfo)
    (fields : List CertiLean.Runtime.Value) :
    CountsFit headroom (state.allocateConstructor info fields).1 := by
  intro address object lookup
  by_cases same : address = state.next
  · subst same
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at lookup
    cases lookup
    exact room
  · rw [show (state.allocateConstructor info fields).1.heap address = state.heap address from
      CertiLean.Runtime.State.allocate_preserves_lookup state _ address same] at lookup
    exact fits address object lookup

/-- A constructor `let y := ctor info xs` with a runtime field, whose arguments `xs` are the owned
locals `consumed` of object type, keeps the covered fact from a state with no unboxed scalar in an
owned local of object type (`ObjectLocalsBoxed`), with `y` an owned
local in the place of `consumed` (the other owned locals are `kept`): the values of `consumed`
move into the new object (`OwnedLocalsCovered.allocateConstructor`), and, being of object type,
are tagged scalars or present objects, so the new object's children are present
(`ChildrenPresent.allocateConstructor`). -/
theorem CoveredFact.constructorLet {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed directContext owned state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    CoveredFact frame (declaration.fvarId :: kept)
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  rw [valueShape] at evaluation
  obtain ⟨values, argumentsEvaluation, allocation⟩ :=
    (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  rw [arguments_eq] at argumentsEvaluation
  have values_eq := filterMap_read_of_evalArgs argumentsEvaluation
  have allocated :
      state.allocateConstructor info (consumed.filterMap state.read) = (evaluatedState, value) := by
    rw [← values_eq]
    exact CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  have ready : CertiLean.Runtime.OwnedLocalsCovered frame (consumed ++ kept) state :=
    holds.1.perm reorder
  have present :
      ∀ field ∈ consumed.filterMap state.read,
        CertiLean.Source.Ownership.Invariant.PresentValue state field := by
    intro field member
    obtain ⟨id, idMember, read⟩ := List.mem_filterMap.mp member
    cases field with
    | tagged _ => trivial
    | heap address =>
        exact ready.live address
          (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨id, List.mem_append_left _ idMember, read⟩))
    | scalar scalar =>
        obtain ⟨type, lookup, objectType⟩ := objectTypes id idMember
        rw [boxed (reorder.symm.subset (List.mem_append_left _ idMember)) read lookup] at objectType
        cases objectType
  have covered := ready.allocateConstructor holds.2.1 info fresh
  have children := holds.2.1.allocateConstructor present info
  have cascade := holds.2.2.allocateConstructor info (consumed.filterMap state.read)
  have value_eq : value = .heap state.next := (congrArg Prod.snd allocated).symm
  rw [allocated] at covered children cascade
  subst value_eq
  exact ⟨covered, children.write _ _, cascade.write _ _⟩

/-- A constructor `let y := ctor info xs` with a runtime field at the covered fact, whose
arguments are the owned locals `consumed` of object type: the counted constructor step
(`countedReferenceConstructorLetRecursiveWith` at the further premise `True`), whose transport
from a typed state is `CoveredFact.constructorLet`. -/
theorem LocatedEntryRelation.coveredConstructorLetRecursive {functionDeclaration : Decl .impure}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure} {next : Code .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)} {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom
        (CoveredFact frame (declaration.fvarId :: kept)) next root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.let declaration next) root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
    allocation targetMemory sourceState located counts holds
  exact
    countedReferenceConstructorLetRecursiveWith includes checkedProgramInput directContext_eq
      functionNames setterHeader valueShape reference room
      (fun holds typed evaluation =>
        holds.constructorLet valueShape arguments_eq reference objectTypes reorder fresh
          typed.objectLocalsBoxed
          evaluation)
      (extra := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
      (by
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        exact withEntryPremises_append [_]
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located))
      reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial

/--
`CoveredRunReady … returnType caller signatures frame finalHeadroom headroom owned code`: a body
whose nonpersistent `inc` and `dec` run at every count, at the covered fact for the owned locals
`owned` and the frame `frame`, with calls of the counted declarations `signatures` in the generated
function `caller`: `return` of an owned local, a projection `let` of a borrowed result, a
nonpersistent `inc` (the local gains owned copies), a nonpersistent `dec x 1 check false none` of
an owned local (at any position, `reorder`), and `dec x 1 check false (some n)` with `n < 2 ^ 32`,
the persistent `inc` and `dec`, a call `let`,
the `let` of a scalar literal, of a `UInt8`, `UInt16` or `UInt32` unbox or of a value that lowers
to `lean_box(index)`,
whose local is owned and holds no reference, a `cases` on a `uint8_t` local whose alternatives
are covered on the same owned locals, the `let` of a `Nat` literal below `UInt32.size` with an
object type, whose local is owned and holds a tagged scalar, a constructor `let` with a runtime
field on owned locals of object type, a scalar store `sset` and a machine-word store `uset` by a
setter of the runtime header.
-/
inductive CoveredRunReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat) :
    Nat → List FVarId → Code .impure → Prop where
  /-- `return x` of an owned local `x` with the representation of `returnType`: the caller
  receives the reference that `x` owns. -/
  | «return» {headroom : Nat} {owned : List FVarId}
      (fvarId : FVarId)
      (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
      (le : finalHeadroom ≤ headroom)
      (owned_mem : fvarId ∈ owned) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.return fvarId)
  /-- `let y := x.i; next` (`oproj`) with an object result type, where no owned local has the
  name of `y`. -/
  | projection {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.let declaration next)
  /-- `inc x n c false; next` with `n ≤ LEAN_RC_INC_MAX`: `x` gains `n` owned copies. -/
  | inc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom
            headroom (List.replicate count objectId ++ owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom (headroom + count) owned
        (.inc objectId count check false next)
  /-- `dec x 1 c false none; next` (`lean_dec` or `lean_dec_ref`) of an owned local `x`, at every
  count. -/
  | decCall {headroom : Nat} {owned kept : List FVarId} {objectId : FVarId} {check : Bool}
      {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (reorder : owned.Perm (objectId :: kept))
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom kept next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.dec objectId 1 check false none next)
  /-- A persistent `inc`, which keeps the state. -/
  | persistentInc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.inc objectId count check true next)
  /-- A persistent `dec`, which keeps the state. -/
  | persistentDec {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {objects : Option Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom headroom owned
        (.dec objectId count check true objects next)

  /-- A call `let y := f ids` of a counted declaration `f` of `signatures` on variables `ids`
  that are owned locals, whose owned positions are the locals `consumed`; after the call the
  owned locals are `y` and the others, `kept`. When `f` has no object result, `y` has no object
  type. -/
  | call {headroom : Nat} {owned consumed kept : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {signature : CountedSignature certified program runtime}
      {ids : List FVarId}
      (callLet :
        CallLet program directContext caller (CountedSignature.functions signatures) declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (signature_eq : signatures callLet.name = some signature)
      (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (parameterTypes :
        CallParameterTypes directContext callLet.arguments.toList
          signature.callee.declaration.params.toList)
      (resultTyped :
        ∀ result, GeneratedValueType result signature.callee.declaration.type →
          GeneratedValueType result declaration.type)
      (consumed_eq :
        CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
      (ownedIds : ∀ id ∈ ids, id ∈ owned)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (resultBoxed :
        Direct.isObjectType signature.callee.declaration.type = false →
          ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: kept) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom (headroom + signature.cost) owned
        (.let declaration next)
  /-- `let x := l; next` of an unboxed scalar literal `l` (`uint8` to `usize`), when the literal
  step of the primitives is the concrete relation, where no owned local has the name of `x` and
  `x` has no object type: `x` is an owned local of `next`, and its value owns no reference. -/
  | scalarLiteral {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : LitValue} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (localScalar : ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `let y : UInt32 := unbox x; next`, when the unbox of the primitives is the concrete
  relation, where no owned local has the name of `y` and `y` has no object type: `y` is an owned
  local of `next`, and its value, a scalar, owns no reference. -/
  | unbox {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {valueId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = ImpureType.uint32)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (localScalar : ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `cases x` on a `uint8_t` local `x` that the emitter lowers to a C `if`, whose alternatives
  emit no join points and are covered on the same owned locals at the same headroom. -/
  | scalarIf {headroom : Nat} {owned : List FVarId} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = false)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredRunReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom headroom owned alternative.getCode) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `cases x` on a `uint8_t` local `x` that takes the general switch route, whose alternatives
  emit no join points and are covered on the same owned locals at the same headroom. -/
  | scalarSwitch {headroom : Nat} {owned : List FVarId} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = true)
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredRunReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom headroom owned alternative.getCode) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `dec x 1 c false (some n); next` (`lean_dec_ref_known`) with `n < 2 ^ 32` of an owned local
  `x`, at every count. -/
  | decKnownCall {headroom : Nat} {owned kept : List FVarId} {objectId : FVarId} {check : Bool}
      {objects : Nat} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (fit : objects < 2 ^ 32)
      (reorder : owned.Perm (objectId :: kept))
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom kept next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.dec objectId 1 check false (some objects) next)
  /-- `let y := v; next` of a value `v` that lowers to `lean_box(index)` with `index < 2 ^ 31`
  (`Clight1.BoxedScalarValue`: `◾` or a constructor without runtime fields) at an object type,
  where no owned local has the name of `y`: `y` is an owned local of `next`, `copies + 1` times, and
  its value, the boxed scalar `index`, owns no reference (`OwnedLocalsCovered.share`). -/
  | boxedScalar {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {functionDeclaration : Decl .impure} {copies : Nat}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (List.replicate copies declaration.fvarId ++ declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `let x := n; next` of a `Nat` literal `n` below `UInt32.size` with an object type (the C
  code calls `lean_unsigned_to_nat`), when the literal step of the primitives is the concrete
  relation, where no owned local has the name of `x`: `x` is an owned local of `next`, and its
  value, a tagged scalar, owns no reference. -/
  | natural {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : Nat} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `let y := ctor info xs; next` of a constructor with a runtime field, whose arguments `xs`
  are the owned locals `consumed` of object type, where no other owned local (`kept`) has the
  name of `y`: the values of
  `consumed` move into the new object, and `y`, which owns it, replaces them among the owned
  locals. -/
  | reference {headroom : Nat} {owned consumed kept : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
      {functionDeclaration : Decl .impure}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (objectTypes :
        ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: kept) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `sset x[i, offset] : type := v; next`, a store of scalar data into the object of `x` by a
  setter of the runtime header (`setters`), at an offset in the range of `uint32_t` and aligned
  for `type`: the locals, the header and the children of the object stay, so the owned locals
  stay. -/
  | scalarSet {headroom : Nat} {owned : List FVarId} {objectId valueId : FVarId}
      {wordIndex offset : Nat} {type : Expr} {next : Code .impure}
      {functionDeclaration : Decl .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setters : ScalarSetters program runtimeHeader)
      (littleEndian : primitives.byteOrder = .little)
      (offsetFit : 8 * wordIndex + offset < UInt32.size)
      (aligned :
        Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned
        (.sset objectId wordIndex offset valueId type next)
  /-- `let y : UInt8 := unbox x; next` or the same at `UInt16` (`NarrowUnbox`), when the unbox of
  the primitives is the concrete relation, where no owned local has the name of `y` and `y` has no
  object type: `y` is an owned local of `next`, and its value, a scalar, owns no reference. -/
  | unboxNarrow {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {valueId : FVarId} {surface : Surface.CType} {size : Clight.IntSize}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (narrow : NarrowUnbox declaration.type surface size)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (localScalar : ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `uset x[i] := v; next`, a store of a machine word into the object of `x` by a setter of the
  runtime header (`setters`), at an index in the range of `uint32_t`: the locals, the header and
  the children of the object stay, so the owned locals stay. -/
  | usizeSet {headroom : Nat} {owned : List FVarId} {objectId valueId : FVarId} {index : Nat}
      {next : Code .impure} {functionDeclaration : Decl .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setters : ScalarSetters program runtimeHeader)
      (indexFit : index < UInt32.size)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned
        (.uset objectId index valueId next)

/-- Soundness of `CoveredRunReady` from caller worlds with a premise: a counted simulation from
`headroom` to `finalHeadroom` at the covered fact (`CountedReturnRecursive`), for every program of
`certified`, when the calls of the names of `signatures` are `CoveredCallRunsAbove above` (`runs`),
`above` holds at every world and memory reached from the root with the locals added to the
reserved blocks (`aboveAt`) and the count 1 has room for `headroom` (`bounded`), by the node rules
`coveredDecCallRecursive`, `coveredDecKnownCallRecursive`, `coveredIncRecursive`,
`coveredProjectionLetRecursive`, `coveredCallLetRecursiveAbove`,
`coveredConstructorLetRecursive`, `ScalarSetters.countedScalarSetRecursiveWith` and
`ScalarSetters.countedUSizeSetRecursiveWith` (a store keeps the covered fact,
`CoveredFact.scalarSet` and `CoveredFact.usizeSet`). -/
theorem CoveredRunReady.countedReturnRecursiveAbove
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRunsAbove above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CoveredFact frame owned)
      code root := by
  induction ready generalizing executionContinuation with
  | «return» fvarId ready le _ =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId ready le
  | projection projectionIds_eq certificate composites_eq valueShape objectType fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredProjectionLetRecursive certificate composites_eq
        functionNames compatibility valueShape objectType fresh (nextRecursive bounded)
  | inc includes header small _ nextRecursive =>
      exact LocatedEntryRelation.coveredIncRecursive (certified := certified) includes
        checkedProgramInput header directTarget functionNames small (nextRecursive (by omega))
  | decCall includes decrementRefinement header reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecCallRecursive (certified := certified) includes
        decrementRefinement checkedProgramInput header functionNames reorder
        (nextRecursive bounded)
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive (nextRecursive bounded)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentDecRecursive decrementRefinement
        (nextRecursive bounded)
  | @call headroom owned consumed kept declaration next signature ids callLet notTail
      signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh _ _
      nextRecursive =>
      have function_eq : callLet.function = signature.callee.lowered.function := by
        have lookup := callLet.functionLookup
        simp only [CountedSignature.functions, signature_eq, Option.map_some] at lookup
        exact (Option.some.inj lookup).symm
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      have arguments :
          ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
            CoveredFact frame owned sourceState →
            EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
            CertiLean.Runtime.ownedArguments
                (signature.callee.declaration.params.toList.map (·.borrow)) values =
                consumed.filterMap sourceState.read ∧
              ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
                (sourceState.heap address).isSome := by
        intro sourceState values holds evaluation
        rw [arguments_eq] at evaluation
        exact coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) holds
          evaluation
      exact LocatedEntryRelation.coveredCallLetRecursiveAbove callLet notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables callLet.argumentTypes
          (by
            intro argument member erased
            rw [arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        aboveAt
        (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
          obtain ⟨ownedValues, allocated⟩ := arguments holds evaluation
          have entry :
              CertiLean.Source.Ownership.Invariant.Entry
                ((consumed ++ kept).filterMap sourceState.read ++ frame) sourceState
                sourceState :=
            holds.1.perm reorder
          rw [List.filterMap_append, List.append_assoc, ← ownedValues] at entry
          obtain ⟨reads, run⟩ :=
            runs.run signature_eq
              (CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation) entry
              holds.2 allocated called
          rw [function_eq]
          exact ⟨reads, (run _ bounded).mono (resultTyped _) (Nat.le_refl _) (Nat.le_refl _)⟩)
        runs.contract flags_eq (Nat.le_add_left _ _) reorder arguments
        (fun {sourceState values} _ sourceTyped evaluation => by
          rw [signatureObjects_of_eq signature_eq]
          refine CallParameterTypes.objectArgumentsBoxed
            (sourceTyped.objectLocalsBoxed (owned := ids)) parameterTypes ?_ evaluation
          intro id member
          rw [arguments_eq] at member
          obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
          cases same
          exact otherMember)
        fresh bounded (nextRecursive (by omega))
  | scalarLiteral directContext_eq literalRefinement valueShape scalarLiteral fresh _ _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
            exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | unbox projectionIds_eq certificate boxing valueShape declarationType fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate functionNames boxing
          .uint32 valueShape declarationType
          (fun holds evaluation =>
            ⟨holds.1.writeOwned fresh
                (unboxLet_unheaped boxing valueShape evaluation).2,
              holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfRecursive compatibility discriminantType route
          joinPoints (fun alternative member => armsRecursive alternative member bounded)
          fun _ _ _ _ holds _ _ => holds
  | scalarSwitch route discriminantLookup uint8 joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarSwitchRecursive route discriminantLookup uint8
          joinPoints
          (fun alternative member armContinuation armReturn => by
            have arm :=
              armsRecursive alternative member bounded (executionContinuation := armContinuation)
            unfold CountedReturnRecursive at arm
            rw [armReturn] at arm
            exact arm)
  | decKnownCall includes decrementRefinement header fit reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecKnownCallRecursive (certified := certified) includes
        decrementRefinement checkedProgramInput header directTarget functionNames fit reorder
        (nextRecursive bounded)
  | boxedScalar directContext_eq boxHeader literalRefinement valueShape fit objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader literalRefinement
          valueShape fit objectType
          (fun holds evaluation => by
            obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
            exact ⟨holds.1.writeOwnedShared fresh (by nofun) _, holds.2.1.write _ _,
              holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | natural directContext_eq literalHeader literalRefinement valueShape range objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              naturalLet_unheaped literalRefinement valueShape range evaluation
            exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | reference includes directContext_eq setterHeader valueShape arguments_eq reference
      objectTypes reorder fresh _ nextRecursive =>
      exact LocatedEntryRelation.coveredConstructorLetRecursive includes checkedProgramInput
        directContext_eq functionNames setterHeader valueShape arguments_eq reference bounded
        objectTypes reorder fresh (nextRecursive bounded)
  | scalarSet includes directContext_eq setters littleEndian offsetFit aligned _ nextRecursive =>
      exact LocatedEntryRelation.countedOfTrueStep
        (setters.countedScalarSetRecursiveWith (certified := certified) includes
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ littleEndian offsetFit aligned
          (fun holds step => CoveredFact.scalarSet holds step) (extra := fun _ _ _ => True)
          (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (nextRecursive bounded)
  | unboxNarrow projectionIds_eq certificate boxing valueShape narrow fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate functionNames boxing
          (.narrow narrow) valueShape rfl
          (fun holds evaluation =>
            ⟨holds.1.writeOwned fresh (unboxLet_unheaped boxing valueShape evaluation).2,
              holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | usizeSet includes directContext_eq setters indexFit _ nextRecursive =>
      exact LocatedEntryRelation.countedOfTrueStep
        (setters.countedUSizeSetRecursiveWith (certified := certified) includes
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ indexFit
          (fun holds step => CoveredFact.usizeSet holds step) (extra := fun _ _ _ => True)
          (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (nextRecursive bounded)

/-- Soundness of `CoveredRunReady`: a counted simulation from `headroom` to `finalHeadroom` at the
covered fact (`CountedReturnRecursive`), for every program of `certified`, when the calls of the
names of `signatures` are `CoveredCallRuns` (`runs`) and the count 1 has room for `headroom`
(`bounded`), by the node rules `coveredDecCallRecursive`,
`coveredDecKnownCallRecursive`, `coveredIncRecursive`, `coveredProjectionLetRecursive` and
`coveredCallLetRecursive`. It is
`CoveredRunReady.countedReturnRecursiveAbove` at the premise that always holds. -/
theorem CoveredRunReady.countedReturnRecursive
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CoveredFact frame owned)
      code root :=
  CoveredRunReady.countedReturnRecursiveAbove checkedProgramInput directTarget functionNames
    compatibility (runs.above (above := fun _ _ _ => True)) (fun _ _ => trivial) ready bounded root

/-- A covered body of a generated callee, entered at the covered fact, is a
`CountedClightCallReturn`: `lower_countedCallClightCallReturn` with `CoveredRunReady` and
`CoveredCallRuns` in place of `CountedCallRunReady` and `CountedCallRuns`, and the covered fact
at the entry state in place of `CountsAtLeast`, when the count 1 has room for `headroom`. -/
theorem lower_coveredCallClightCallReturn
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom headroom
        owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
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
  exact (CountedClightCallReturn.of_countedReturnRecursive callee
    (fun _ _ _ _ _ =>
      CoveredRunReady.countedReturnRecursive checkedProgramInput directTarget
        callee.functionNames compatibility runs ready bounded)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    entryFact execution).allArguments (bindParams_length_eq_of_some bound)
      callee.parameters_length

/-- The `CountedClightCallRun` of `lower_coveredCallClightCallReturn`: from every caller frame, the
call steps back to the caller with the result in the temporary. -/
theorem lower_coveredCallClightCallRun
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom headroom
        owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  (lower_coveredCallClightCallReturn checkedProgramInput callee baseContext_eq runs ready bounded
    typed bound entryFact execution).callRun

/-- `CoveredRunReady` at another call relation: the constructors read `primitives` only through
`DecrementRefinement`, which does not read the calls (`decrementRefinement_withCall`), and through
the literal and unbox steps, which a call relation does not change. -/
theorem CoveredRunReady.withCall
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    CoveredRunReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType caller signatures frame finalHeadroom headroom owned code := by
  induction ready with
  | «return» fvarId ready le owned_mem => exact .return fvarId ready le owned_mem
  | projection a b c d e f _ ih => exact .projection a b c d e f ih
  | inc a b c _ ih => exact .inc a b c ih
  | decCall a b c d _ ih => exact .decCall a (decrementRefinement_withCall b call) c d ih
  | persistentInc _ ih => exact .persistentInc ih
  | persistentDec a _ ih => exact .persistentDec (decrementRefinement_withCall a call) ih
  | call a notTail b c d e f g h i j _ ih => exact .call a notTail b c d e f g h i j ih
  | scalarLiteral a literalRefinement b c d j _ ih =>
      exact .scalarLiteral a literalRefinement b c d j ih
  | unbox a b boxing c d e j _ ih => exact .unbox a b ⟨boxing.box, boxing.unbox⟩ c d e j ih
  | scalarIf a b c _ ih => exact .scalarIf a b c ih
  | scalarSwitch a b c d _ ih => exact .scalarSwitch a b c d ih
  | decKnownCall a b c d e _ ih =>
      exact .decKnownCall a (decrementRefinement_withCall b call) c d e ih
  | boxedScalar a b literalRefinement c d e f _ ih =>
      exact .boxedScalar a b literalRefinement c d e f ih
  | natural a b literalRefinement c d e f _ ih => exact .natural a b literalRefinement c d e f ih
  | reference a b c d e f g h i _ ih => exact .reference a b c d e f g h i ih
  | scalarSet a b c d e f _ ih => exact .scalarSet a b c d e f ih
  | unboxNarrow a b boxing c d e j _ ih =>
      exact .unboxNarrow a b ⟨boxing.box, boxing.unbox⟩ c d e j ih
  | usizeSet a b c d _ ih => exact .usizeSet a b c d ih

/-- The owned parameters, read in a state where each parameter reads its argument, are the owned
arguments. -/
theorem filterMap_ownedArguments {read : FVarId → Option CertiLean.Runtime.Value} :
    ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value},
      params.length = arguments.length →
      (∀ param value, (param, value) ∈ params.zip arguments → read param.fvarId = some value) →
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
          (params.map (·.fvarId))).filterMap read =
        CertiLean.Runtime.ownedArguments (params.map (·.borrow)) arguments
  | [], [], _, _ => rfl
  | [], _ :: _, length, _ => by simp at length
  | _ :: _, [], length, _ => by simp at length
  | param :: params, value :: values, length, reads => by
      have rest := filterMap_ownedArguments (read := read) (params := params)
        (arguments := values) (by simpa using length)
        (fun other otherValue member => reads other otherValue (List.mem_cons_of_mem _ member))
      have head := reads param value List.mem_cons_self
      unfold CertiLean.Runtime.ownedArguments at rest ⊢
      cases borrow : param.borrow <;>
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, borrow, head,
          Bool.false_eq_true, ↓reduceIte, rest]

/-- The covered fact at the entry of a callee: binding parameters with distinct names to the
arguments, in the frame `Source.Model.enter state`, from a state at `Entry` for the owned
arguments and a frame, in the heap scope, gives `CoveredFact` for the owned parameters and the
frame: binding keeps the heap and the next address, and each owned parameter reads its argument. -/
theorem CoveredFact.bindParams {primitives : Runtime.Primitives}
    {params : List (Param .impure)} {arguments frame : List CertiLean.Runtime.Value}
    {state entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (bound :
      bindParams (Runtime.model primitives) params arguments (Source.Model.enter state) =
        some entryState)
    (entry :
      Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) arguments ++ frame) state
        state)
    (scope : Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap) :
    CoveredFact frame
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
      entryState := by
  obtain ⟨heap_eq, next_eq⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  have same : entryState = { state with locals := entryState.locals } := by
    cases entryState
    cases state
    simp only [Source.Model.enter] at heap_eq next_eq
    subst heap_eq
    subst next_eq
    rfl
  have reads := filterMap_ownedArguments (read := entryState.read)
    (bindParams_length_eq_of_some bound)
    (fun _ _ member => bindParams_read_of_mem_zip distinct bound member)
  refine ⟨?_, Source.Ownership.Invariant.ChildrenPresent.bindParams
    (state := Source.Model.enter state) scope.1 bound, ?_⟩
  · show Source.Ownership.Invariant.Entry (_ ++ frame) entryState entryState
    rw [reads, same]
    exact ⟨Source.Ownership.Invariant.Rel.refl _, entry.below, entry.covers, entry.live⟩
  · intro address object lookup
    rw [heap_eq] at lookup
    exact scope.2 address object lookup

/-- Every synchronous release keeps `CountsFit`: it lowers counts by non-final decrements and
frees objects. -/
theorem CountsFit.release {headroom : Nat} {worklist worklist' : List CertiLean.Runtime.Value}
    {source later : CertiLean.Runtime.State} (fits : CountsFit headroom source)
    (release : CertiLean.Runtime.SynchronousRelease worklist source worklist' later) :
    CountsFit headroom later := by
  induction release with
  | refl => exact fits
  | tail step remaining ih =>
      apply ih
      cases step with
      | tagged => exact fits
      | uncounted => exact fits
      | nonfinal lookup decrement =>
          exact fits.replaceObject ((fits _ _ lookup).decrementNonfinal decrement)
      | final present isFinal children =>
          rename_i _ _ address _
          intro candidate found lookup
          by_cases same : candidate = address
          · subst same
            simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase_self]
              at lookup
          · simp only [CertiLean.Runtime.State.eraseObject,
              CertiLean.Runtime.Heap.erase_other _ _ _ same] at lookup
            exact fits candidate found lookup

/-- A nonpersistent `dec` with no known object count keeps `CountsFit`. -/
theorem CountsFit.decrement {headroom count : Nat} {value : CertiLean.Runtime.Value}
    {check : Bool} {source later : CertiLean.Runtime.State} (fits : CountsFit headroom source)
    (step : CertiLean.Runtime.ReferenceDecrement value count check false none source later) :
    CountsFit headroom later := by
  cases step with
  | taggedChecked => exact fits
  | genericHeap _ release => exact fits.release release

/--
**The source half of a covered call, for all programs.** A run of a `CoveredRunReady` body
`code`, in every join environment, from a state at the covered fact for the owned locals `owned`
and the frame `frame` whose counts have room for `headroom` (`CountsFit`) below the largest count
(`bounded`), that returns `result`
in `finalState`, ends at `Entry` for `result` and `frame` (at `finalState` itself), in the heap
scope (`ChildrenPresent` and `State.CascadeHeap`), with room for `finalHeadroom`, when the calls
keep `CertiLean.Runtime.CallContract` at the borrow flags and costs of `signatures`
(`contract`).

By induction on `ready`, inverting the run at each node (`Exec.return_iff`, `Exec.let_iff`,
`Exec.increment_iff`, `Exec.decrement_iff`): `return` by `OwnedLocalsCovered.returned`, the
projection by `OwnedLocalsCovered.write` and `CountsFit.write`, the `inc` by
`OwnedLocalsCovered.increment` and `CountsFit.increment` (whose room is that of
`State.CascadeHeap.increment`), the `dec` by `OwnedLocalsCovered.decrement`,
`Entry.releasable_of_decrement` and `CountsFit.decrement`, the `dec` with a known object count by
`OwnedLocalsCovered.decrementKnown` and `CountsFit.release`, the persistent nodes keep the state,
the call by `OwnedLocalsCovered.call_frame`, the scalar literal, the unbox and the boxed scalar
by `OwnedLocalsCovered.writeOwned` and `CountsFit.write`, the scalar store by
`CoveredFact.scalarSet` and `CountsFit.scalarSet`, and the machine-word store by
`CoveredFact.usizeSet` and `CountsFit.usizeSet`. -/
theorem CoveredRunReady.returns
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure} {joins : JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code)
    (fact : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed directContext owned state)
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31)
    (execution :
      Exec (Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit finalHeadroom finalState ∧
      (Direct.isObjectType returnType = true →
        ∀ scalar, result ≠ .scalar scalar) := by
  induction ready generalizing state with
  | «return» fvarId ready le owned_mem =>
      obtain ⟨value, read, returned⟩ := (Exec.return_iff _ _ _ _ _).mp execution
      have read : state.read fvarId = some value := read
      cases returned
      refine ⟨fact.1.returned owned_mem read, fact.2.1, fact.2.2, fits.mono le, ?_⟩
      intro objectType scalar isScalar
      subst isScalar
      obtain ⟨localType, surfaceType, lookup, localEmission, resultEmission⟩ := ready
      rw [Direct.ofImpureType_of_isObjectType _ objectType] at resultEmission
      cases resultEmission
      have localObject := boxed owned_mem read lookup
      rw [Direct.isObjectType_of_ofImpureType localEmission] at localObject
      cases localObject
  | projection _ _ _ valueShape _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨object, _, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      cases projection
      exact ih ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write_fresh fresh) (fits.write _ _) bounded nextExecution
  | @inc headroom owned objectId count check next _ _ _ _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have room : CountsFit count state := fits.mono (Nat.le_add_left count headroom)
      exact ih
        ⟨fact.1.increment read step, fact.2.1.increment step,
          fact.2.2.increment step fun address object references _ lookup single => by
            have own := room address object lookup
            rw [single] at own
            exact own⟩
        (by
          intro id scalar type member idRead lookup
          rw [CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step id] at idRead
          rcases List.mem_append.mp member with member | member
          · obtain rfl := List.eq_of_mem_replicate member
            rw [read] at idRead
            cases idRead
            cases step
          · exact boxed member idRead lookup)
        (fits.increment step) (by omega) nextExecution
  | @decCall headroom owned kept objectId check next _ decrementRefinement _ reorder _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := decrementRefinement.decrement step
      exact ih (fact.decrement reorder read step)
        ((boxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.decrement step) bounded nextExecution
  | persistentInc _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      cases step
      exact ih fact boxed fits bounded nextExecution
  | persistentDec decrementRefinement _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      cases decrementRefinement.decrement step
      exact ih fact boxed fits bounded nextExecution
  | @call headroom owned consumed kept declaration next signature ids callLet notTail
      signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
      resultBoxed _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [callLet.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      have objects_eq := signatureObjects_of_eq signature_eq
      have boxedArguments :
          CertiLean.Runtime.ObjectArgumentsBoxed
            (signatureObjects signatures callLet.name).1 values := by
        rw [objects_eq]
        refine CallParameterTypes.objectArgumentsBoxed boxed parameterTypes ?_
          argumentsEvaluation
        intro id member
        rw [arguments_eq] at member
        obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
        cases same
        exact ownedIds _ otherMember
      rw [arguments_eq] at argumentsEvaluation
      obtain ⟨ownedValues, allocated⟩ :=
        coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) fact
          argumentsEvaluation
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      obtain ⟨covered, children, cascade, fits', reads, boxedResult⟩ :=
        (fact.1.perm reorder).call_frame contract flags_eq fact.2 fits ownedValues allocated
          boxedArguments bounded called fresh
      rw [objects_eq] at boxedResult
      exact ih ⟨covered, children, cascade⟩
        (((boxed.of_read reads).subset fun _ member =>
            reorder.symm.subset (List.mem_append_right _ member)).write
          (by
            intro scalar type isScalar lookup
            cases objectResult : Direct.isObjectType signature.callee.declaration.type
            · exact resultBoxed objectResult type lookup
            · exact absurd isScalar (boxedResult objectResult scalar)))
        fits' (by omega) nextExecution
  | scalarLiteral _ literalRefinement valueShape scalarLiteral fresh localScalar _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, unheaped⟩ :=
        scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun _ lookup => localScalar _ lookup) (fits.write _ _) bounded
        nextExecution
  | unbox _ _ boxing valueShape _ fresh localScalar _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, unheaped⟩ :=
        unboxLet_unheaped boxing valueShape evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun _ lookup => localScalar _ lookup) (fits.write _ _) bounded
        nextExecution
  | scalarIf _ _ _ _ ih | scalarSwitch _ _ _ _ _ ih =>
      obtain ⟨_, _, _, _, _, selection, bodyExecution⟩ :=
        (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact ih alternative member fact boxed fits bounded bodyExecution
  | @decKnownCall headroom owned kept objectId check objects next _ decrementRefinement _ _ reorder _
      ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := decrementRefinement.decrement step
      have after := (fact.1.perm reorder).decrementKnown fact.2.1 fact.2.2 read step
      obtain ⟨_, release⟩ := after.2.2.2
      exact ih ⟨after.1, after.2.1, after.2.2.1⟩
        ((boxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.release release) bounded nextExecution
  | boxedScalar _ _ _ valueShape _ _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      exact ih ⟨fact.1.writeOwnedShared fresh (by nofun) _, fact.2.1.write _ _, fact.2.2.write _ _⟩
        ((boxed.write fun isScalar _ => by cases isScalar).subset fun _ member => by
          rcases List.mem_append.mp member with copy | rest
          · exact (List.eq_of_mem_replicate copy) ▸ List.mem_cons_self
          · exact rest)
        (fits.write _ _) bounded nextExecution
  | natural _ _ literalRefinement valueShape range _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have unscalar : ∀ scalar, value ≠ .scalar scalar := by
        rw [valueShape] at evaluation
        cases literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation) with
        | natImmediate => nofun
        | natMPZ large =>
            rw [CertiLean.Runtime.smallNatBound_lean64] at large
            exact absurd (Nat.lt_trans range (by decide : UInt32.size < 2 ^ 63))
              (Nat.not_lt.mpr large)
      obtain ⟨rfl, unheaped⟩ := naturalLet_unheaped literalRefinement valueShape range evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun isScalar _ => absurd isScalar (unscalar _)) (fits.write _ _) bounded
        nextExecution
  | @reference headroom owned consumed kept declaration next info arguments _ _ _ _ valueShape
      arguments_eq reference objectTypes reorder fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have holds :=
        fact.constructorLet valueShape arguments_eq reference objectTypes reorder fresh boxed
          evaluation
      rw [valueShape] at evaluation
      obtain ⟨values, -, allocation⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
      have allocated : state.allocateConstructor info values = (evaluatedState, value) :=
        CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
      obtain ⟨rfl, rfl⟩ :
          evaluatedState = (state.allocateConstructor info values).1 ∧
            value = (state.allocateConstructor info values).2 :=
        ⟨(congrArg Prod.fst allocated).symm, (congrArg Prod.snd allocated).symm⟩
      exact ih holds
        (((boxed.of_read (CertiLean.Runtime.State.read_allocateConstructor state info
              values)).subset fun _ member =>
            reorder.symm.subset (List.mem_append_right _ member)).write
          fun isScalar _ => by cases isScalar)
        ((fits.allocateConstructor bounded info values).write _ _) bounded nextExecution
  | scalarSet _ _ _ _ _ _ _ ih =>
      obtain ⟨_, _, _, -, -, step, nextExecution⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp execution
      exact ih (fact.scalarSet step) (boxed.of_read step.preserves_read) (fits.scalarSet step)
        bounded nextExecution
  | unboxNarrow _ _ boxing valueShape _ fresh localScalar _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, unheaped⟩ := unboxLet_unheaped boxing valueShape evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun _ lookup => localScalar _ lookup) (fits.write _ _) bounded
        nextExecution
  | usizeSet _ _ _ _ _ ih =>
      obtain ⟨_, _, _, -, -, step, nextExecution⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp execution
      exact ih (fact.usizeSet step) (boxed.of_read step.preserves_read) (fits.usizeSet step)
        bounded nextExecution

/-- The outcome of a covered call of the generated function of `signature` on `values` from
`state`, returning `result` in `finalState`: the call keeps the caller's reads, and from a state at
`Entry` (at the state itself) for the owned arguments and a frame `frame`, in the heap scope, with
every argument allocated:

* when the arguments have the parameter types, it is a `CountedClightCallReturn` of the generated
  function from `headroom + signature.cost` to `headroom`, at every headroom with
  `1 + (headroom + signature.cost) < 2 ^ 31`: the top-level call,
  which returns to every caller frame (`CountedClightCallReturn.callRun`) and at every call
  continuation (`CountedClightCallReturn.returning`);
* from room for `headroom + signature.cost` (`CountsFit`) below the largest count, with no
  unboxed scalar argument at a parameter of object type (`ObjectArgumentsBoxed`), it returns at
  `Entry` for the result and `frame` (at `finalState` itself), in the heap scope, with room for
  `headroom`, and the result is no unboxed scalar when the callee's result type is an object
  type. -/
def CoveredCall (projectionIds : ProjectionHeaderClight.Identifiers)
    (signature : CountedSignature certified program runtime)
    (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      (ParametersTyped signature.callee.declaration.params.toList values →
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallReturn program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result) ∧
      ∀ headroom, CountsFit (headroom + signature.cost) state →
        CertiLean.Runtime.ObjectArgumentsBoxed
          (signature.callee.declaration.params.toList.map fun parameter =>
            Direct.isObjectType parameter.type) values →
        1 + (headroom + signature.cost) < 2 ^ 31 →
        CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
          finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
          (Direct.isObjectType signature.callee.declaration.type = true →
            ∀ scalar, result ≠ .scalar scalar)

/-- The calls by `primitives.call` of the names of `signatures` are `CoveredCallRuns` when every
call of a name that `signatures` maps to `signature` has the outcome `CoveredCall` of
`signature`. -/
theorem CoveredCallRuns.of_calls
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (calls :
      ∀ {name : Name} {signature : CountedSignature certified program runtime}
        {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        signatures name = some signature →
        primitives.call name values state finalState result →
        CoveredCall projectionIds signature values state finalState result) :
    CoveredCallRuns program runtime projectionIds primitives signatures where
  run := fun signature_eq typed entry scope allocated call =>
    let ⟨reads, covered⟩ := calls signature_eq call
    ⟨reads, fun headroom bounded =>
      ((covered _ entry scope allocated).1 typed headroom bounded).callRun⟩
  contract := by
    intro callee flags cost arguments state state' result frame headroom flags_eq call entry
      scope fits allocated boxedArguments bounded
    simp only [signatureFlagsCosts, Option.map_eq_some_iff, Prod.mk.injEq] at flags_eq
    obtain ⟨signature, signature_eq, flags_eq, cost_eq⟩ := flags_eq
    subst flags_eq cost_eq
    rw [signatureObjects_of_eq signature_eq] at boxedArguments ⊢
    obtain ⟨reads, covered⟩ := calls signature_eq call
    exact ⟨reads, (covered frame entry scope allocated).2 headroom fits boxedArguments bounded⟩

/-- A module `P` over `primitives` whose bodies are covered at the signatures `signatures`: the
premise `CountedModule` with `CoveredRunReady` at the owned parameters, from
`headroom + signature.cost` to `headroom`, for every caller frame, in place of
`CountedCallRunReady`, and with distinct parameter names, which the covered fact at the callee's
entry reads back (`CoveredFact.bindParams`). -/
structure CoveredModule (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- The program is the one of the certificate. -/
  input_eq : program.input = certified.program
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- The parameters of every callee have distinct names. -/
  distinct :
    ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup
  /-- Every body is covered at its owned parameters, for every caller frame, with calls of the
  signatures. -/
  ready :
    ∀ name signature, signatures name = some signature → ∀ frame headroom,
      CoveredRunReady certified program runtime projectionIds primitives
        signature.callee.directContext signature.callee.declaration.type
        signature.callee.lowered.function signatures frame headroom (headroom + signature.cost)
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow))
          (signature.callee.declaration.params.toList.map (·.fvarId)))
        signature.callee.code

/--
**The closed calls of a covered module have the covered outcome, for all programs.** For a
covered module `P` over `primitives` with signatures `signatures` (`CoveredModule`), every closed
call of `P` over `primitives.call` of a name that `signatures` maps to `signature` has the outcome
`CoveredCall` of `signature`: it keeps the caller's reads, and from `Entry` for the owned
arguments and a frame, in the heap scope, with the arguments allocated, it is a counted Clight call
run of the generated function and returns at `Entry` for the result and the frame, in the heap
scope, with the room less the cost.

By `Source.closedCall_induction`: a primitive call has no signature (`primitive`); a call of a
declaration of `P` runs the callee's body from the covered fact at its entry
(`CoveredFact.bindParams`, `distinct`), with the calls of the body `CoveredCallRuns` by the
induction hypothesis (`CoveredCallRuns.of_calls`), so `lower_coveredCallClightCallReturn` gives the
run and `CoveredRunReady.returns` the return, from no unboxed scalar in an owned parameter of
object type (`ObjectLocalsBoxed.bindParams`); leaving the callee restores the caller's locals and
keeps the callee's heap and next address.
-/
theorem CoveredModule.coveredCalls
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (signature_eq : signatures name = some signature)
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    CoveredCall projectionIds signature values state finalState result := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      ∀ signature : CountedSignature certified program runtime,
        signatures name = some signature →
          CoveredCall projectionIds signature values state finalState result)
    ?_ ?_ call signature signature_eq
  · intro name values state finalState result primitive signature signature_eq
    rw [module.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R _ inner d member body value values state entryState result bodyState binding
      execution signature signature_eq
    obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have runs :
        CoveredCallRuns program runtime projectionIds { primitives with call := R } signatures :=
      CoveredCallRuns.of_calls fun signature_eq call => inner _ _ _ _ _ call _ signature_eq
    have bindingWithCall :
        bindParams (Runtime.model { primitives with call := R })
            signature.callee.declaration.params.toList values (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
    have heap_eq : entryState.heap = state.heap :=
      (CertiLean.Runtime.State.heap_next_of_bindParams binding).1
    refine ⟨fun _ => rfl, fun frame entry scope allocated => ⟨fun typed headroom bounded => ?_,
      fun headroom fits boxedArguments bounded => ?_⟩⟩
    · exact lower_coveredCallClightCallReturn module.input_eq signature.callee
        signature.baseContext_eq runs
        ((module.ready _ signature signature_eq frame headroom).withCall R) bounded typed
        bindingWithCall
        (CoveredFact.bindParams (module.distinct _ _ signature_eq) bindingWithCall entry scope)
        execution
    · obtain ⟨returned, children, cascade, fits', boxedResult⟩ :=
        ((module.ready _ signature signature_eq frame headroom).withCall R).returns runs.contract
          (CoveredFact.bindParams (module.distinct _ _ signature_eq) bindingWithCall entry scope)
          (ObjectLocalsBoxed.bindParams (module.distinct _ _ signature_eq)
            signature.callee.parameterTypes
            (fun _ member => (CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
            boxedArguments bindingWithCall)
          (fits.of_heap_eq heap_eq) bounded execution
      exact ⟨⟨CertiLean.Source.Ownership.Invariant.Rel.refl _, returned.below, returned.covers,
        returned.live⟩, children, cascade, fits', boxedResult⟩

/--
**The closed calls of a covered module are covered call runs, for all programs.** For a covered
module `P` over `primitives` with signatures `signatures` (`CoveredModule`), the closed calls of
`P` over `primitives.call` are `CoveredCallRuns` of `signatures` (`CoveredModule.coveredCalls`,
`CoveredCallRuns.of_calls`).
-/
theorem CoveredModule.coveredCallRuns
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures) :
    CoveredCallRuns program runtime projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures :=
  CoveredCallRuns.of_calls fun signature_eq call => module.coveredCalls signature_eq call

end CertiLean.CompCert.V318.Concrete.Runtime
