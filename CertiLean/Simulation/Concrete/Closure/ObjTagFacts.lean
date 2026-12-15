/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.CoveredCases
import CertiLean.Simulation.Concrete.Closure.ObjTagOthers
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
import CertiLean.Simulation.Concrete.Closure.Shared

/-!
# Source facts of the object `cases` in front of closure applications

The facts of the source locals and heap that the closure cases of `Closure/ObjTag.lean` carry, and
the steps that keep them. None of them reads a certificate:

* `LocatedEntryRelation.ClosureCountedRecursive.strengthen`: a closure simulation at a fact is one
  at every stronger fact;
* `ObjectTagDiscriminant.of_shapesOf`: a constructor value stays one in a state whose objects keep
  their payloads when its object is still allocated there;
* `ObjectTagDiscriminant.release` and `ObjectTagDiscriminant.decrementOwned`: the release and the
  decrement of an owned local keep the constructor values of the other owned locals;
* `ApplicationsReturnConstructors` and `CallsReturnConstructors`: every closure application, or
  every call, returns a constructor value; `MatchedApplyClosure.returnsConstructors`: the matched
  applications of calls that return constructor values return them;
* `TaggedApart.decrementShared`: the decrement of a shared local keeps every local of `tagged`
  apart from the owned locals;
* `ObjectTagDiscriminant.increment`, `SharedValues.increment` and `TaggedApart.increment`: a
  nonpersistent increment keeps every constructor value, keeps `SharedValues` when the counts have
  room for it, and, of an owned or borrowed local `x`, keeps every local of `tagged` apart from the
  owned locals and the new copies of `x`;
* `KindedBounded kinded`: the value of each local of `kinded` is a heap value or a tagged scalar
  below `2^32` (`Value.ObjectCaseTagBounded`), a fact of the locals only, which every step keeps
  that rebinds no local of `kinded` (`KindedBounded.nil`, `KindedBounded.of_reads`,
  `KindedBounded.write`); `ObjectHeaderDiscriminant.of_kinded`: at `OwnedLocalsReady`, such a value
  of an owned or borrowed local is a discriminant of any kind (`ObjectHeaderDiscriminant`).

The results hold for every program, runtime, primitives, state and code map.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

namespace LocatedEntryRelation

/-- A closure simulation at a fact is one at every stronger fact: the fact is an entry premise. -/
theorem ClosureCountedRecursive.strengthen
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {headroom : Nat}
    {fact stronger : Runtime.State → Prop}
    {body : Code .impure}
    (simulation :
      ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom fact body)
    (implies : ∀ state, stronger state → fact state) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom stronger body := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    closures sourceTyped rootExtension rootFrame execution
  exact simulation reservedValid rootAvoids rootBelow localsUnreserved located counts
    (implies _ holds) closures sourceTyped rootExtension rootFrame execution

end LocatedEntryRelation

/-- A constructor value stays one in a state whose objects keep their payloads
(`State.ShapesOf`) when its object is still allocated there. -/
theorem ObjectTagDiscriminant.of_shapesOf {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (shapes : later.ShapesOf state)
    (present : ∀ address, value = .heap address → (later.heap address).isSome)
    (tagged : ObjectTagDiscriminant state value) : ObjectTagDiscriminant later value := by
  cases tagged with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      obtain ⟨object', lookup'⟩ := Option.isSome_iff_exists.mp (present address rfl)
      obtain ⟨found, foundLookup, payload, -⟩ := shapes address object' lookup'
      rw [lookup] at foundLookup
      cases foundLookup
      exact .heap address object' lookup' objectFields usizeFields scalarBytes
        (payload.trans constructor)

/-- **Constructor values of the other owned locals survive the release of an owned local.** A
synchronous release of the value of an owned local `x` (`member`) of `OwnedLocalsReady` locals,
whatever values it leaves on its worklist (`rest`), keeps the payload of every object that stays
allocated (`SynchronousRelease.shapesOf`) and leaves the other owned locals `OwnedLocalsReady`
(`OwnedLocalsReady.release`), so their objects stay allocated: the constructor value of another
owned local (`otherMember`) stays one. -/
theorem ObjectTagDiscriminant.release {closures : Bool} {owned borrowed : List FVarId}
    {objectId other : FVarId} {value tag : CertiLean.Runtime.Value}
    {rest : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later)
    (otherMember : other ∈ owned.erase objectId) (otherRead : state.read other = some tag)
    (tagged : ObjectTagDiscriminant state tag) : ObjectTagDiscriminant later tag := by
  have after := (ready.perm (List.perm_cons_erase member)).release read release
  refine ObjectTagDiscriminant.of_shapesOf release.shapesOf (fun address heap_eq => ?_) tagged
  subst heap_eq
  obtain ⟨_, _, lookup, _⟩ :=
    after.single otherMember ((release.preserves_read other).trans otherRead)
  simp [lookup]

/-- **Constructor values of the other owned locals survive the decrement of an owned local.** The
decrement `dec x 1 c false none` of an owned local `x` (`member`) of `OwnedLocalsReady` locals is
a synchronous release of its value (`ObjectTagDiscriminant.release`): the constructor value of
another owned local (`otherMember`) stays one. -/
theorem ObjectTagDiscriminant.decrementOwned {closures : Bool} {owned borrowed : List FVarId}
    {objectId other : FVarId} {value tag : CertiLean.Runtime.Value} {check : Bool}
    {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later)
    (otherMember : other ∈ owned.erase objectId) (otherRead : state.read other = some tag)
    (tagged : ObjectTagDiscriminant state tag) : ObjectTagDiscriminant later tag := by
  cases step with
  | taggedChecked payload =>
      exact .release ready member read (.tail (.tagged payload [] _) (.refl [] _)) otherMember
        otherRead tagged
  | genericHeap _ release => exact .release ready member read release otherMember otherRead tagged

/-- `ApplicationsReturnConstructors applyClosure`: every application `applyClosure closure values
state finalState result` returns a constructor value (`ObjectTagDiscriminant`) of `finalState`.
It is a premise on every application of the model, as the premise that every application returns
an object is: worlds whose closures also return arrays, strings or closures do not meet it. -/
def ApplicationsReturnConstructors (applyClosure : CertiLean.Runtime.Value →
    List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
    CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ ⦃closure values state finalState result⦄, applyClosure closure values state finalState result →
    ObjectTagDiscriminant finalState result

/-- `CallsReturnConstructors call`: every call `call function arguments state returnState result`
returns a constructor value (`ObjectTagDiscriminant`) of `returnState`. -/
def CallsReturnConstructors (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result → ObjectTagDiscriminant returnState result

/-- **The matched applications of calls that return constructor values return them.** An
exclusive application leaves the closure object in place during the call, so the constructor
object of the result is at another address, which the erasure of the closure keeps; a shared one
ends with a non-final decrement of the closure object, a release, which keeps the payload of every
object and leaves the closure object and every other object allocated. -/
theorem MatchedApplyClosure.returnsConstructors
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsReturnConstructors call) :
    ApplicationsReturnConstructors (MatchedApplyClosure call) := by
  intro _ _ state _ result applied
  rcases applied with ⟨⟨address, _, _, _, returnState, rfl, lookup, -, payload, -, -, called,
      rfl⟩, inPlace⟩ |
    ⟨⟨address, _, _, _, _, _, rfl, -, -, -, -, -, -, called, decrement⟩, kept⟩
  · have closureKept := inPlace address _ _ _ _ rfl called
    refine ObjectTagDiscriminant.of_constructors (fun target found foundLookup constructor => ?_)
      (calls called)
    obtain ⟨_, _, _, isConstructor⟩ := constructor
    have different : target ≠ address := by
      intro same
      rw [same, closureKept, lookup] at foundLookup
      cases foundLookup
      rw [payload] at isConstructor
      cases isConstructor
    show returnState.heap.erase address target = some found
    rw [CertiLean.Runtime.Heap.erase_other _ _ _ different]
    exact foundLookup
  · cases decrement with
    | genericHeap _ release =>
      refine ObjectTagDiscriminant.of_shapesOf release.shapesOf (fun target same => ?_)
        (calls called)
      by_cases closureTarget : target = address
      · rw [closureTarget]
        exact kept address rfl
      · rw [release.heap_of_kept (kept address rfl) closureTarget]
        have returned := calls called
        subst same
        cases returned with
        | heap _ _ lookup' => simp [lookup']

/-- **Tagged locals apart from the owned ones survive the decrement of a shared local.** The
decrement of `TaggedApart.decrement`, at a local `x` among the locals `shared` whose values are
`SharedValues`, changes no local and keeps every constructor of the heap
(`SharedValues.decrement`) and the shapes of the heap, so it keeps `TaggedApart` at the same owned
locals. -/
theorem TaggedApart.decrementShared {owned borrowed shared tagged : List FVarId}
    {objectId : FVarId} {value : CertiLean.Runtime.Value} {check : Bool}
    {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state)
    (sharedReady : CertiLean.Runtime.SharedValues (shared.filterMap state.read) state)
    (member : objectId ∈ shared) (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later)
    (apart : TaggedApart owned tagged state) : TaggedApart owned tagged later := by
  have reads : later.read = state.read := funext step.preserves_read
  obtain ⟨-, -, kept⟩ :=
    CertiLean.Runtime.SharedValues.decrement ready sharedReady member read step
  have shapes : later.ShapesOf state := by
    cases step with
    | taggedChecked => exact .refl _
    | genericHeap _ release => exact release.shapesOf
  intro x xMember v xRead
  rw [reads] at xRead
  obtain ⟨tag, far⟩ := apart x xMember v xRead
  refine ⟨ObjectTagDiscriminant.of_constructors kept tag, fun address eq reaches =>
    far address eq ?_⟩
  rw [reads] at reaches
  exact CertiLean.Runtime.Reaches.of_shapesOf shapes reaches

/-- A constructor value stays one over a nonpersistent increment, which changes only the count
of the object it increments. -/
theorem ObjectTagDiscriminant.increment {value tagValue : CertiLean.Runtime.Value} {count : Nat}
    {check : Bool} {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check false state later)
    (tagged : ObjectTagDiscriminant state tagValue) : ObjectTagDiscriminant later tagValue := by
  cases tagged with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      cases step with
      | taggedChecked =>
        exact .heap address object lookup objectFields usizeFields scalarBytes constructor
      | @heap incremented target _ _ _ targetLookup =>
        by_cases same : address = target
        · subst same
          rw [lookup] at targetLookup
          cases targetLookup
          exact .heap _ _ (CertiLean.Runtime.Heap.insert_self _ _ _) objectFields usizeFields
            scalarBytes constructor
        · exact .heap address object
            (by simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
              same] using lookup) objectFields usizeFields scalarBytes constructor

/-- **A nonpersistent increment with room keeps `SharedValues`.** The increment `inc x n` of a
value whose count has room below the saturation bound only raises the single-threaded count of
its object, if any, and keeps every payload, so every object that `values` names stays
single-threaded, not a constructor and with a count above the number of times `values` names
it. -/
theorem _root_.CertiLean.Runtime.SharedValues.increment
    {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value} {count : Nat}
    {check : Bool} {state later : CertiLean.Runtime.State}
    (shared : CertiLean.Runtime.SharedValues values state)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (step : CertiLean.Runtime.Increment value count check false state later) :
    CertiLean.Runtime.SharedValues values later := by
  cases step with
  | taggedChecked => exact shared
  | @heap object address _ _ _ lookup =>
    intro target member
    obtain ⟨found, references, foundLookup, counted, closure, below⟩ := shared target member
    by_cases same : target = address
    · subst target
      rw [lookup] at foundLookup
      cases foundLookup
      refine ⟨_, references + count, CertiLean.Runtime.Heap.insert_self _ _ _, ?_, closure,
        by omega⟩
      show CertiLean.Runtime.RefCount.increment _ count = _
      rw [counted]
      exact CertiLean.Runtime.RefCount.increment_singleThreaded_of_lt
        (room _ _ _ rfl lookup counted)
    · exact ⟨found, references, by
        simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same]
          using foundLookup, counted, closure, below⟩

/-- **Tagged locals apart from the owned ones survive an increment of an owned or borrowed
local.** A nonpersistent increment `inc x n` of a local `x` among the owned locals `owned` or the
borrowed locals `borrowed` changes no local, keeps every constructor value
(`ObjectTagDiscriminant.increment`) and adds no path (`Increment.reaches_of`); the owned locals
reach the object of `x` (`OwnedLocalsReady.reached`), so the `n` new copies of `x` reach no
object of `tagged` either. -/
theorem TaggedApart.increment {closures : Bool} {owned borrowed tagged : List FVarId}
    {objectId : FVarId} {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (apart : TaggedApart owned tagged state) :
    TaggedApart (List.replicate count objectId ++ owned) tagged later := by
  have reads : later.read = state.read :=
    funext (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step)
  intro x member taggedValue taggedRead
  rw [reads] at taggedRead
  obtain ⟨tag, far⟩ := apart x member taggedValue taggedRead
  refine ⟨ObjectTagDiscriminant.increment step tag, fun address eq reaches => far address eq ?_⟩
  rw [reads] at reaches
  refine (step.reaches_of reaches).of_roots fun target named => ?_
  obtain ⟨local_, localMember, localRead⟩ := List.mem_filterMap.mp named
  rcases List.mem_append.mp localMember with copy | inOwned
  · obtain rfl := List.eq_of_mem_replicate copy
    exact ready.reached source localRead
  · exact .root (List.mem_filterMap.mpr ⟨local_, inOwned, localRead⟩)

/-- `KindedBounded kinded source`: every value of a local of `kinded` in `source` is a tagged scalar
whose payload is below `2^32` or a heap value (`Value.ObjectCaseTagBounded`). It reads the locals
only, so every step that keeps their values keeps it. -/
def KindedBounded (kinded : List FVarId) (source : CertiLean.Runtime.State) : Prop :=
  ∀ x ∈ kinded, ∀ value, source.read x = some value → value.ObjectCaseTagBounded

/-- No local, no value: `KindedBounded []` holds at every state. -/
theorem KindedBounded.nil {source : CertiLean.Runtime.State} : KindedBounded [] source :=
  fun _ member => nomatch member

/-- `KindedBounded` holds at every state with the same values of the locals. -/
theorem KindedBounded.of_reads {kinded : List FVarId} {state later : CertiLean.Runtime.State}
    (same : ∀ x, later.read x = state.read x) (bounded : KindedBounded kinded state) :
    KindedBounded kinded later := fun x member value read =>
  bounded x member value ((same x).symm.trans read)

/-- The write of a local whose name is none of `kinded` keeps `KindedBounded kinded`. -/
theorem KindedBounded.write {kinded : List FVarId} {state : CertiLean.Runtime.State}
    {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    (outside : ∀ other ∈ kinded, other.name ≠ fvarId.name) (bounded : KindedBounded kinded state) :
    KindedBounded kinded (state.write fvarId value) := fun x member written read => by
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x member)] at read
  exact bounded x member written read

/-- **A live local of `kinded` holds a discriminant of any kind.** At `OwnedLocalsReady` locals, an
owned or borrowed local (`live`) among `kinded` (`member`) holds a tagged scalar below `2^32`
(`bounded`) or an allocated heap object (`OwnedLocalsReady.reached`). -/
theorem ObjectHeaderDiscriminant.of_kinded {closures : Bool} {owned borrowed kinded : List FVarId}
    {source : CertiLean.Runtime.State} {x : FVarId} {value : CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures)
    (bounded : KindedBounded kinded source) (member : x ∈ kinded) (live : x ∈ owned ∨ x ∈ borrowed)
    (read : source.read x = some value) : ObjectHeaderDiscriminant source value := by
  cases bounded x member value read with
  | tagged payload fits => exact .tagged payload fits
  | heap address =>
      obtain ⟨object, lookup, _⟩ := ready.1 address (ready.reached live read)
      exact .heap address object lookup

end CertiLean.CompCert.V318.Concrete.Runtime
