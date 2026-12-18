/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.RefCount.RunFrame
import CertiLean.Simulation.Concrete.Heap.CountedCascade
import CertiLean.Simulation.Concrete.Heap.CoveredRun

/-!
# Runs on owned locals keep their caller's frame

`LocalsRunReady.keepsWith`: every source execution of a body with a strict `LocalsRunReady` (every
returned local is owned) at a table of statics and a table of once cells whose reads leave the
state unchanged, from a state whose owned locals are ready (`OwnedPersistentReady`) beside a frame
of values `frame` (the values of the owned locals and `frame` together are
`CountedArgumentsReady`) and whose counts have room for the headroom of the body (`CountsFit`),
returns a value `result` such that `result :: frame` is `CountedArgumentsReady`, with room for the
final headroom. It holds for every program, function, code and frame: it is the frame half of
`Runtime.RunCallsKeep` for the runs of a body. `LocalsRunReady.keeps` is its instance at no
tables.

* `State.filterMap_read_write_cons`: the values of a fresh local written in front of other locals.
* `CountedArgumentsReady.of_reads`, `writeFresh`, `writeOwned`: the frame steps of a change of the
  heap that keeps the reads, of a write of a local that is not owned, and of a write of a new owned
  local. `CountedArgumentsReady.cons_unnamed`: a value that is not a heap object in front of the
  values.
* `OwnedPersistentReady.writeUnowned`: a write of a local that is neither owned nor borrowed keeps
  the owned and borrowed locals ready, with no persistent local.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The locals `writtenId :: others`, after a write of `value` at `writtenId` with a name no local
of `others` has, read `value` in front of the values of `others`. -/
theorem _root_.CertiLean.Runtime.State.filterMap_read_write_cons
    {state : CertiLean.Runtime.State} {others : List FVarId} {writtenId : FVarId}
    {value : CertiLean.Runtime.Value} (fresh : ∀ other ∈ others, other.name ≠ writtenId.name) :
    (writtenId :: others).filterMap (state.write writtenId value).read =
      value :: others.filterMap state.read := by
  simp only [List.filterMap_cons, CertiLean.Runtime.State.read_write, ↓reduceIte]
  exact congrArg _ (CertiLean.Runtime.State.filterMap_read_write fresh)

/-- The values of the owned locals beside a frame depend on the reads of the locals only. -/
theorem _root_.CertiLean.Runtime.CountedArgumentsReady.of_reads {owned : List FVarId}
    {frame : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (ready :
      CertiLean.Runtime.CountedArgumentsReady (owned.filterMap state.read ++ frame) later)
    (reads : ∀ fvarId, later.read fvarId = state.read fvarId) :
    CertiLean.Runtime.CountedArgumentsReady (owned.filterMap later.read ++ frame) later := by
  rw [show later.read = state.read from funext reads]
  exact ready

/-- The frame step of a write of a local that is not owned: the values of the owned locals beside
the frame stay `CountedArgumentsReady`. -/
theorem _root_.CertiLean.Runtime.CountedArgumentsReady.writeFresh {owned : List FVarId}
    {frame : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    {writtenId : FVarId} {value : CertiLean.Runtime.Value}
    (ready :
      CertiLean.Runtime.CountedArgumentsReady (owned.filterMap state.read ++ frame) state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name) :
    CertiLean.Runtime.CountedArgumentsReady
      (owned.filterMap (state.write writtenId value).read ++ frame)
      (state.write writtenId value) := by
  rw [CertiLean.Runtime.State.filterMap_read_write fresh]
  exact ready.of_heap_eq rfl rfl

/-- The frame step of a write of a new owned local `writtenId` with the head value `value`, in a
state `later` with the locals of `state`. -/
theorem _root_.CertiLean.Runtime.CountedArgumentsReady.writeOwned {owned : List FVarId}
    {frame : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    {writtenId : FVarId} {value : CertiLean.Runtime.Value}
    (ready :
      CertiLean.Runtime.CountedArgumentsReady (value :: (owned.filterMap state.read ++ frame))
        later)
    (reads : ∀ fvarId, later.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name) :
    CertiLean.Runtime.CountedArgumentsReady
      ((writtenId :: owned).filterMap (later.write writtenId value).read ++ frame)
      (later.write writtenId value) := by
  rw [CertiLean.Runtime.State.filterMap_read_write_cons fresh,
    show later.read = state.read from funext reads]
  exact ready.of_heap_eq rfl rfl

/-- A value that is not a heap object in front of `CountedArgumentsReady` values keeps them
`CountedArgumentsReady`: it names no address. -/
theorem _root_.CertiLean.Runtime.CountedArgumentsReady.cons_unnamed
    {arguments : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.CountedArgumentsReady arguments state)
    (scalar : ∀ address, value ≠ .heap address) :
    CertiLean.Runtime.CountedArgumentsReady (value :: arguments) state := by
  have unnamed : ∀ address, CertiLean.Runtime.Value.heap address ∉ [value] :=
    fun address member => scalar address (List.mem_singleton.mp member).symm
  obtain ⟨release, below, counted, fields, single⟩ := ready
  exact ⟨CertiLean.Runtime.ReleaseReady.append_unnamed release unnamed, below, counted, fields,
    fun address reaches => single address (reaches.of_roots fun target member =>
      .root ((List.mem_cons.mp member).resolve_left fun same => scalar target same.symm))⟩

/-- A synchronous release of the first value of `CountedArgumentsReady` values that stops at any
worklist `rest` (the object fields past the count of a known-layout decrement) leaves the other
values `CountedArgumentsReady`: the release keeps the heap facts and the shapes, and the objects
in `rest` keep their counts (`ReleaseReady.sub`). -/
theorem _root_.CertiLean.Runtime.CountedArgumentsReady.releaseLeaving
    {value : CertiLean.Runtime.Value} {others rest : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.CountedArgumentsReady (value :: others) state)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later) :
    CertiLean.Runtime.CountedArgumentsReady others later := by
  have released : CertiLean.Runtime.ReleaseReady later others :=
    (ready.1.release ready.2.1 (release.append others)).sub fun item => by
      rw [List.count_append]
      exact Nat.le_add_left _ _
  refine ⟨released, release.preserves_heapBelowNext ready.2.1,
    release.countedHeap ready.2.2.1, release.fieldsBelowNext ready.2.2.2.1,
    fun address reaches => ?_⟩
  have shapes := release.shapesOf
  obtain ⟨object', lookup', _⟩ := released address reaches
  obtain ⟨object, lookup, _, kind⟩ := shapes address object' lookup'
  obtain ⟨found, references, foundLookup, counted⟩ :=
    ready.2.2.2.2 address
      ((reaches.of_shapesOf shapes).mono fun _ member => List.mem_cons_of_mem _ member)
  obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
  obtain ⟨references', counted'⟩ := kind.mpr ⟨references, counted⟩
  exact ⟨object', references', lookup', counted'⟩

/-- A write of any value to a local whose name is not that of an owned or borrowed local keeps
`OwnedPersistentReady` with no persistent local: the locals it speaks of and the heap are
unchanged. -/
theorem _root_.CertiLean.Runtime.OwnedPersistentReady.writeUnowned
    {owned borrowed : List FVarId} {state : CertiLean.Runtime.State} {writtenId : FVarId}
    {value : CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.OwnedPersistentReady owned borrowed [] state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name)
    (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ writtenId.name) :
    CertiLean.Runtime.OwnedPersistentReady owned borrowed [] (state.write writtenId value) := by
  refine ⟨ready.1.write fresh, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_, (fun _ member => nomatch member),
    ready.2.2.2.2.2.2.write fresh⟩
  rw [CertiLean.Runtime.State.filterMap_read_write fresh]
  rw [CertiLean.Runtime.State.read_write] at borrowedRead
  split at borrowedRead
  · next same => exact absurd same (freshBorrowed borrowedId member)
  · exact CertiLean.Runtime.ReachesWith.of_heap_eq (state' := state) rfl
      (ready.2.2.2.2.1 borrowedId member address borrowedRead)

/-- **Runs on owned locals keep their caller's frame.** Every execution of a body `code` with a
strict `LocalsRunReady certified program runtime projectionIds primitives directContext returnType
finalHeadroom pointers cells true headroom owned borrowed code` (every returned local owned) whose
calls of `primitives` at the names of the tables leave the state unchanged (`reads`), at every
join environment, from a state whose owned and borrowed locals are
`OwnedPersistentReady` with no persistent local (`fact`), whose values of the owned locals beside
`frame` are `CountedArgumentsReady` (`frameReady`) and whose counts have room for increments by
`headroom` (`fits`), to a returned `result` in `finalState`, ends with `result :: frame`
`CountedArgumentsReady` and room for `finalHeadroom`. It holds for every program, function, code
and frame.

By induction on `ready`, inverting the run at each node: the return of an owned local by
`CountedArgumentsReady.returned`, the writes of fresh locals (projection, scalar literal) by
`State.filterMap_read_write`, the boxed scalar, a new owned local, by
`CountedArgumentsReady.cons_unnamed` and `writeOwned`, the constructor by
`CountedArgumentsReady.allocateConstructor`, the increment by `CountedArgumentsReady.increment`
(its room from `fits`, the reach of its value from the owned locals by
`OwnedPersistentReady.reached`), the releases by
`CountedArgumentsReady.release` (`releaseLeaving` for a known-layout decrement, which may leave
the object fields past its count), the permutation by `CountedArgumentsReady.perm`, and the call by
the `keeps` field of its node at the frame of the other owned locals and `frame`; a read of a
table writes a local that is neither owned nor borrowed (`OwnedPersistentReady.writeUnowned`). -/
theorem LocalsRunReady.keepsWith
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {finalHeadroom headroom : Nat} {owned borrowed : List FVarId}
    {code : Code .impure} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells true headroom owned borrowed code)
    (reads :
      ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
        ∀ {arguments : List CertiLean.Runtime.Value}
          {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          primitives.call name arguments state finalState result → finalState = state)
    {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value}
    (fact : CertiLean.Runtime.OwnedPersistentReady owned borrowed [] state)
    (frameReady :
      CertiLean.Runtime.CountedArgumentsReady (owned.filterMap state.read ++ frame) state)
    (fits : CountsFit headroom state)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Runtime.CountedArgumentsReady (result :: frame) finalState ∧
      CountsFit finalHeadroom finalState := by
  induction ready generalizing state with
  | «return» fvarId _ le owns =>
      obtain ⟨value, read, returned⟩ := (Exec.return_iff _ _ _ _ _).mp execution
      have read : state.read fvarId = some value := read
      cases returned
      exact ⟨frameReady.returned (owns rfl) read, fits.mono le⟩
  | projection _ _ _ valueShape _ source fresh _ ih =>
      obtain ⟨evaluatedState, projected, evaluation, next⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨object, read, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      have stateEq := CertiLean.Runtime.ObjectProjection.preservesState projection
      subst stateEq
      exact ih (fact.projection source read projection fresh (fun _ member => nomatch member))
        (frameReady.writeFresh fresh) (fits.write _ _) next
  | constructor _ _ _ valueShape reference argumentsShape room fresh _ ih =>
      obtain ⟨evaluatedState, allocatedValue, evaluation, next⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨values, evaluatedArguments, rfl, rfl⟩ :=
        EvalLet.referenceConstructor_eq reference evaluation
      rw [argumentsShape] at evaluatedArguments
      have read := EvalArgs.filterMap_read evaluatedArguments
      rw [List.filterMap_append, List.append_assoc, ← read] at frameReady
      exact ih (fact.allocateConstructor read.symm fresh (fun _ member => nomatch member))
        ((CertiLean.Runtime.CountedArgumentsReady.allocateConstructor frameReady).writeOwned
          (fun _ => rfl) fresh)
        ((fits.allocateConstructor room _ _).write _ _) next
  | scalarLiteral _ literalRefinement valueShape scalarLiteral fresh _ ih =>
      obtain ⟨evaluatedState, literalValue, evaluation, next⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      have concrete := literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation)
      have shape : evaluatedState = state ∧ ∀ address, literalValue ≠ .heap address := by
        cases scalarLiteral <;> cases concrete <;> exact ⟨rfl, nofun⟩
      obtain ⟨stateEq, scalar⟩ := shape
      subst stateEq
      exact ih (fact.write fresh (fun _ member => nomatch member) scalar)
        (frameReady.writeFresh fresh) (fits.write _ _) next
  | scalarIf _ _ _ _ ih | scalarSwitch _ _ _ _ _ ih =>
      obtain ⟨_, _, _, _, _, selected, armExecution⟩ := (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selected
      exact ih alternative member fact frameReady fits armExecution
  | @inc headroom owned _ objectId count _ _ _ _ _ source _ ih =>
      obtain ⟨value, later, read, step, next⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have room : ∀ address object references, value = .heap address →
          state.heap address = some object →
            object.header.references = .singleThreaded references →
              references + count < 2 ^ 31 := by
        intro address object references _ lookup single
        have bound := fits address object lookup
        rw [single] at bound
        change references + (_ + _) < 2 ^ 31 at bound
        omega
      have reached : ∀ address, value = .heap address →
          CertiLean.Runtime.Reaches state (owned.filterMap state.read ++ frame) address := by
        intro address isHeap
        subst isHeap
        exact (fact.reached source read).mono fun _ member => List.mem_append_left _ member
      refine ih (fact.increment source read room step) ?_ (fits.increment step) next
      rw [show later.read = state.read from
          funext (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step),
        List.filterMap_append, List.filterMap_replicate_of_some read, List.append_assoc]
      exact frameReady.increment reached room step
  | @dec _ _ _ objectId _ _ decrementRefinement _ _ _ _ _ ih =>
      obtain ⟨value, later, read, step, next⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have release : CertiLean.Runtime.SynchronousRelease [value] state [] later := by
        cases decrementRefinement.decrement step with
        | genericHeap _ release => exact release
      rw [List.filterMap_cons_some read] at frameReady
      exact ih (fact.release read release)
        ((frameReady.release release).of_reads release.preserves_read) (fits.release release)
        next
  | @decCall _ _ _ objectId _ _ decrementRefinement _ _ _ ih =>
      obtain ⟨value, later, read, step, next⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have release : CertiLean.Runtime.SynchronousRelease [value] state [] later := by
        cases decrementRefinement.decrement step with
        | taggedChecked payload => exact .tail (.tagged payload [] _) (.refl [] _)
        | genericHeap _ release => exact release
      rw [List.filterMap_cons_some read] at frameReady
      exact ih (fact.release read release)
        ((frameReady.release release).of_reads release.preserves_read) (fits.release release)
        next
  | persistentInc _ ih =>
      obtain ⟨_, _, _, step, next⟩ := (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      cases step
      exact ih fact frameReady fits next
  | persistentDec decrementRefinement _ ih =>
      obtain ⟨_, _, _, step, next⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      cases decrementRefinement.decrement step
      exact ih fact frameReady fits next
  | perm perm _ ih => exact ih (fact.perm perm) (frameReady.perm perm) fits execution
  | boxedScalar _ _ _ valueShape _ _ fresh _ ih =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      refine ih ?_ ?_ (fits.write _ _) next
      · exact fact.writeOwned fresh (fun _ member => nomatch member) nofun
      · refine (frameReady.cons_unnamed ?_).writeOwned (fun _ => rfl) fresh
        exact nofun
  | closedRead member valueShape _ _ _ _ _ _ _ _ fresh freshBorrowed _ ih =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, call⟩ := Source.evalLet_fap_inv evaluation
      obtain rfl := reads _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, member, rfl⟩)) call
      exact ih (fact.writeUnowned fresh freshBorrowed) (frameReady.writeFresh fresh)
        (fits.write _ _) next
  | onceRead member valueShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fresh freshBorrowed _ ih =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, call⟩ := Source.evalLet_fap_inv evaluation
      obtain rfl := reads _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, member, rfl⟩)) call
      exact ih (fact.writeUnowned fresh freshBorrowed) (frameReady.writeFresh fresh)
        (fits.write _ _) next
  | @call _ _ _ _ _ _ _ argumentIds _ _ _ _ _ _ _ valueShape argumentsShape _ _ _ argumentTypes
      _ _ _ _ _ _ _ _ _ _ parametersNonempty covers keeps _ _ fresh _ _ _ ih =>
      obtain ⟨calledState, called, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨values, argumentsEvaluation, call⟩ := Source.evalLet_fap_inv evaluation
      have argumentsNonempty : argumentIds ≠ [] := by
        rintro rfl
        obtain ⟨_, _, parameters_eq⟩ := List.exists_cons_of_ne_nil parametersNonempty
        rw [argumentsShape, parameters_eq] at argumentTypes
        cases argumentTypes
      have values_eq := EvalArgs.filterMap_read
        (show EvalArgs _ _ (argumentIds.map Arg.fvar) _ from argumentsShape ▸ argumentsEvaluation)
      have covered := (covers call).resolve_left fun empty => argumentsNonempty (by
        have length := argumentsEvaluation.length_eq
        simp only [empty, argumentsShape, List.length_map] at length
        exact List.eq_nil_of_length_eq_zero length.symm)
      subst values_eq
      have callReady := fact.call keeps covered fresh fits
      rw [List.filterMap_append, List.append_assoc] at frameReady
      obtain ⟨locals, frames⟩ := keeps covered
      obtain ⟨after, callFits⟩ := frames _ frameReady fits
      exact ih callReady (after.writeOwned (fun fvarId => congrFun locals fvarId) fresh)
        (callFits.write _ _) next
  | @decKnown _ _ _ objectId _ _ _ decrementRefinement _ _ _ _ ih =>
      obtain ⟨value, later, read, step, next⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      obtain ⟨ready, _, release⟩ := fact.decrementKnown read (decrementRefinement.decrement step)
      rw [List.filterMap_cons_some read] at frameReady
      exact ih ready ((frameReady.releaseLeaving release).of_reads release.preserves_read)
        (fits.release release) next

/-- **Runs on owned locals keep their caller's frame, with no table of statics.**
`LocalsRunReady.keepsWith` at no tables, where no call is a read. It holds for every program,
function, code and frame. -/
theorem LocalsRunReady.keeps
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {finalHeadroom headroom : Nat} {owned borrowed : List FVarId}
    {code : Code .impure}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom [] [] true headroom owned borrowed code)
    {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value}
    (fact : CertiLean.Runtime.OwnedPersistentReady owned borrowed [] state)
    (frameReady :
      CertiLean.Runtime.CountedArgumentsReady (owned.filterMap state.read ++ frame) state)
    (fits : CountsFit headroom state)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Runtime.CountedArgumentsReady (result :: frame) finalState ∧
      CountsFit finalHeadroom finalState :=
  ready.keepsWith (fun _ member => by simp at member) fact frameReady fits execution

end CertiLean.CompCert.V318.Concrete.Runtime
