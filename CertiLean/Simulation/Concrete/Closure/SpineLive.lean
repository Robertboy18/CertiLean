/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.SpineEntry

/-!
# Spine values of the live locals of a closure body

A loop over a recursive value releases its parameter once it has read the recursive field, and the
object of the parameter may then be freed. A fact that keeps a list of spine locals fixed for the
whole body therefore asks the spine only of the locals of the list that are still owned or
borrowed: `LiveSpines`. A release then drops the released local by itself, and a projection or an
application adds its written local to the live ones.

* `LiveSpines spines owned borrowed source`: every local of `spines` that is among `owned` or
  `borrowed` holds a spine value at its positions in `source`.
* `LiveSpines.of_localsSpines`: `LocalsSpines` gives it, at the entry of a call for example.
* `LiveSpines.caseTagBounded`, `LiveSpines.objectTag`: the value of a live local of the list is a
  tagged scalar below `2^32` or a heap value, and a constructor value.
* `LiveSpines.mono`, `LiveSpines.of_reads`, `LiveSpines.write`: fewer live locals, the same heap and
  values of the locals, or the write of a local outside the list.
* `SpineConstructors.of_constructors`, `LiveSpines.of_constructors`: a step that keeps every
  constructor object of the heap as it was and the values of the locals, such as the decrement of
  a shared local.
* `LiveSpines.projection`, `LiveSpines.increment`, `LiveSpines.release`,
  `LiveSpines.applyClosure_erased`: the steps of a closure body, each at its new owned and borrowed
  locals.
* `ParametersSpines.of_liveSpines`: the values of arguments that are live locals of the list, at a
  call.
* `spinesPassed`, `spinesPassed_sound`, `ParametersSpines.of_spinesPassed`: a check of the arguments
  of a call against the spine locals of the callee, and the spine values it gives.
* `spinesProjected`, `spinesProjected_sound`: a check of the premise of `LiveSpines.projection`.
* `ParametersSpines.keptSpines`: the arguments that `keptArguments` keeps at spine parameters are
  spine values.
* `spinesCovered`, `spinesCovered_sound`: a check that the parameters a selection chooses are spine
  parameters.
* `LiveSpines.of_enter`: the parameters bound in a fresh frame to arguments with `ParametersSpines`,
  at the entry of a call.

All results hold for every state, every list of locals and every list of positions.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- `LiveSpines spines owned borrowed source`: for every pair `(x, indices)` of `spines` whose local
`x` is among `owned` or `borrowed`, every value of `x` in `source` is a spine value at `indices`. -/
def LiveSpines (spines : List (FVarId × List Nat)) (owned borrowed : List FVarId)
    (source : CertiLean.Runtime.State) : Prop :=
  ∀ x indices, (x, indices) ∈ spines → x ∈ owned ∨ x ∈ borrowed →
    ∀ value, source.read x = some value → SpineConstructors indices source value

/-- `LocalsSpines` gives `LiveSpines` at every list of owned and borrowed locals. -/
theorem LiveSpines.of_localsSpines {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {source : CertiLean.Runtime.State}
    (holds : LocalsSpines spines source) : LiveSpines spines owned borrowed source :=
  fun x indices member _ => holds x indices member

/-- The value of a live local of `spines` is a tagged scalar below `2^32` or a heap value. -/
theorem LiveSpines.caseTagBounded {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {source : CertiLean.Runtime.State} {x : FVarId}
    {indices : List Nat} {value : CertiLean.Runtime.Value}
    (holds : LiveSpines spines owned borrowed source) (member : (x, indices) ∈ spines)
    (live : x ∈ owned ∨ x ∈ borrowed) (read : source.read x = some value) :
    value.ObjectCaseTagBounded :=
  (holds x indices member live value read).caseTagBounded

/-- The value of a live local of `spines` is a constructor value (`ObjectTagDiscriminant`). -/
theorem LiveSpines.objectTag {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {source : CertiLean.Runtime.State} {x : FVarId}
    {indices : List Nat} {value : CertiLean.Runtime.Value}
    (holds : LiveSpines spines owned borrowed source) (member : (x, indices) ∈ spines)
    (live : x ∈ owned ∨ x ∈ borrowed) (read : source.read x = some value) :
    ObjectTagDiscriminant source value :=
  (holds x indices member live value read).objectTag

/-- `LiveSpines` holds at fewer live locals. -/
theorem LiveSpines.mono {spines : List (FVarId × List Nat)}
    {owned borrowed owned' borrowed' : List FVarId} {source : CertiLean.Runtime.State}
    (live : ∀ x, x ∈ owned' ∨ x ∈ borrowed' → x ∈ owned ∨ x ∈ borrowed)
    (holds : LiveSpines spines owned borrowed source) :
    LiveSpines spines owned' borrowed' source :=
  fun x indices member isLive => holds x indices member (live x isLive)

/-- `LiveSpines` holds at every state with the same heap and the same values of the locals. -/
theorem LiveSpines.of_reads {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {state later : CertiLean.Runtime.State}
    (heap_eq : later.heap = state.heap) (same : ∀ x, later.read x = state.read x)
    (holds : LiveSpines spines owned borrowed state) : LiveSpines spines owned borrowed later :=
  fun x indices member live value read =>
    (holds x indices member live value ((same x).symm.trans read)).of_heap_eq heap_eq

/-- A spine value stays one in a state that keeps every constructor object of the heap as it was,
such as the state after the decrement of a shared local (`SharedValues.decrement`). -/
theorem SpineConstructors.of_constructors {indices : List Nat}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (kept : ∀ address object, state.heap address = some object →
      (∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) →
      later.heap address = some object)
    (spine : SpineConstructors indices state value) : SpineConstructors indices later value := by
  induction spine with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor _ fields =>
      exact .heap address object
        (kept address object lookup ⟨objectFields, usizeFields, scalarBytes, constructor⟩)
        objectFields usizeFields scalarBytes constructor fields

/-- `LiveSpines` holds at every state that keeps every constructor object of the heap as it was and
the values of the locals. -/
theorem LiveSpines.of_constructors {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {state later : CertiLean.Runtime.State}
    (kept : ∀ address object, state.heap address = some object →
      (∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) →
      later.heap address = some object)
    (same : ∀ x, later.read x = state.read x)
    (holds : LiveSpines spines owned borrowed state) : LiveSpines spines owned borrowed later :=
  fun x indices member live value read =>
    (holds x indices member live value ((same x).symm.trans read)).of_constructors kept

/-- The write of a local whose name is none of those of `spines` keeps `LiveSpines`. -/
theorem LiveSpines.write {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {state : CertiLean.Runtime.State} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (outside : ∀ x indices, (x, indices) ∈ spines → x.name ≠ fvarId.name)
    (holds : LiveSpines spines owned borrowed state) :
    LiveSpines spines owned borrowed (state.write fvarId value) := by
  intro x indices member live written read
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x indices member)] at read
  exact (holds x indices member live written read).of_heap_eq (by rfl)

/-- **The projection of a recursive field.** The write of the object field that a projection reads
at `index` from the value of a live local `objectId`, to a new borrowed local `fvarId` that has in
`spines` only lists of positions that `objectId` also has there and that contain `index`
(`passes`), keeps `LiveSpines`. -/
theorem LiveSpines.projection {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {index : Nat} {objectId fvarId : FVarId}
    {state later : CertiLean.Runtime.State} {value result : CertiLean.Runtime.Value}
    (holds : LiveSpines spines owned borrowed state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed) (read : state.read objectId = some value)
    (projection : CertiLean.Runtime.ObjectProjection index value state later result)
    (passes :
      ∀ indices, (fvarId, indices) ∈ spines → (objectId, indices) ∈ spines ∧ index ∈ indices) :
    LiveSpines spines owned (fvarId :: borrowed) (later.write fvarId result) := by
  have spine : ∀ indices, (fvarId, indices) ∈ spines → SpineConstructors indices state result :=
    fun indices member =>
      (holds objectId indices (passes indices member).1 source value read).projection
        (passes indices member).2 projection
  cases projection
  intro x indices member live written found
  rw [CertiLean.Runtime.State.read_write] at found
  by_cases same : x.name = fvarId.name
  · obtain rfl : x = fvarId := congrArg FVarId.mk same
    rw [ite_eq_left rfl] at found
    rw [← Option.some.inj found]
    exact (spine indices member).of_heap_eq (by rfl)
  · rw [ite_eq_right same] at found
    have stillLive : x ∈ owned ∨ x ∈ borrowed := by
      rcases live with inOwned | inBorrowed
      · exact .inl inOwned
      · rcases List.mem_cons.mp inBorrowed with equal | inRest
        · exact absurd (congrArg FVarId.name equal) same
        · exact .inr inRest
    exact (holds x indices member stillLive written found).of_heap_eq (by rfl)

/-- A nonpersistent increment of a live local keeps `LiveSpines` at the new owned copies. -/
theorem LiveSpines.increment {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {count : Nat} {check : Bool} {state later : CertiLean.Runtime.State}
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (holds : LiveSpines spines owned borrowed state) :
    LiveSpines spines (List.replicate count objectId ++ owned) borrowed later := by
  intro x indices member live tag read
  have stillLive : x ∈ owned ∨ x ∈ borrowed := by
    rcases live with inOwned | inBorrowed
    · rcases List.mem_append.mp inOwned with copy | inOwned
      · rw [List.eq_of_mem_replicate copy]
        exact source
      · exact .inl inOwned
    · exact .inr inBorrowed
  exact (holds x indices member stillLive tag
    ((CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step x).symm.trans
      read)).increment step

/-- **The release of an owned local.** A synchronous release of the value of an owned local
`objectId` of `OwnedLocalsReady` locals keeps `LiveSpines` at the other owned locals
(`SpineConstructors.release`); the released local need not have a spine any more. -/
theorem LiveSpines.release {spines : List (FVarId × List Nat)} {closures : Bool}
    {owned borrowed : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {rest : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later)
    (holds : LiveSpines spines owned borrowed state) :
    LiveSpines spines (owned.erase objectId) [] later := by
  intro x indices inSpines live tag laterRead
  have other : x ∈ owned.erase objectId := by
    rcases live with inOwned | inBorrowed
    · exact inOwned
    · nomatch inBorrowed
  have otherRead := (release.preserves_read x).symm.trans laterRead
  exact SpineConstructors.release ready member read release other otherRead
    (holds x indices inSpines (.inl (List.mem_of_mem_erase other)) tag otherRead)

/-- **A closure application.** Under `ApplicationsKeepFrameShapes`, an application of the owned
closure `closure` to the values of the consumed owned locals `consumed` and erased values, which
keeps the values of the locals, followed by the write of its result to `resultId`, named like no
local of `spines` (`fresh`), keeps `LiveSpines` at the owned locals `resultId :: rest`
(`SpineConstructors.applyClosure_erased`). -/
theorem LiveSpines.applyClosure_erased {spines : List (FVarId × List Nat)}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {owned borrowed consumed rest : List FVarId} {closure resultId : FVarId}
    {state finalState : CertiLean.Runtime.State}
    {closureValue result : CertiLean.Runtime.Value}
    {values extra : List CertiLean.Runtime.Value}
    (keeps : ApplicationsKeepFrameShapes applyClosure)
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : values.Perm (consumed.filterMap state.read ++ extra))
    (erased : ∀ value ∈ extra, value = .erased)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ x indices, (x, indices) ∈ spines → x.name ≠ resultId.name)
    (holds : LiveSpines spines owned borrowed state) :
    LiveSpines spines (resultId :: rest) [] (finalState.write resultId result) := by
  intro x indices inSpines live tag written
  have other : x ∈ rest := by
    rcases live with inOwned | inBorrowed
    · rcases List.mem_cons.mp inOwned with equal | inRest
      · exact absurd (congrArg FVarId.name equal) (fresh x indices inSpines)
      · exact inRest
    · nomatch inBorrowed
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (fresh x indices inSpines),
    kept] at written
  have inOwned : x ∈ owned := perm.mem_iff.mpr (by simp [other])
  exact SpineConstructors.applyClosure_erased keeps ready perm read reads erased apply other
    written (holds x indices inSpines (.inl inOwned) tag written)

/-- **The arguments of a call.** When every argument paired with a parameter that has positions
`indices` in `spines'` is a live local with `indices` in `spines` (`passed`), the values of the
arguments, in a state with `LiveSpines spines owned borrowed`, have `ParametersSpines spines'`. -/
theorem ParametersSpines.of_liveSpines {primitives : CertiLean.Runtime.Primitives}
    {spines spines' : List (FVarId × List Nat)} {owned borrowed : List FVarId}
    {state : CertiLean.Runtime.State} {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)} {values : List CertiLean.Runtime.Value}
    (holds : LiveSpines spines owned borrowed state)
    (evaluated : EvalArgs (CertiLean.Runtime.model primitives) state arguments values)
    (passed : ∀ parameter argument, (parameter, argument) ∈ parameters.zip arguments →
      ∀ indices, (parameter.fvarId, indices) ∈ spines' →
        ∃ x, argument = .fvar x ∧ (x, indices) ∈ spines ∧ (x ∈ owned ∨ x ∈ borrowed)) :
    ParametersSpines spines' state parameters values := by
  intro parameter value zipped indices member
  obtain ⟨argument, argumentZipped, evaluation⟩ := evaluated.exists_arg_of_mem_zip zipped
  obtain ⟨x, rfl, inSpines, live⟩ := passed parameter argument argumentZipped indices member
  exact holds x indices inSpines live value evaluation.fvar_read

/-- `spinesPassed spines' spines live parameters arguments`: every argument paired with a parameter
that has positions `indices` in `spines'` is a local of `live` with `indices` in `spines`. It checks
the arguments of a call against the spine locals of the callee. -/
def spinesPassed (spines' spines : List (FVarId × List Nat)) (live : List FVarId) :
    List (Param .impure) → List (Arg .impure) → Bool
  | parameter :: parameters, argument :: arguments =>
      (spines'.all fun entry =>
        entry.1 != parameter.fvarId ||
          match argument with
          | .fvar x => live.contains x && spines.contains (x, entry.2)
          | _ => false) &&
        spinesPassed spines' spines live parameters arguments
  | _, _ => true

/-- Arguments that pass `spinesPassed spines' spines live` are, at each parameter with positions
`indices` in `spines'`, locals of `live` with `indices` in `spines`. -/
theorem spinesPassed_sound {spines' spines : List (FVarId × List Nat)} {live : List FVarId} :
    ∀ {parameters : List (Param .impure)} {arguments : List (Arg .impure)},
      spinesPassed spines' spines live parameters arguments = true →
        ∀ parameter argument, (parameter, argument) ∈ parameters.zip arguments →
          ∀ indices, (parameter.fvarId, indices) ∈ spines' →
            ∃ x, argument = .fvar x ∧ (x, indices) ∈ spines ∧ x ∈ live
  | [], _, _, _, _, member, _, _ => by simp at member
  | _ :: _, [], _, _, _, member, _, _ => by simp at member
  | first :: parameters, head :: arguments, checked, parameter, argument, member, indices,
      inSpines => by
      simp only [spinesPassed, Bool.and_eq_true, List.all_eq_true] at checked
      rw [List.zip_cons_cons, List.mem_cons] at member
      rcases member with same | member
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        have found := checked.1 (parameter.fvarId, indices) inSpines
        simp only [bne_self_eq_false, Bool.false_or] at found
        cases argument with
        | fvar x =>
            simp only [Bool.and_eq_true] at found
            exact ⟨x, rfl, List.contains_iff_mem.1 found.2, List.contains_iff_mem.1 found.1⟩
        | erased => cases found
        | type _ impure => cases impure
      · exact spinesPassed_sound checked.2 parameter argument member indices inSpines

/-- **The arguments of a call, by the check.** In a state with `LiveSpines spines owned borrowed`,
the values of arguments that pass `spinesPassed spines' spines (owned ++ borrowed)` have
`ParametersSpines spines'` (`ParametersSpines.of_liveSpines`, `spinesPassed_sound`). -/
theorem ParametersSpines.of_spinesPassed {primitives : CertiLean.Runtime.Primitives}
    {spines spines' : List (FVarId × List Nat)} {owned borrowed : List FVarId}
    {state : CertiLean.Runtime.State} {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)} {values : List CertiLean.Runtime.Value}
    (holds : LiveSpines spines owned borrowed state)
    (evaluated : EvalArgs (CertiLean.Runtime.model primitives) state arguments values)
    (checked : spinesPassed spines' spines (owned ++ borrowed) parameters arguments = true) :
    ParametersSpines spines' state parameters values :=
  .of_liveSpines holds evaluated fun parameter argument zipped indices member =>
    let ⟨x, same, inSpines, live⟩ :=
      spinesPassed_sound checked parameter argument zipped indices member
    ⟨x, same, inSpines, List.mem_append.mp live⟩

/-- `spinesProjected spines fvarId objectId index`: every list of positions that `fvarId` has in
`spines` is one that `objectId` also has there and contains `index`. It checks the premise `passes`
of `LiveSpines.projection`. -/
def spinesProjected (spines : List (FVarId × List Nat)) (fvarId objectId : FVarId) (index : Nat) :
    Bool :=
  spines.all fun entry =>
    entry.1 != fvarId || spines.contains (objectId, entry.2) && entry.2.contains index

/-- A projection that passes `spinesProjected` has the premise `passes` of
`LiveSpines.projection`. -/
theorem spinesProjected_sound {spines : List (FVarId × List Nat)} {fvarId objectId : FVarId}
    {index : Nat} (checked : spinesProjected spines fvarId objectId index = true) :
    ∀ indices, (fvarId, indices) ∈ spines → (objectId, indices) ∈ spines ∧ index ∈ indices := by
  intro indices member
  have found := List.all_eq_true.mp checked (fvarId, indices) member
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at found
  exact ⟨List.contains_iff_mem.1 found.1, List.contains_iff_mem.1 found.2⟩

/-- **The selected arguments of a call.** Of arguments with `ParametersSpines spines`, as many as
the parameters, every value that `keptArguments select` keeps, at parameters that `select` takes
only among those with positions in `spines` (`selected`), is a spine value. So such values are
constructor values and tagged scalars below `2^32` or heap values (`SpineConstructors.objectTag`,
`SpineConstructors.caseTagBounded`), as the entry of a closure call asks of its tagged and kinded
arguments. -/
theorem ParametersSpines.keptSpines {spines : List (FVarId × List Nat)}
    {state : CertiLean.Runtime.State} {select : Param .impure → Bool} :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value},
      ParametersSpines spines state parameters arguments →
        parameters.length = arguments.length →
        (∀ parameter ∈ parameters, select parameter = true →
          ∃ indices, (parameter.fvarId, indices) ∈ spines) →
        ∀ value ∈ keptArguments select parameters arguments,
          ∃ indices, SpineConstructors indices state value
  | [], arguments, _, length, _, value, member => by
      cases arguments with
      | nil => simp [keptArguments] at member
      | cons => simp at length
  | _ :: _, [], _, _, _, value, member => by simp [keptArguments] at member
  | parameter :: parameters, argument :: arguments, spined, length, selected, value, member => by
      have rest : ParametersSpines spines state parameters arguments :=
        fun other otherArgument zipped =>
          spined other otherArgument
            (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ zipped)
      have tail := ParametersSpines.keptSpines rest (by simpa using length)
        (fun other inParameters => selected other (List.mem_cons_of_mem _ inParameters))
      simp only [keptArguments] at member
      by_cases chosen : select parameter = true
      · rw [ite_eq_left chosen] at member
        rcases List.mem_cons.mp member with rfl | member
        · obtain ⟨indices, inSpines⟩ := selected parameter List.mem_cons_self chosen
          exact ⟨indices, spined parameter value
            (by rw [List.zip_cons_cons]; exact List.mem_cons_self) indices inSpines⟩
        · exact tail value member
      · rw [ite_eq_right chosen] at member
        exact tail value member

/-- `spinesCovered spines select parameters`: every parameter that `select` chooses is a local of
`spines`. -/
def spinesCovered (spines : List (FVarId × List Nat)) (select : Param .impure → Bool)
    (parameters : List (Param .impure)) : Bool :=
  parameters.all fun parameter =>
    !select parameter || spines.any fun entry => entry.1 == parameter.fvarId

/-- A passed `spinesCovered` check gives the premise of `ParametersSpines.keptSpines` on the
chosen parameters. -/
theorem spinesCovered_sound {spines : List (FVarId × List Nat)} {select : Param .impure → Bool}
    {parameters : List (Param .impure)} (checked : spinesCovered spines select parameters = true) :
    ∀ parameter ∈ parameters, select parameter = true →
      ∃ indices, (parameter.fvarId, indices) ∈ spines := by
  intro parameter member chosen
  have entry := List.all_eq_true.mp checked parameter member
  rw [chosen, Bool.not_true, Bool.false_or, List.any_eq_true] at entry
  obtain ⟨⟨x, indices⟩, inSpines, same⟩ := entry
  have equal : x = parameter.fvarId := eq_of_beq same
  subst equal
  exact ⟨indices, inSpines⟩

/-- **The entry of a call in a fresh frame.** Binding parameters with distinct names to arguments
with `ParametersSpines spines` in `state`, in the fresh frame `Source.Model.enter state`, gives
`LiveSpines spines` at the entry, at every list of owned and borrowed locals. -/
theorem LiveSpines.of_enter {primitives : CertiLean.Runtime.Primitives}
    {spines : List (FVarId × List Nat)} {owned borrowed : List FVarId}
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    {state entryState : CertiLean.Runtime.State}
    (nodup : (parameters.map fun parameter => parameter.fvarId.name).Nodup)
    (spined : ParametersSpines spines state parameters arguments)
    (bound : bindParams (CertiLean.Runtime.model primitives) parameters arguments
      (Source.Model.enter state) = some entryState) :
    LiveSpines spines owned borrowed entryState :=
  .of_localsSpines (LocalsSpines.of_bindParams (start := Source.Model.enter state) nodup
    (fun _ _ _ _ => rfl) spined rfl bound)

end CertiLean.CompCert.V318.Concrete.Runtime
