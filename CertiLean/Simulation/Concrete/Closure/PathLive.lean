/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.ReleaseFootprint
public import CertiLean.Simulation.Concrete.Closure.Paths
public import CertiLean.Simulation.Concrete.Closure.SpineEntry

/-! # Field paths of live locals through ownership changes -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.Runtime
open Lean.Compiler.LCNF

/-- Track recursive fields at live locals. -/
def LivePaths (wide : Bool) (spines : List (FVarId × List Nat)) (owned borrowed : List FVarId)
    (source : CertiLean.Runtime.State) : Prop :=
  ∀ x indices, (x, indices) ∈ spines → x ∈ owned ∨ x ∈ borrowed →
    ∀ value, source.read x = some value → PathValue wide indices source value
/-- The fields to track at an entry or restart. -/
def ParameterPaths (wide : Bool) (spines : List (FVarId × List Nat)) (state : CertiLean.Runtime.State)
    (parameters : List (Param .impure)) (arguments : List CertiLean.Runtime.Value) : Prop :=
  ∀ parameter argument, (parameter, argument) ∈ parameters.zip arguments →
    ∀ indices, (parameter.fvarId, indices) ∈ spines → PathValue wide indices state argument

variable {wide : Bool}

/-- `LivePaths` holds at fewer live locals. -/
theorem LivePaths.mono {spines : List (FVarId × List Nat)}
    {owned borrowed owned' borrowed' : List FVarId} {source : CertiLean.Runtime.State}
    (live : ∀ x, x ∈ owned' ∨ x ∈ borrowed' → x ∈ owned ∨ x ∈ borrowed)
    (holds : LivePaths wide spines owned borrowed source) :
    LivePaths wide spines owned' borrowed' source :=
  fun x indices member isLive => holds x indices member (live x isLive)

/-- `LivePaths` holds at every state with the same heap and the same values of the locals. -/
theorem LivePaths.of_reads {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {state later : CertiLean.Runtime.State}
    (heap_eq : later.heap = state.heap) (same : ∀ x, later.read x = state.read x)
    (holds : LivePaths wide spines owned borrowed state) : LivePaths wide spines owned borrowed later :=
  fun x indices member live value read =>
    (holds x indices member live value ((same x).symm.trans read)).of_heap_eq heap_eq

/-- The write of a local whose name is none of those of `spines` keeps `LivePaths`. -/
theorem LivePaths.write {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {state : CertiLean.Runtime.State} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (outside : ∀ x indices, (x, indices) ∈ spines → x.name ≠ fvarId.name)
    (holds : LivePaths wide spines owned borrowed state) :
    LivePaths wide spines owned borrowed (state.write fvarId value) := by
  intro x indices member live written read
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x indices member)] at read
  exact (holds x indices member live written read).of_heap_eq (by rfl)

/-- **The projection of a recursive field.** The write of the object field that a projection reads
at `index` from the value of a live local `objectId`, to a new borrowed local `fvarId` that has in
`spines` only lists of positions that `objectId` also has there and that contain `index`
(`passes`), keeps `LivePaths`. -/
theorem LivePaths.projection {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {index : Nat} {objectId fvarId : FVarId}
    {state later : CertiLean.Runtime.State} {value result : CertiLean.Runtime.Value}
    (holds : LivePaths wide spines owned borrowed state)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed) (read : state.read objectId = some value)
    (projection : CertiLean.Runtime.ObjectProjection index value state later result)
    (passes :
      ∀ indices, (fvarId, indices) ∈ spines → (objectId, indices) ∈ spines ∧ index ∈ indices) :
    LivePaths wide spines owned (fvarId :: borrowed) (later.write fvarId result) := by
  have spine : ∀ indices, (fvarId, indices) ∈ spines → PathValue wide indices state result :=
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

/-- A nonpersistent increment of a live local keeps `LivePaths` at the new owned copies. -/
theorem LivePaths.increment {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {count : Nat} {check : Bool} {state later : CertiLean.Runtime.State}
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (holds : LivePaths wide spines owned borrowed state) :
    LivePaths wide spines (List.replicate count objectId ++ owned) borrowed later := by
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

/-- A release preserves payloads reachable from the remaining owned locals. -/
theorem _root_.CertiLean.Runtime.OwnedLocalsReady.keepsRest {closures : Bool}
    {owned borrowed : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {rest : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later) :
    ∀ a o, Reaches state ((owned.erase objectId).filterMap state.read) a → state.heap a = some o →
      ∃ p, later.heap a = some p ∧ p.payload = o.payload := by
  have head := ready.perm (List.perm_cons_erase member)
  have whole : ReleaseReady state ([value] ++ (owned.erase objectId).filterMap state.read) closures := by
    simpa [LocalsReady, read] using head.1
  intro a obj path lookup
  obtain ⟨⟨_, found⟩, _⟩ := (whole.release_rest ready.2.1 release).2 a path
  obtain ⟨_, earlier, payload, _⟩ := release.shapesOf _ _ found
  cases Option.some.inj (earlier.symm.trans lookup)
  exact ⟨_, found, payload⟩

/-- **The release of an owned local.** A synchronous release of the value of an owned local
`objectId` of `OwnedLocalsReady` locals keeps `LivePaths` at the other owned locals. -/
theorem LivePaths.release {spines : List (FVarId × List Nat)} {closures : Bool}
    {owned borrowed : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {rest : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later)
    (holds : LivePaths wide spines owned borrowed state) :
    LivePaths wide spines (owned.erase objectId) [] later := by
  intro x indices inSpines live tag laterRead
  have other : x ∈ owned.erase objectId := by
    rcases live with inOwned | inBorrowed
    · exact inOwned
    · nomatch inBorrowed
  have otherRead := (release.preserves_read x).symm.trans laterRead

  refine (holds x indices inSpines (.inl (List.mem_of_mem_erase other)) tag otherRead).of_reached
    ready.2.2.1 (ready.keepsRest member read release) ?_
  intro a eq
  subst tag
  exact .root (List.mem_filterMap.mpr ⟨_, other, otherRead⟩)

/-- **A closure application.** Under `ApplicationsKeepFrameShapes`, an application of the owned
closure `closure` to the values of the consumed owned locals `consumed` and erased values, which
keeps the values of the locals, followed by the write of its result to `resultId`, named like no
local of `spines` (`fresh`), keeps `LivePaths` at the owned locals `resultId :: rest`. -/
theorem LivePaths.applyClosure_erased {spines : List (FVarId × List Nat)}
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
    (holds : LivePaths wide spines owned borrowed state) :
    LivePaths wide spines (resultId :: rest) [] (finalState.write resultId result) := by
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
  have args := ready.erasedFrame perm read reads erased
  refine (holds x indices inSpines (.inl inOwned) tag written).of_reached
    ready.2.2.1 (keeps apply _ args) ?_
  intro a eq
  subst tag
  exact .root (List.mem_filterMap.mpr ⟨_, other, written⟩)

/-- **The arguments of a call.** When every argument paired with a parameter that has positions
`indices` in `spines'` is a live local with `indices` in `spines` (`passed`), the values of the
arguments, in a state with `LivePaths wide spines owned borrowed`, have `ParameterPaths wide spines'`. -/
theorem ParameterPaths.of_livePaths {primitives : CertiLean.Runtime.Primitives}
    {spines spines' : List (FVarId × List Nat)} {owned borrowed : List FVarId}
    {state : CertiLean.Runtime.State} {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)} {values : List CertiLean.Runtime.Value}
    (holds : LivePaths wide spines owned borrowed state)
    (evaluated : EvalArgs (CertiLean.Runtime.model primitives) state arguments values)
    (passed : ∀ parameter argument, (parameter, argument) ∈ parameters.zip arguments →
      ∀ indices, (parameter.fvarId, indices) ∈ spines' →
        ∃ x, argument = .fvar x ∧ (x, indices) ∈ spines ∧ (x ∈ owned ∨ x ∈ borrowed)) :
    ParameterPaths wide spines' state parameters values := by
  intro parameter value zipped indices member
  obtain ⟨argument, argumentZipped, evaluation⟩ := evaluated.exists_arg_of_mem_zip zipped
  obtain ⟨x, rfl, inSpines, live⟩ := passed parameter argument argumentZipped indices member
  exact holds x indices inSpines live value evaluation.fvar_read

/-- **The entry of a call in a fresh frame.** Binding parameters with distinct names to arguments
with `ParameterPaths wide spines` in `state`, in the fresh frame `Source.Model.enter state`, gives
`LivePaths wide spines` at the entry, at every list of owned and borrowed locals. -/
theorem LivePaths.of_enter {primitives : CertiLean.Runtime.Primitives}
    {spines : List (FVarId × List Nat)} {owned borrowed : List FVarId}
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    {state entryState : CertiLean.Runtime.State}
    (nodup : (parameters.map fun parameter => parameter.fvarId.name).Nodup)
    (spined : ParameterPaths wide spines state parameters arguments)
    (bound : bindParams (CertiLean.Runtime.model primitives) parameters arguments
      (Source.Model.enter state) = some entryState) :
    LivePaths wide spines owned borrowed entryState := by
  intro x indices member _ value read
  let start := Source.Model.enter state
  by_cases named : ∃ parameter ∈ parameters, parameter.fvarId.name = x.name
  · obtain ⟨parameter, inParameters, same⟩ := named
    obtain rfl : parameter.fvarId = x := congrArg FVarId.mk same
    obtain ⟨argument, zipped⟩ :=
      exists_mem_zip_of_length_eq (bindParams_length_eq_of_some bound) inParameters
    rw [bindParams_read_of_mem_zip nodup bound zipped] at read
    rw [← Option.some.inj read]
    exact (spined parameter argument zipped indices member).of_heap_eq
      ((CertiLean.Runtime.State.heap_next_of_bindParams bound).1.trans (show start.heap = state.heap from rfl))
  · have distinct : ∀ parameter ∈ parameters, parameter.fvarId.name ≠ x.name :=
      fun parameter inParameters same => named ⟨parameter, inParameters, same⟩
    rw [bindParams_read_of_forall_ne bound distinct, show start.read x = none from rfl] at read
    cases read

/-- Allocating a fresh block does not change any earlier path. -/
theorem LivePaths.of_heap {wide : Bool} {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {state later : CertiLean.Runtime.State}
    (kept : ∀ a o, state.heap a = some o → later.heap a = some o)
    (same : ∀ x, later.read x = state.read x)
    (holds : LivePaths wide spines owned borrowed state) : LivePaths wide spines owned borrowed later :=
  fun x indices member live value read =>
    (holds x indices member live value ((same x).symm.trans read)).of_payloads
      (fun a o h => ⟨o, kept a o h, rfl⟩)

end CertiLean.CompCert.V318.Concrete.Runtime
