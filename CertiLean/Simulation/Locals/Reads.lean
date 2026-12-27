/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Ready

/-!
# Prepared reads of LCNF arguments and of the variables of a scope

The target-side read of a variable differs between the simulation layers (a read over a fixed jump
refinement, or one over the current allocation world), but the bookkeeping around it does not.
This module states that bookkeeping once, for every read family `read : FVarId → Value → Type`:

* `ArgRead read value argument` is the read prepared for one LCNF argument with source value
  `value`: nothing for an erased argument, `read argumentId value` for `.fvar argumentId`.
* `ArgReads read arguments values` gives one `ArgRead` per argument of two aligned lists, and
  `ArgReads.map` changes every read by one function that may use that the variable is an argument.
* `ArgReads.nonempty` (and the chosen `ArgReads.ofEval`): a real evaluation of the arguments
  (`EvalArgs`) yields the aligned reads, given a read of every variable argument that the state
  reads.
* `ScopedReads scope lookup read state` gives a read of every variable of `scope` that `lookup`
  reads in `state`; `ScopedReads.reindex` moves it to a scope with fewer variables
  and `ScopedReads.argReads` gives the aligned reads of an evaluated argument list whose variables
  are in the scope.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF

variable {Value : Type}

/-- The read prepared for one LCNF argument with source value `value`: nothing (`Unit`) for an
erased argument and `read argumentId value` for a variable argument `.fvar argumentId`. -/
def ArgRead (read : FVarId → Value → Type) (value : Value) : Arg .impure → Type
  | .erased => Unit
  | .fvar argumentId => read argumentId value

/-- The reads prepared for two structurally aligned LCNF argument and value lists: one `ArgRead`
per argument, and no reads (`Empty`) for lists of different lengths. -/
def ArgReads (read : FVarId → Value → Type) : List (Arg .impure) → List Value → Type
  | [], [] => Unit
  | argument :: arguments, value :: values =>
      ArgRead read value argument × ArgReads read arguments values
  | _, _ => Empty

namespace ArgReads

/-- The read of a variable head argument. -/
def fvarHead {read : FVarId → Value → Type} {argumentId : FVarId}
    {arguments : List (Arg .impure)} {value : Value} {values : List Value}
    (reads : ArgReads read (.fvar argumentId :: arguments) (value :: values)) :
    read argumentId value :=
  reads.1

/-- The reads of the arguments after the head. -/
def tail {read : FVarId → Value → Type} {argument : Arg .impure}
    {arguments : List (Arg .impure)} {value : Value} {values : List Value}
    (reads : ArgReads read (argument :: arguments) (value :: values)) :
    ArgReads read arguments values :=
  reads.2

/-- Change every read by `change`, which may use that the variable is one of the arguments. -/
noncomputable def map {read read' : FVarId → Value → Type} {arguments : List (Arg .impure)}
    {values : List Value} (reads : ArgReads read arguments values)
    (change :
      ∀ {fvarId : FVarId} {value : Value},
        Arg.fvar fvarId ∈ arguments → read fvarId value → read' fvarId value) :
    ArgReads read' arguments values := by
  induction arguments generalizing values with
  | nil =>
      cases values with
      | nil => exact ()
      | cons => exact nomatch reads
  | cons argument arguments induction =>
      cases values with
      | nil => exact nomatch reads
      | cons value values =>
          refine (?_, induction reads.2 fun member read => change (.tail _ member) read)
          cases argument with
          | erased => exact ()
          | fvar argumentId => exact change (.head _) reads.1
          | type _ impossible => cases impossible

/-- A real evaluation of `arguments` to `values` gives the aligned reads, given a read of every
variable argument that the state reads. -/
theorem nonempty {rt : RuntimeModel} {state : rt.State} {read : FVarId → rt.Value → Type}
    {arguments : List (Arg .impure)} {values : List rt.Value}
    (evaluation : EvalArgs rt state arguments values)
    (capture :
      ∀ {fvarId : FVarId} {value : rt.Value},
        Arg.fvar fvarId ∈ arguments → rt.read state fvarId = some value → read fvarId value) :
    Nonempty (ArgReads read arguments values) := by
  induction evaluation with
  | nil => exact ⟨()⟩
  | cons head _ induction =>
      rcases induction (fun member sourceRead => capture (.tail _ member) sourceRead) with
        ⟨tailReads⟩
      cases head with
      | erased => exact ⟨((), tailReads)⟩
      | fvar sourceRead => exact ⟨(capture (.head _) sourceRead, tailReads)⟩

/-- The reads chosen for a real evaluation of the arguments (`nonempty`). -/
noncomputable def ofEval {rt : RuntimeModel} {state : rt.State} {read : FVarId → rt.Value → Type}
    {arguments : List (Arg .impure)} {values : List rt.Value}
    (evaluation : EvalArgs rt state arguments values)
    (capture :
      ∀ {fvarId : FVarId} {value : rt.Value},
        Arg.fvar fvarId ∈ arguments → rt.read state fvarId = some value → read fvarId value) :
    ArgReads read arguments values :=
  Classical.choice (nonempty evaluation capture)

end ArgReads

/-- A read of every variable of `scope` that `lookup` reads in `state`. -/
structure ScopedReads {State : Type} (scope : Scope) (lookup : State → FVarId → Option Value)
    (read : FVarId → Value → Type) (state : State) : Type where
  capture :
    ∀ {fvarId : FVarId} {value : Value},
      scope.variables fvarId → lookup state fvarId = some value → read fvarId value

namespace ScopedReads

variable {State : Type} {lookup : State → FVarId → Option Value} {state : State}

/-- The reads of a scope, for a scope whose variables are variables of the first. -/
def reindex {source target : Scope} {read : FVarId → Value → Type}
    (variables : ∀ fvarId, target.variables fvarId → source.variables fvarId)
    (reads : ScopedReads source lookup read state) : ScopedReads target lookup read state where
  capture inScope sourceRead := reads.capture (variables _ inScope) sourceRead

end ScopedReads

/-- The aligned reads of a real evaluation of arguments whose variables are in the scope. -/
noncomputable def ScopedReads.argReads {rt : RuntimeModel} {scope : Scope}
    {read : FVarId → rt.Value → Type} {state : rt.State} {arguments : List (Arg .impure)}
    {values : List rt.Value} (evaluation : EvalArgs rt state arguments values)
    (argumentsReady : Every (ArgReady scope) arguments)
    (reads : ScopedReads scope rt.read read state) : ArgReads read arguments values :=
  ArgReads.ofEval evaluation fun member sourceRead =>
    reads.capture (argumentsReady.of_mem member) sourceRead

end CertiLean.EmitC.Simulation
