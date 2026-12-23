/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.Read
import CertiLean.Simulation.Concrete.Call.Callee
import CertiLean.Simulation.Concrete.Call.External
import CertiLean.Tactic.Header.Inline.Sample

/-!
# Claims from a body that does what a contract says

For many C functions the library states a contract and proves that a call with that contract
refines the source step of the extern. When the function is `static inline`, its body is known, and
the contract can be proved of the body instead of trusted. This module turns such a proof into the
claim of the body, with no new argument about the source step:

* `contractRuntime entries ghost`: the runtime whose external calls are those that the contracts
  `entries` allow. A call that refines the source step at this runtime is a call that the contract
  allows (`external_of_steps`).
* `Meets known objects program runtime ghost function entry`: whenever the contract `entry` allows a
  call on values of the parameter types with a defined result, the call of `function` on them
  returns the same value, in a memory that keeps the blocks of the memory of the contract. The
  arguments at the positions `objects` point to blocks with the property `known`.
* `clightCallRunAt_of_meets`: if a call with the contract refines a source step, then so does the
  call of a function that does what the contract says, at every runtime and with no premise about
  the contract. `refines_of_meets` states it as the claim of an extern.
* `refines_of_updates`: the claim of an extern from the memory that the body leaves and the value
  that it returns, for the functions that have no contract. `refines_of_reads` is the case of a body
  that only reads.

The contracts of functions that allocate do not fit: a body numbers its blocks after its own
variables.
-/

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The runtime whose external calls are the calls that the contracts `entries` allow. -/
def contractRuntime (entries : List Contract.Entry) (ghost : MpzGhost) : Runtime.Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall external arguments memory _ result final :=
    ∃ entry ∈ entries, external = entry.external ∧ entry.rule ghost arguments memory result final

/-- It includes the contracts. -/
theorem includesOf_contractRuntime (entries : List Contract.Entry) (ghost : MpzGhost) :
    ContractLayer.IncludesOf entries (contractRuntime entries ghost) ghost where
  call {_ _ _ _ _ _} call := by
    cases call with
    | entry member external_eq _ rule => exact ⟨_, member, external_eq, rule⟩

/-- The steps of a call of an external function up to a caller with nothing left to run are one
transition of the runtime, with the value and the memory that the caller gets. -/
theorem external_of_steps {program : CheckedProgram} {runtime : Runtime.Interface}
    {external : Clight.ExternalFunction} {argumentTypes : List Clight.CType}
    {resultType : Clight.CType} {convention : Clight.CallingConvention} {arguments : List Value}
    {memory final : Memory.State} {caller : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)} {temporary : Clight.Ident}
    {traces : List runtime.Trace} {v : Value}
    (steps : Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (.calling (.external external argumentTypes resultType convention) arguments
        (.call (some temporary) caller locals temps .stop) memory) traces
      (.executing caller .skip .stop locals (temps.set temporary v) final)) :
    ∃ trace, runtime.externalCall external arguments memory trace v final := by
  generalize target : State.executing caller .skip .stop locals (temps.set temporary v) final =
    last at steps
  cases steps with
  | refl => cases target
  | cons first rest =>
    cases first with
    | externalFunction called =>
      cases rest with
      | refl => cases target
      | cons second rest =>
        cases second with
        | returnState =>
          cases rest with
          | refl =>
            injection target with _ _ _ _ same memories
            subst memories
            have value := congrFun same temporary
            simp only [TempEnvironment.set, setOptionalTemp, ↓reduceIte] at value
            exact ⟨_, Option.some.inj value ▸ called⟩
          | cons third rest =>
            cases third with
            | skipCall _ _ =>
              cases rest with
              | refl => cases target
              | cons fourth _ => cases fourth

/-- **The function does what the contract says.** Whenever the contract `entry` allows a call on
`values` from `memory` that returns the defined value `v` in `after`, the call of `function` on them
returns `v` in a memory that keeps the blocks of `after`. The values are of the parameter types, and
those at the positions `objects` point to blocks with the property `known`. (A contract that returns
the word of a slot also allows an undefined one, on which C has no behavior; it represents no value
of the source.) -/
def Meets (known : Memory.State → Block → Prop) (objects : List Nat) (program : CheckedProgram)
    (runtime : Runtime.Interface) (ghost : MpzGhost) (function : Clight.Function)
    (entry : Contract.Entry) : Prop :=
  ∀ ⦃values : List Value⦄ ⦃memory after : Memory.State⦄ ⦃v : Value⦄,
    (∀ i ∈ objects, ∀ block offset, values[i]? = some (.pointer block offset) →
      known memory block) →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) values →
    v ≠ .undefined → entry.rule ghost values memory v after →
      ∃ final, after.PreservesExistingBlocks final ∧
        CallReturnsBack program runtime function values memory final v

/-- A function that updates the memory of the caller to `after` returns to it in a memory that keeps
the blocks of `after`. -/
theorem _root_.CertiLean.Runtime.Header.Inline.Updates.meets {program : CheckedProgram}
    {runtime : Runtime.Interface} {memory after : Memory.State} {function : Clight.Function}
    {arguments : List Value} {v : Value}
    (updates : Updates program runtime memory function arguments after v) :
    ∃ final, after.PreservesExistingBlocks final ∧
      CallReturnsBack program runtime function arguments memory final v :=
  have ⟨final, kept, _, run⟩ := updates.run memory (.refl memory)
  ⟨final, kept, run.back⟩

/-- Related lists of arguments have related values at the same positions. -/
theorem related_at {allocation : BlockAllocation} :
    ∀ {arguments : List CertiLean.Runtime.Value} {values : List Value},
      allocation.ArgumentsRelation arguments values → ∀ {i : Nat} {value : Value},
        values[i]? = some value →
          ∃ argument, arguments[i]? = some argument ∧ allocation.ValueRelation argument value
  | _, _, .nil, _, _, found => by simp at found
  | _, _, .cons head tail, 0, _, found => by
    cases found
    exact ⟨_, rfl, head⟩
  | _, _, .cons head tail, i + 1, _, found => related_at tail (i := i) (by simpa using found)

/-- The value of an array, a string or another object of the heap, first among the arguments. -/
theorem heap_argument {allocation : BlockAllocation} {a : CertiLean.Runtime.Address}
    {rest : List CertiLean.Runtime.Value} {values : List Value}
    (related : allocation.ArgumentsRelation (.heap a :: rest) values) :
    ∃ others, values = .pointer (allocation.embedding a) Offset.zero :: others ∧
      allocation.ArgumentsRelation rest others := by
  cases related with
  | cons first rest =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp first
    exact ⟨_, rfl, rest⟩

/-- The value of a scalar object, first among the arguments. -/
theorem tagged_argument {allocation : BlockAllocation} {n : Nat}
    {rest : List CertiLean.Runtime.Value} {values : List Value}
    (related : allocation.ArgumentsRelation (.tagged n :: rest) values) :
    ∃ others, values = .long (taggedWord n) :: others ∧
      allocation.ArgumentsRelation rest others := by
  cases related with
  | cons first rest =>
    obtain ⟨first, -⟩ := first
    cases first
    exact ⟨_, rfl, rest⟩

/-- **A call that refines with a contract refines with a body that does what the contract says.**
Let the call of the external function of the contract `entry`, at the runtime with the contracts
`entries` and nothing else, refine a source step (`contracted`), for an invariant `good` that every
step keeps that changes no block of the heap (`keeps`). Then so does the call of `function` at every
runtime, when it has the parameter types of the contract and does what the contract says (`meets`).
The blocks of the heap arguments at the positions `objects` have the property `known`. -/
theorem clightCallRunAt_of_meets {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {function : Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {entries : List Contract.Entry} {entry : Contract.Entry}
    (distinct : (entries.map Contract.Entry.external).Nodup) (member : entry ∈ entries)
    {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (contracted : FundefCallRunAt good program (contractRuntime entries ghost) ids
      (.external entry.external argumentTypes resultType convention) argumentTypes resultTyped
      arguments state finalState result)
    (keeps : KeepsPreserveTarget good)
    (types : function.parameters.map Prod.snd = argumentTypes)
    {known : Memory.State → Block → Prop} {objects : List Nat}
    (live : ∀ {reserved allocation memory},
      AllocationStateRelation ids reserved allocation state memory →
        good allocation state memory → ∀ i ∈ objects, ∀ a, arguments[i]? = some (.heap a) →
          known memory (allocation.embedding a))
    (meets : Meets known objects program runtime ghost function entry) :
    ClightCallRunAt good program runtime ids function resultTyped arguments state finalState
      result := by
  subst types
  intro reserved allocation memory values caller locals temps continuation temporary relation holds
    valid related casted
  obtain ⟨v, after, reached, traces, steps, extension, frame, finalRelation, finalHolds,
    valueRelated, typed⟩ := contracted reserved allocation memory values caller
      (emptyLocalEnvironment _) (fun _ => none) .stop temporary relation holds valid related
      casted.transfer
  obtain ⟨_, found, foundMember, same, rule⟩ := external_of_steps steps
  obtain rfl : entry = found := eq_of_mem_of_map_nodup distinct member foundMember same
  obtain ⟨final, preserved, run⟩ := meets (fun i inside block offset pointer => by
    obtain ⟨argument, at_i, relates⟩ := related_at related pointer
    cases argument with
    | heap a =>
      obtain ⟨-, same⟩ := EmbeddedValueRelation.heap_iff.mp relates
      cases same
      exact live relation holds i inside a at_i
    | _ => exact nomatch relates.representation) casted
    (fun undefined => by subst undefined; exact nomatch valueRelated.representation) rule
  obtain ⟨traces, steps⟩ := run caller temporary locals temps continuation
  obtain ⟨later, laterExtension, _, laterRelation⟩ := finalRelation.preserveTarget preserved
  have keptReserved : after.PreservesReservedBlocks reserved final :=
    preserved.preservesReservedBlocks fun block inside => frame.validBlock (valid block inside)
  exact ⟨v, final, later, traces, steps, extension.trans laterExtension,
    frame.trans keptReserved, laterRelation,
    keeps finalRelation laterExtension preserved finalHolds,
    .transport laterExtension valueRelated, typed⟩

/-- **The claim of an extern whose C function does what its contract says.** The source step refines
the call with the contract `entry` (`contracted`), which is one of `entries`, whose functions have
distinct names (`distinct`), and the body does what the contract says in every program with the code
(`meets`). The other premises are those of `clightCallRunAt_of_meets` and the fields of
`Refines`. -/
theorem refines_of_meets {step : Step} {code : Code}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {entries : List Contract.Entry} {entry : Contract.Entry}
    (distinct : (entries.map Contract.Entry.external).Nodup) (member : entry ∈ entries)
    (keeps : KeepsPreserveTarget good) {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    (contracted : ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
      {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost},
      ContractLayer.IncludesOf entries runtime ghost →
        ∀ {arguments state finalState result}, step arguments state finalState result →
          FundefCallRunAt good program runtime ids
            (.external entry.external (code.function.parameters.map Prod.snd) resultType convention)
            (code.function.parameters.map Prod.snd) (fun _ => True)
            (presentBy code.dropped arguments) state finalState result)
    {known : Memory.State → Block → Prop} (objects : List Nat)
    (live : ∀ {arguments state finalState result}, step arguments state finalState result →
      ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved allocation memory},
        AllocationStateRelation ids reserved allocation state memory →
          good allocation state memory → ∀ i ∈ objects, ∀ a,
            (presentBy code.dropped arguments)[i]? = some (.heap a) →
              known memory (allocation.embedding a))
    (meets : ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
      {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}, code.In program →
        DataRuntimeIncludes runtime program ids →
          ContractLayer.IncludesOf code.contracts runtime ghost →
            Meets known objects program runtime ghost code.function entry)
    (foreign : ∀ contract ∈ code.contracts, contract.spec.name ≠ code.symbol)
    (covered : Covers step (fun _ _ => good) code) :
    Refines step (fun _ _ => good) code where
  run _ within _ _ ghost _ _ data contracts _ _ _ _ taken :=
    clightCallRunAt_of_meets distinct member
      (contracted (includesOf_contractRuntime entries ghost) taken) keeps rfl (live taken)
      (meets within data contracts)
  foreign := foreign
  covered := covered

/-- **The claim of an extern whose C function updates the memory of the caller.** From every memory
that represents the state before a source step, on values of the parameter types that represent the
arguments, the body returns a value that represents the result, in a memory that represents the
state after the step and in which the reserved blocks, which hold no object, are the same
(`updates`). -/
theorem refines_of_updates {step : Step} {code : Code}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget good)
    (updates : ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
      {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}, code.In program →
        DataRuntimeIncludes runtime program ids →
          ContractLayer.IncludesOf code.contracts runtime ghost →
            ∀ {arguments state finalState result}, step arguments state finalState result →
              ∀ {reserved allocation memory values},
                AllocationStateRelation ids reserved allocation state memory →
                  good allocation state memory →
                    allocation.ArgumentsRelation (presentBy code.dropped arguments) values →
                      ArgumentsCasted program runtime memory
                          (code.function.parameters.map Prod.snd) values →
                        ∃ after v, Updates program runtime memory code.function values after v ∧
                          (∀ block, reserved block → memory.AgreesAt after block) ∧
                            AllocationStateRelation ids reserved allocation finalState after ∧
                              good allocation finalState after ∧
                                allocation.ValueRelation result v)
    (foreign : ∀ contract ∈ code.contracts, contract.spec.name ≠ code.symbol)
    (covered : Covers step (fun _ _ => good) code) :
    Refines step (fun _ _ => good) code where
  run _ within _ _ _ _ _ data contracts _ _ _ _ taken := by
    intro reserved allocation memory values caller locals temps continuation temporary relation
      holds valid related casted
    obtain ⟨after, v, updates, kept, finalRelation, finalHolds, valueRelated⟩ :=
      updates within data contracts taken relation holds related casted
    obtain ⟨final, preserved, run⟩ := updates.meets
    obtain ⟨traces, steps⟩ := run caller temporary locals temps continuation
    obtain ⟨later, extension, _, laterRelation⟩ := finalRelation.preserveTarget preserved
    have frame : memory.PreservesReservedBlocks reserved after :=
      ⟨by rw [updates.frontier]; exact Nat.le_refl _, kept⟩
    exact ⟨_, final, later, traces, steps, extension,
      frame.trans (preserved.preservesReservedBlocks fun block inside =>
        frame.validBlock (valid block inside)), laterRelation,
      keeps finalRelation extension preserved finalHolds, .transport extension valueRelated,
      trivial⟩
  foreign := foreign
  covered := covered

/-- **The claim of an extern whose C function only reads.** From every memory that represents the
state before a source step, on values that represent the arguments, the body returns a value that
represents the result (`reads`), and the step keeps the state (`same`). -/
theorem refines_of_reads {step : Step} {code : Code}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget good)
    (same : ∀ {arguments state finalState result}, step arguments state finalState result →
      finalState = state)
    (reads : ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
      {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}, code.In program →
        DataRuntimeIncludes runtime program ids →
          ContractLayer.IncludesOf code.contracts runtime ghost →
            ∀ {arguments state finalState result}, step arguments state finalState result →
              ∀ {reserved allocation memory values},
                AllocationStateRelation ids reserved allocation state memory →
                  good allocation state memory →
                    allocation.ArgumentsRelation (presentBy code.dropped arguments) values →
                      ∃ v, Reads program runtime memory code.function values v ∧
                        allocation.ValueRelation result v)
    (foreign : ∀ contract ∈ code.contracts, contract.spec.name ≠ code.symbol)
    (covered : Covers step (fun _ _ => good) code) :
    Refines step (fun _ _ => good) code :=
  refines_of_updates keeps (fun within data contracts _ _ _ _ taken _ _ _ _ relation holds
    related _ => by
      obtain rfl := same taken
      obtain ⟨v, returns, valueRelated⟩ := reads within data contracts taken relation holds related
      exact ⟨_, v, returns, fun _ _ => .refl _ _, relation, holds, valueRelated⟩)
    foreign covered

/-- No condition between the source heap and the memory: the tie of a function that reads no object
and has no number as an argument. -/
def Untied : Tie := fun _ _ _ _ _ => True

/-- Every memory satisfies it. -/
theorem untied_keeps : KeepsPreserveTarget fun _ _ _ => True := fun _ _ _ _ => trivial

/-- It holds in the sample. -/
theorem Sample.untied : Untied ghost allocation allocation state memory := trivial

end CertiLean.Tactic.Header.Inline
