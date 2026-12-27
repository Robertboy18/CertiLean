/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Concrete.Jump.Framed

/-!
# The call of a generated function whose body declares join points

`JoinedCallee.returning_keptAt` is the call of a callee whose body may declare join points,
returning to `stop` from one caller world, from a located recursive simulation of its body
anchored at the parameters and body of the callee, at the roots that extend that world and the
caller's memory, whose result relation keeps a part `kept` of the caller's blocks, under entry
premises that hold at the callee's entry (none by default). It is the instance at `ResultRelation`
of `JoinedCallee.returning_keptWith`, the same call at every result relation whose related Clight
states return to `stop` with a final fact `final` of the final world and memory.
`JoinedCallee.returning_of_framedOnAt` is its form at `kept := reserved`, from a framed simulation
(`FramedLocatedRecursiveOn`), and `JoinedCallee.returning_of_framedOn` is that form at every
caller world, from a simulation at every root. It enters the callee with lexical entries anchored
there (`JoinedCallee.locatedRootAt`), takes the body certificate of the located root under the
lowered join points (`LocatedRoot.body_of_locatedJoins`) and its internal execution
(`BodyCertificate.internalExecution`), and leaves the callee's frame
(`AllocationStateRelation.leave`).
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
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
**The call of a callee whose body declares join points, with continuation `stop`, from one caller
world, at every result relation.**

`JoinedCallee.returning_keptAt` with the result relation `resultRelation` in place of
`ResultRelation` (the simulation `recursive` at the entry locals that the entry of
`callee.lowered.function` allocates): when every Clight state that
`resultRelation entryLocals rootAllocation` relates to `.returned result bodyState` is a return to
`stop` in a final world extending `rootAllocation` in which `AllocationStateRelation` relates
`bodyState` to the final memory at the blocks of `entryLocals`, `final` holds of the final world and
memory, and the returned value is related to `result` (`returned`), the call returns as in
`returning_keptAt` and `final` holds of its final world and memory. The body simulation is needed
only at the Clight tails that are empty when the body emits no join point (the tail of the lowered
join points of the body is then empty, `EmittedCodeLowering.clightJoins_eq_nil`).
-/
theorem JoinedCallee.returning_keptWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Option (Runtime.State → Prop)}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value} {reserved kept : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {argumentValues : List Value}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {final : BlockAllocation → Memory.State → Prop}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          (Direct.emitJoinPoints callee.directContext callee.code = .ok [] → clightTail = []) →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) invariant
            program runtime primitives projectionIds callee.directContext callee.lowered .stop
            .stop entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨kept, memory, callee.declaration.type⟩)
              (resultRelation entryLocals rootAllocation))
            callee.code clightTail
            (some ⟨callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid,
              callee.code⟩)
            (entryPremises := premises))
    (returned :
      ∀ entryLocals rootAllocation target,
        resultRelation entryLocals rootAllocation (.returned result bodyState) target →
          ∃ resultValue finalMemory finalAllocation,
            target = .returning resultValue .stop finalMemory ∧
              rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock entryLocals) finalAllocation
                bodyState finalMemory ∧
              final finalAllocation finalMemory ∧
              finalAllocation.ValueRelation result resultValue)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : InvariantHolds invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues)
    (entryReady :
      ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory →
          ∀ premise ∈ premises, premise entryAllocation entryState entryMemory := by
      intro _ _ _ _ _ member; cases member) :
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks kept finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        final finalAllocation finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.locatedRootAt .stop bound relation related casted
  have eliminate :
      ∀ {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)} {body : Prop},
        withEntryPremises premises entryAllocation entryState entryMemory body →
          (∀ premise ∈ premises, premise entryAllocation entryState entryMemory) → body := by
    intro premises
    induction premises with
    | nil => exact fun holds _ => holds
    | cons first rest restEliminate =>
        exact fun holds held =>
          restEliminate (holds (held first (List.mem_cons.mpr (.inl rfl)))) fun premise member =>
            held premise (List.mem_cons.mpr (.inr member))
  obtain ⟨certificate⟩ :=
    root.body_of_locatedJoins fun located => by
      have entered :=
        eliminate
          (recursive entryLocals ⟨allocator program runtime, _, _, entryTemps, entryMemory, entry⟩
            entryAllocation entryExtension _ root.singleton.lowering.clightJoins_eq_nil
            reservedValid
            (relation.avoidsReserved_of_extends reservedValid entryExtension)
            (by
              rw [relation.targetNext_eq]
              exact BlockEmbedding.Extends.targetBound entryExtension)
            (fun lookup isReserved =>
              Nat.lt_irrefl _
                (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩)))
            located)
          (entryReady entryAllocation entryMemory entryExtension preservation) typed
      rcases invariant with _ | invariant
      · exact entered (BlockAllocation.Extends.refl _)
          (preservation.preservesReservedBlocks reservedValid) execution
      · exact entered entryFact (BlockAllocation.Extends.refl _)
          (preservation.preservesReservedBlocks reservedValid) execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  obtain ⟨resultRelated, frame, resultTyped⟩ := certificate.resultRelated
  revert steps resultRelated frame
  generalize certificate.recursive.simulation.targetState = target
  intro steps resultRelated frame
  obtain ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation, holds,
      valueRelated⟩ := returned _ _ _ resultRelated
  have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
  exact
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, callerExtension,
      frame _ _ _ rfl,
      AllocationStateRelation.leave
        { finalRelation with
          avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension }
        state,
      holds, valueRelated, resultTyped _ _ rfl⟩

/--
**The call of a callee whose body declares join points, with continuation `stop`, from one caller
world, from a simulation of its body whose result keeps a part `kept` of the caller's blocks.**

Let `callee` be a callee whose body `callee.code` has, for every entry locals allocated by the entry
of `callee.lowered.function` (`FunctionEntry1LocalAllocation`), root world that extends the caller
world `allocation` and Clight tail, a located recursive simulation (`LocatedRecursiveWith`) under
`stop` at the root frame `⟨reserved, memory, _⟩` of the caller's blocks and memory, on the source
states that satisfy `invariant` (`InvariantHolds`), with lexical entries anchored at the parameters
and body of the callee and the entry premises `premises` (none by default), of the source run to
`.returned result bodyState`, with the result relation at the root frame `⟨kept, memory, _⟩` of a
set `kept` of blocks. Under the premises of `JoinedCallee.returning_of_framedOnAt`, when every
member of `premises` holds at the entry state for every world extending `allocation` and every
memory preserving the blocks of `memory` (`entryReady`, nothing to show at the empty list), the call
of `callee.lowered.function` with continuation `stop` steps to a return to `stop` in a memory that
keeps the `kept` blocks of `memory`, in a world extending `allocation` in which
`AllocationStateRelation` relates `Source.Model.leave state bodyState` to the final memory at
`reserved`, with the returned value related to `result`, and `result` has the generated type
`callee.declaration.type`. At `kept := reserved` it is `JoinedCallee.returning_of_framedOnAt`; a
body whose once reads write the slot and the cell of a cold cell keeps the caller's blocks outside
them. It is `JoinedCallee.returning_keptWith` at `ResultRelation` with the final fact `True`.
-/
theorem JoinedCallee.returning_keptAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Option (Runtime.State → Prop)}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value} {reserved kept : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {argumentValues : List Value}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) invariant
            program runtime primitives projectionIds callee.directContext callee.lowered .stop
            .stop entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨kept, memory, callee.declaration.type⟩)
              (ResultRelation program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code clightTail
            (some ⟨callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid,
              callee.code⟩)
            (entryPremises := premises))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : InvariantHolds invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues)
    (entryReady :
      ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory →
          ∀ premise ∈ premises, premise entryAllocation entryState entryMemory := by
      intro _ _ _ _ _ member; cases member) :
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks kept finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      -, valueRelated, resultTyped⟩ :=
    callee.returning_keptWith (final := fun _ _ => True)
      (fun entryLocals entry rootAllocation extension clightTail _ =>
        recursive entryLocals entry rootAllocation extension clightTail)
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, finalAllocation, extension, finalRelation, valueRelated⟩ := resultRelated
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation, trivial,
                valueRelated⟩
        | _ => cases resultRelated)
      bound typed entryFact execution relation reservedValid related casted entryReady
  exact
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      valueRelated, resultTyped⟩

/--
**The call of a callee whose body declares join points, with continuation `stop`, from one caller
world, from a framed simulation of its body at the roots that extend that world.**

Let `callee` be a callee whose body `callee.code` has, for every entry locals allocated by the entry
of `callee.lowered.function` (`FunctionEntry1LocalAllocation`), root world that extends the caller
world `allocation` and Clight tail, at the `reserved` blocks and the caller's memory `memory`, a
framed simulation under `stop` on the source states that satisfy `invariant`, with lexical entries
anchored at the parameters and body of the callee, of the source run to
`.returned result bodyState`. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `invariant`, and the body runs from it to `result` in `bodyState`, then with
`AllocationStateRelation` between `state` and `memory` in `allocation`, every `reserved` block valid
in `memory` and argument values related to `arguments` in `allocation` and fixed by the cast to the
parameter types of `callee.lowered.function`, the call of `callee.lowered.function` with
continuation `stop` steps to a return to `stop` in a memory that keeps the `reserved` blocks of
`memory`, in a world extending `allocation` in which `AllocationStateRelation` relates
`Source.Model.leave state bodyState` to the final memory, with the returned value related to
`result`, and `result` has the generated type `callee.declaration.type`: `returning_keptAt` at
`kept := reserved`.
-/
theorem JoinedCallee.returning_of_framedOnAt
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {argumentValues : List Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            memory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            callee.code clightTail
            (some ⟨callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid,
              callee.code⟩))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type :=
  callee.returning_keptAt (invariant := some invariant) recursive bound typed entryFact execution
    relation reservedValid related casted

/--
**The call of a callee whose body declares join points, with continuation `stop`, from a framed
simulation of its body.** `JoinedCallee.returning_of_framedOnAt` at every caller world, from a
framed simulation at every root: for every `reserved` blocks, caller world `allocation` and
memory `memory` with `AllocationStateRelation` between `state` and `memory` in `allocation`,
every `reserved` block valid in `memory` and argument values related to `arguments` and fixed by
the cast to the parameter types of `callee.lowered.function`, the call returns to `stop` as
there.
-/
theorem JoinedCallee.returning_of_framedOn
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
          (clightTail : List Clight.Statement),
        FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
          rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
          callee.code clightTail
          (some ⟨callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid,
            callee.code⟩))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value),
      AllocationStateRelation projectionIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation
        (nonvoidEntries callee.declaration.params.toList arguments) argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type :=
  fun reserved _ memory _ =>
    callee.returning_of_framedOnAt
      (fun entryLocals allocated rootAllocation _ =>
        recursive entryLocals allocated rootAllocation reserved memory)
      bound typed entryFact execution

end CertiLean.CompCert.V318.Concrete.Runtime
