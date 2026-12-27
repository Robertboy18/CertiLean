/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Reached

/-!
# The counted claims at reached memories, from the initial memory

`CountedReachedRuns` states a run from every memory reached from the initial memory of the program
by emitted closure placements and constructor objects (`ClosureEntryReached`). The initial memory
of a program with an initial world of no statics is reached (`ClosureEntryReached.initial`), so
every such family gives the run from that memory, with the reached fact proved and no premise on
the memory of the caller:

* `CountedReachedInitialRuns`: the program has an initial memory with a world of no statics, and
  every typed terminating source run of the body from the source state of that world, whose
  arguments and that state meet the premise of the family, gives the Clight call from that memory;
* `CountedReachedRuns.initialRuns`: every `CountedReachedRuns` gives `CountedReachedInitialRuns`
  at a program with such a world, which every closing input has
  (`Closing.Input.emptyInitialWorld`).

This holds for every program, runtime map, projection identifiers, source model, argument map,
premise, function and body: every claim stated as `CountedReachedRuns` (the counted, shaped,
array, contract and drops claims at reached memories) has this form at the initial memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`CountedReachedInitialRuns program runtime projectionIds primitives entries function declaration
code pre`: the program `program` has an initial memory `memory` with, for every table of digits, a
world `GroundValueInitialWorld` of no statics at some source addresses `address`, world
`allocation` with this table and objects `objects`, and every terminating run of `code` in the model of `primitives`, entered with
arguments `arguments` of the parameter types of `declaration` that meet `pre arguments` at the
source state `GroundStatics.initialSourceOf allocation.sourceNext objects` of that world, bound in
the frame `Source.Model.enter` of that state, to `result` in `bodyState`, gives, from argument
values related in `allocation` to `entries arguments` and cast to the parameter types of
`function`, and from every caller frame, a run of the call of `function` at the runtime
`runtime allocation` of the source heap of that state from `memory` back to the caller's frame
with the result in the temporary, in a world extending `allocation` whose final memory is related
(`AllocationStateRelation` at `projectionIds`, no reserved block) to `Source.Model.leave` of that
state and `bodyState`, with the result value related to `result`, which has the generated type of
the result type of `declaration`.

It is `CountedReachedRuns` at the initial memory, where the memory is reached by
`ClosureEntryReached.initial`: no premise on the memory of the caller is left.
-/
def CountedReachedInitialRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop := fun _ _ => True) :
    Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∀ digits : DigitTable, ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      allocation.digits = digits ∧
      GroundValueInitialWorld program [] [] [] memory address allocation objects ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        pre arguments (GroundStatics.initialSourceOf allocation.sourceNext objects) →
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
            (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
          some entryState →
        Exec (CertiLean.Runtime.model primitives) .empty entryState code
            (.returned result bodyState) →
        ∀ (argumentValues : List Value),
          allocation.ArgumentsRelation (entries arguments) argumentValues →
          ArgumentsCasted program
            (runtime allocation (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)
            memory (function.parameters.map Prod.snd) argumentValues →
          ∀ (caller : Clight.Function)
            (callerLocals : ClightSemantics.LocalEnvironment (clightModel program
              (runtime allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)))
            (callerTemps : ClightSemantics.TempEnvironment (clightModel program
              (runtime allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)))
            (continuation : ClightSemantics.Continuation (clightModel program
              (runtime allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)))
            (temporary : Clight.Ident),
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program
                  (runtime allocation
                    (GroundStatics.initialSourceOf allocation.sourceNext objects).heap))
                (Clight1FunctionEntry program
                  (runtime allocation
                    (GroundStatics.initialSourceOf allocation.sourceNext objects).heap))
                (.calling (.internal function) argumentValues
                  (.call (some temporary) caller callerLocals callerTemps continuation) memory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              allocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (fun _ => False) finalAllocation
                (Source.Model.leave (GroundStatics.initialSourceOf allocation.sourceNext objects)
                  bodyState) finalMemory ∧
              finalAllocation.ValueRelation result resultValue ∧
              GeneratedValueType result declaration.type

/-- **Every family of runs at reached memories runs from the initial memory.** From a world of no
statics at the initial memory of the program, `CountedReachedRuns` gives
`CountedReachedInitialRuns`: that memory is reached with the source state of the world
(`ClosureEntryReached.initial`, at any code map), so each run of the family is the run from it.
With `Closing.Input.emptyInitialWorld` the world exists for the program of every closing input.
For every program, runtime map, projection identifiers, source model, argument map, premise,
function and body. -/
theorem CountedReachedRuns.initialRuns {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code pre) :
    CountedReachedInitialRuns program runtime projectionIds primitives entries function
      declaration code pre := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, fun digits => ?_⟩
  have world := world.withDigits digits
  refine ⟨address, allocation.withDigits digits, objects, rfl, world, ?_⟩
  intro arguments entryState result bodyState typed holds bound execution argumentValues related
    casted caller callerLocals callerTemps continuation temporary
  exact runs arguments _ entryState result bodyState typed holds bound execution
    (fun _ => .undefined) (allocation.withDigits digits) memory argumentValues (.initial initialized world) related
    casted caller callerLocals callerTemps continuation temporary

end CertiLean.EndToEnd
