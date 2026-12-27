/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Read
public import CertiLean.EndToEnd.Closing.Static.ClosureWorld
public import CertiLean.EndToEnd.Closing.Warm.Initial

/-!
# Counted calls that read ground closures at the initial memory

The static table has no once cells. The run preserves reserved blocks and returns the count
relation, in addition to the result and state relations.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- Every typed terminating source execution from the initialized closure heap gives a Clight
call from the initial memory, for every interpretation of the stored code symbols. -/
def WarmModuleCountedInitialRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (globals : GlobalInfo) (pointers : List (Name × Clight.Ident)) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ decode, ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ address allocation objects, StaticClosureWorld program pointers decode memory address
      allocation objects ∧
      let state := GroundStatics.initialSourceOf allocation.sourceNext objects
      let reserved := (GroundStatics.mk pointers address).PointerBlock program.input
      let stored := tablesStored pointers [] fun name => .heap (address name)
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
            declaration.params.toList arguments (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
            .empty entryState code (.returned result bodyState) →
        ∀ (argumentValues : List Value) (caller : Clight.Function)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (temporary : Clight.Ident),
          allocation.ArgumentsRelation arguments argumentValues →
          ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
              (.calling (.internal function) argumentValues
                (.call (some temporary) caller callerLocals callerTemps continuation) memory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set temporary resultValue) finalMemory) ∧
            allocation.Extends finalAllocation ∧
            memory.PreservesReservedBlocks reserved finalMemory ∧
            AllocationStateRelation dispatcherIds reserved finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
            CountsReady 0 finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
            finalAllocation.ValueRelation result resultValue ∧
            GeneratedValueType result declaration.type

/-- Discharge placement and count readiness using the initialized closure heap. -/
theorem WarmModuleCountedRefinesAt.initialRuns (input : Input)
    {runtime : Concrete.Runtime.Interface} {globals : GlobalInfo}
    {pointers : List (Name × Clight.Ident)} {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (closures : input.staticClosureCheck names = true)
    {members : List Input} (objectsChecked : Input.tableObjectsCheck members pointers = true)
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ ([] : List (Name × Expr × Clight.Ident × Clight.Ident)),
        GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCountedRefinesAt (TablesWarm members input.program.input pointers [] value)
        input.program runtime dispatcherIds globals (tablesStored pointers [] value) P function
        declaration code) :
    WarmModuleCountedInitialRuns input.program runtime globals pointers P function declaration
      code := by
  intro decode
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ :=
    input.staticClosureWorld table read closures decode
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro state reserved stored arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  obtain ⟨v, m, a, traces, steps, extends_, preserves, relation, counts, -, value, type⟩ :=
    refines _ (fun _ member => nomatch member) arguments _ entryState result bodyState typed
      bound execution _ allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary
      ⟨fun member memberIn => (GroundStatics.placed_iff.mp world.1).placedAt
        (Input.of_tableObjectsCheck objectsChecked member memberIn),
        OnceStatics.warm_nil _ _ _ _ _⟩ world.2.2.1 world.2.2.2.1 trivial world.2.1 related casted
  exact ⟨v, m, a, traces, steps, extends_, preserves, relation, counts, value, type⟩

end CertiLean.EndToEnd.Closing
