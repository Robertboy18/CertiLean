/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Initial
public import CertiLean.Simulation.Concrete.Body.Counted.ScalarShapedModule

/-!
# The counted scalar shaped claims from the initial memory with its statics

`CountedScalarShapedCallRefines` and `CountedScalarShapedModuleCallRefines`
(`Simulation/Concrete/Body/Counted/ScalarShapedCall.lean`, `ScalarShapedModule.lean`: the
counted shaped bodies with scalar or `size_t` field reads) conclude a
`CountedClightCallReturnAt` at headroom 0 from every caller memory that is related to the source
state, has its counts (`CountsReady 0`), has its reserved blocks valid and relates the scalar areas
of the constructor objects of the source heap (`ScalarHeapReady`). At the initial memory of the
program, with the world `GroundValueInitialWorld` of any table of statics, every one of these facts
is proved:

* `GroundValueInitialWorld.scalarHeapReady`: the source heap of the world holds only ground string
  objects and constructor objects of constructor statics, which have no `size_t` field and no
  scalar byte, so `ScalarHeapReady` holds;
* `CountedScalarShapedStaticInitialRuns`: the claim of the module form from the initial memory and
  the source heap of the statics of the table;
* `CountedScalarShapedModuleCallRefines.staticInitialRuns` and its one-line corollary
  `CountedScalarShapedCallRefines.staticInitialRuns` (the module `[declaration]`).

These hold for every program, runtime, projection identifiers, primitives, shape context, module,
function, body and table of statics. Every closing input has the world of the empty table at the
initial memory of its program (`Closing.Input.emptyInitialWorld`).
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
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Simulation.Concrete.Heap (ShapeContext ParametersShaped)

/-- **The scalar areas of the initial world.** In the world `GroundValueInitialWorld` of every
table of statics, the source state `GroundStatics.initialSourceOf` of the world is
`ScalarHeapReady`: every object below the frontier is a ground string object, which is no
constructor object, or the constructor object of a constructor static, which has no `size_t` field
and no scalar byte (`constructorStaticObject`), so its scalar relation asks nothing. -/
theorem _root_.CertiLean.EndToEnd.GroundValueInitialWorld.scalarHeapReady
    {program : CheckedProgram} {declarations : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    {memory : Memory.State} {address : Name → SourceAddress} {allocation : BlockAllocation}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) :
    ScalarHeapReady allocation (GroundStatics.initialSourceOf allocation.sourceNext objects)
      memory := by
  intro source object objectFields usizeFields scalarBytes lookup payload
  have below : source < allocation.sourceNext :=
    Nat.lt_of_not_le fun above => by
      simp [GroundStatics.initialSourceOf, Nat.not_lt.mpr above] at lookup
  rw [GroundStatics.initialSourceOf_heap below] at lookup
  obtain rfl := Option.some.inj lookup
  by_cases empty : usizeFields = [] ∧ scalarBytes = []
  · obtain ⟨rfl, rfl⟩ := empty
    exact ⟨fun _ _ none => (nomatch none), fun _ _ none => (nomatch none)⟩
  · exact (world.payload_ne (fun _ same => by cases same)
      (fun _ _ same => empty (by cases same; exact ⟨rfl, rfl⟩)) source below payload).elim

/--
`CountedScalarShapedStaticInitialRuns program runtime projectionIds primitives shapes P function
declaration code declarations pointers strings`: `CountedScalarShapedModuleCallRefines` from the
initial memory of the program and the source heap of the statics of the table `pointers`. The
program has an initial memory `memory` with a world `GroundValueInitialWorld` of the declarations
`declarations`, the table `pointers` and the strings `strings` at some source addresses `address`,
world `allocation` and objects `objects`. For every list of arguments `arguments` with the
generated types of the parameters of `declaration` and the parameter shapes `shapes` claims in the
source heap `GroundStatics.initialSourceOf` of that world, every binding `entryState` of the
parameters to `arguments` in the frame `Source.Model.enter` of that state and every run of `code`
from `entryState` to `result` in `bodyState`, both in the model of the closed calls of `P` over
`primitives`, the call of `function` on argument values related to `arguments` and cast to its
parameter types returns from `memory` to `stop` in a memory that keeps the pointer blocks of the
table, in a world extending `allocation` that relates `Source.Model.leave` of the state to it with
`CountsReady 0`, with a returned value related to `result`, which has the generated type of
`declaration.type`.
-/
def CountedScalarShapedStaticInitialRuns
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (shapes : ShapeContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure)
    (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      ∀ (arguments : List CertiLean.Runtime.Value)
        (entryState bodyState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
        ParametersTyped declaration.params.toList arguments →
        ParametersShaped shapes (GroundStatics.initialSourceOf allocation.sourceNext objects).heap
          declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (primitives.closeCalls P))
            declaration.params.toList arguments
            (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
          some entryState →
        Exec (CertiLean.Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
            (.returned result bodyState) →
        ∀ (argumentValues : List Value),
          allocation.ArgumentsRelation arguments argumentValues →
          ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
            argumentValues →
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel program runtime)
              (Clight1FunctionEntry program runtime)
              (.calling (.internal function) argumentValues .stop memory)
              traces (.returning resultValue .stop finalMemory) ∧
            allocation.Extends finalAllocation ∧
            memory.PreservesReservedBlocks
              ((GroundStatics.mk pointers address).PointerBlock program.input) finalMemory ∧
            AllocationStateRelation projectionIds
              ((GroundStatics.mk pointers address).PointerBlock program.input) finalAllocation
              (Source.Model.leave (GroundStatics.initialSourceOf allocation.sourceNext objects)
                bodyState) finalMemory ∧
            CountsReady 0 finalAllocation
              (Source.Model.leave (GroundStatics.initialSourceOf allocation.sourceNext objects)
                bodyState) finalMemory ∧
            finalAllocation.ValueRelation result resultValue ∧
            GeneratedValueType result declaration.type

/-- **The counted scalar shaped module claim from the initial memory with its statics.** From a
world `GroundValueInitialWorld` of any table of statics at the initial memory of the program,
every `CountedScalarShapedModuleCallRefines` gives `CountedScalarShapedStaticInitialRuns`: the world
relates its source state at every projection identifiers
(`GroundValueInitialWorld.allocationStateRelation_ids`), has its counts
(`GroundValueInitialWorld.countsReady`), its pointer blocks valid and its scalar areas
(`GroundValueInitialWorld.scalarHeapReady`). For every program, runtime, projection identifiers,
primitives, shape context, module, function, body and table. -/
theorem CountedScalarShapedModuleCallRefines.staticInitialRuns {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {declarations : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects)
    (refines : CountedScalarShapedModuleCallRefines program runtime projectionIds primitives shapes
      P function declaration code) :
    CountedScalarShapedStaticInitialRuns program runtime projectionIds primitives shapes P function
      declaration code declarations pointers strings := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState bodyState result typed shaped bound exec argumentValues related casted
  exact refines arguments _ entryState bodyState result typed shaped bound exec _ allocation memory
    argumentValues (world.allocationStateRelation_ids projectionIds) (world.countsReady 0)
    world.2.1 world.scalarHeapReady related casted

/-- **The counted scalar shaped claim from the initial memory with its statics**:
`CountedScalarShapedModuleCallRefines.staticInitialRuns` at the module `[declaration]`. -/
theorem CountedScalarShapedCallRefines.staticInitialRuns {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects)
    (refines : CountedScalarShapedCallRefines program runtime projectionIds primitives shapes
      function declaration code) :
    CountedScalarShapedStaticInitialRuns program runtime projectionIds primitives shapes
      [declaration] function declaration code declarations pointers strings :=
  CountedScalarShapedModuleCallRefines.staticInitialRuns (P := [declaration]) found refines

end CertiLean.CompCert.V318.Concrete.Runtime
