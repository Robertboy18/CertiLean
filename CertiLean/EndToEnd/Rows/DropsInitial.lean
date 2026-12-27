/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.DropsModule
public import CertiLean.Contract.Rows.Nat.ArithDropsHeader
public import CertiLean.Contract.Rows.Nat.CallDropsModule
public import CertiLean.EndToEnd.Closing.Counted.Initial

/-!
# The members of a module with checked drops from the initial memory

The claims of the contract route with count steps and drops (`CountedDropsModuleCallRefines`, its
forms at the inline-closure header, with the Nat arithmetic and with the calls of the table of the
exported `Nat` runtime functions, all `CountedDropsModuleCallRefinesAtPrims`) hold from every
caller world whose memory is `CountsReady` and tied to the ghost of the entry (`MpzTied`), on
arguments that are big numbers at the parameters that the body drops or passes to a call of the
module (`countedBigArguments`).

At an entry whose parameters all have scalar types (`scalarParameters`) every argument is a scalar
(`ParametersTyped.scalar_of_scalarParameters`), so no argument is a heap address and
`countedBigArguments` holds at every state. The initial world with no statics
(`Closing.Input.emptyInitialWorld`) has an empty source heap: it is `CountsReady`
(`GroundValueInitialWorld.countsReady`), and the ghost of the world and its heap is tied to it,
since the heap has no object (`GroundValueInitialWorld.heap_eq_none`). So such a claim holds from
the initial memory and the empty source heap with no premise about the caller
(`CountedDropsModuleCallRefinesAtPrims.initialRuns`, `CountedDropsModuleInitialRunsAtPrims`), at
the runtime of the ghost of the initial world and its empty heap. It is the form at
`countedBigArguments` of `Closing.Input.ContractModuleCallRefinesOnPrims.initialRuns`, which takes
any entry precondition that holds at the empty source state of the initial world. The claims
`CountedDropsModuleInitialRuns`, `HeaderCountedDropsModuleInitialRuns`,
`CountedDropsNatArithModuleInitialRuns`, `HeaderCountedDropsNatArithModuleInitialRuns` and
`CountedDropsNatCallModuleInitialRuns` are its forms at the arguments of the five claims of the
route. It holds for every program, module, function, declaration and body.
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
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/--
`CountedDropsModuleInitialRunsAtPrims primitives base ghostOf program projectionIds P function
declaration code`: `CountedDropsModuleCallRefinesAtPrims` from the initial memory of the program
and the empty source heap. The program has an initial memory `memory` with, for every table of
digits, a world `GroundValueInitialWorld` of no statics at some source addresses `address`, world
`allocation` with this table and objects `objects`. Every terminating run of `code` over the closed calls of `P` at `primitives`,
entered with arguments of the parameter types of `declaration` bound in the frame
`Source.Model.enter` of the source state `GroundStatics.initialSourceOf` of that world (which has
no object), to `result` in `bodyState`, gives, from argument values related to the arguments that
are not void and cast to the parameter types of `function`, and from every caller frame, a run of
the call of `function` from `memory` to the caller's frame with the result in the temporary, at the
runtime `ContractLayer.extend (base ghost) ghost` of the headed ghost
`ghost = (ghostOf allocation heap).headed` of that world and its heap, in a memory with the
contents and permissions of the pointer blocks of the empty table, related at `projectionIds` to
`Source.Model.leave` of the state in a world extending `allocation`, with the result value related
to `result`, which has the generated type of the result type of `declaration`.

The source heap of that world is empty, so every heap argument of such a run is an address with no
object.
-/
def CountedDropsModuleInitialRunsAtPrims (primitives : CertiLean.Runtime.Primitives)
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∀ digits : DigitTable, ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      allocation.digits = digits ∧
      GroundValueInitialWorld program [] [] [] memory address allocation objects ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (primitives.closeCalls P))
            declaration.params.toList arguments
            (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
          some entryState →
        Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
            (.returned result bodyState) →
        ∀ (argumentValues : List Value) (caller : Clight.Function)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program
            (ContractLayer.extend
              (base (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)
              (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program
            (ContractLayer.extend
              (base (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)
              (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)))
          (continuation : ClightSemantics.Continuation (clightModel program
            (ContractLayer.extend
              (base (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)
              (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)))
          (temporary : Clight.Ident),
          allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
            argumentValues →
          ArgumentsCasted program
            (ContractLayer.extend
              (base (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)
              (ghostOf allocation
                (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)
            memory (function.parameters.map Prod.snd) argumentValues →
          ClightCallReturns program
              (ContractLayer.extend
                (base (ghostOf allocation
                  (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)
                (ghostOf allocation
                  (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed)
              projectionIds ((GroundStatics.mk [] address).PointerBlock program.input)
              ((GroundStatics.mk [] address).PointerBlock program.input) function argumentValues
              caller callerLocals callerTemps continuation temporary memory allocation
              (GeneratedValueType · declaration.type)
              (Source.Model.leave
                (GroundStatics.initialSourceOf allocation.sourceNext objects) bodyState)
              result

/-- **A contract claim of a module holds from the initial memory and the empty source heap at
every entry precondition that the initial world gives.** From a world of no statics at the initial
memory of the program, `Closing.Input.ContractModuleCallRefinesOnPrims` at a precondition `pre`
gives `CountedDropsModuleInitialRunsAtPrims` when `pre` holds at the name of the declaration, every
typed argument list and the empty source state of every such world (`entryPre`): the claim at the
entry world `allocation` with the table of digits of the claim (`GroundValueInitialWorld.withDigits`)
and the empty heap of the world; the world gives
`AllocationStateRelation` at the projection identifiers
(`GroundValueInitialWorld.allocationStateRelation_ids`) and the validity of the (no) pointer
blocks; its empty source heap is `CountsReady` (`GroundValueInitialWorld.countsReady`) and every
ghost is tied to it (`GroundValueInitialWorld.heap_eq_none`), and the entry world extends itself.
With `Closing.Input.emptyInitialWorld` the world exists for the program of every closing input. -/
theorem Closing.Input.ContractModuleCallRefinesOnPrims.initialRuns
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (entryPre :
      ∀ memory address allocation objects arguments,
        GroundValueInitialWorld program [] [] [] memory address allocation objects →
          ParametersTyped declaration.params.toList arguments →
            pre declaration.name arguments
              (GroundStatics.initialSourceOf allocation.sourceNext objects))
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : Closing.Input.ContractModuleCallRefinesOnPrims primitives pre base ghostOf program
      projectionIds P function declaration code) :
    CountedDropsModuleInitialRunsAtPrims primitives base ghostOf program projectionIds P function
      declaration code := by
  obtain ⟨memory, initialized, address, first, objects, world⟩ := found
  refine ⟨memory, initialized, fun digits => ?_⟩
  obtain ⟨allocation, same, world⟩ : ∃ allocation : BlockAllocation, allocation.digits = digits ∧
      GroundValueInitialWorld program [] [] [] memory address allocation objects :=
    ⟨first.withDigits digits, rfl, world.withDigits digits⟩
  refine ⟨address, allocation, objects, same, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  have tied : MpzGhost.Ties
      (ghostOf allocation (GroundStatics.initialSourceOf allocation.sourceNext objects).heap).headed
      allocation (GroundStatics.initialSourceOf allocation.sourceNext objects).heap memory := by
    intro source object _ _ lookup
    rw [world.heap_eq_none source] at lookup
    exact nomatch lookup
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, -,
      valueRelated, resultTyped⟩ :=
    refines allocation (GroundStatics.initialSourceOf allocation.sourceNext objects).heap
      arguments (GroundStatics.initialSourceOf allocation.sourceNext objects) entryState result
      bodyState typed (entryPre memory address allocation objects arguments world typed) bound
      execution _ allocation memory argumentValues caller callerLocals
      callerTemps continuation temporary (world.allocationStateRelation_ids projectionIds)
      ⟨world.countsReady 0, BlockAllocation.Extends.refl allocation, tied⟩ world.2.1 related
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    valueRelated, resultTyped⟩

/-- **A claim of a module with checked drops holds from the initial memory and the empty source
heap at an entry with scalar parameters.** From a world of no statics at the initial memory of the
program, `CountedDropsModuleCallRefinesAtPrims` gives `CountedDropsModuleInitialRunsAtPrims` when
every parameter of the declaration has a scalar type: it is
`Closing.Input.ContractModuleCallRefinesOnPrims.initialRuns` at `pre := countedBigArguments P`,
since the arguments are scalars (`ParametersTyped.scalar_of_scalarParameters`), so they are
`State.BigValues` and `countedBigArguments` at every name (`countedBigArguments_of_bigValues`). -/
theorem CountedDropsModuleCallRefinesAtPrims.initialRuns
    {primitives : CertiLean.Runtime.Primitives} {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (scalars : scalarParameters declaration.params.toList = true)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : CountedDropsModuleCallRefinesAtPrims primitives base ghostOf program projectionIds
      P function declaration code) :
    CountedDropsModuleInitialRunsAtPrims primitives base ghostOf program projectionIds P function
      declaration code :=
  Closing.Input.ContractModuleCallRefinesOnPrims.initialRuns
    (fun _ _ _ _ _ _ typed => countedBigArguments_of_bigValues fun value member _ heap => by
      obtain ⟨_, rfl⟩ := typed.scalar_of_scalarParameters scalars value member
      cases heap)
    found refines

/-- `CountedDropsModuleCallRefines` from the initial memory and the empty source heap:
`CountedDropsModuleInitialRunsAtPrims` at its arguments, the source model `Source.Model.prims`,
the runtime of the closed theorems `dispatcher program`, the identifiers `dispatcherIds` and the
ghost `MpzGhost.withWord`. -/
def CountedDropsModuleInitialRuns (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsModuleInitialRunsAtPrims Source.Model.prims (fun _ => dispatcher program)
    MpzGhost.withWord program dispatcherIds P function declaration code

/-- `HeaderCountedDropsModuleCallRefines` from the initial memory and the empty source heap:
`CountedDropsModuleInitialRunsAtPrims` at its arguments, the source model `Source.Model.prims`,
the data runtime layers over `dispatcherBase` at the generated-main projection identifiers and the
ghost `MpzGhost.withWord`. -/
def HeaderCountedDropsModuleInitialRuns (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsModuleInitialRunsAtPrims Source.Model.prims
    (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection)
    MpzGhost.withWord program Program.GeneratedMainInlineHeader.identifiers.projection P function
    declaration code

/-- `Closing.Input.CountedDropsNatArithModuleCallRefines` from the initial memory and the empty
source heap: `CountedDropsModuleInitialRunsAtPrims` at its arguments, the source model
`Source.Model.prims`, the Nat arithmetic over `dispatcher program`, the identifiers
`dispatcherIds` and the ghost `MpzGhost.withMalloc`. -/
def CountedDropsNatArithModuleInitialRuns (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsModuleInitialRunsAtPrims Source.Model.prims (NatArithRun.extend (dispatcher program))
    MpzGhost.withMalloc program dispatcherIds P function declaration code

/-- `HeaderCountedDropsNatArithModuleCallRefines` from the initial memory and the empty source
heap: `CountedDropsModuleInitialRunsAtPrims` at its arguments, the source model
`Source.Model.prims`, the Nat arithmetic over the data runtime layers of `dispatcherBase` at the
generated-main projection identifiers and the ghost `MpzGhost.withMalloc`. -/
def HeaderCountedDropsNatArithModuleInitialRuns (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsModuleInitialRunsAtPrims Source.Model.prims
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    MpzGhost.withMalloc program Program.GeneratedMainInlineHeader.identifiers.projection P function
    declaration code

/-- `Closing.Input.CountedDropsNatCallModuleCallRefines` from the initial memory and the empty
source heap: `CountedDropsModuleInitialRunsAtPrims` at its arguments, the source model with the
calls of the table of the exported `Nat` runtime functions `Source.Model.prims.withNatCalls`, the
Nat arithmetic with the contracts of the table over `dispatcher program`, the identifiers
`dispatcherIds` and the ghost `MpzGhost.withMalloc`. -/
def CountedDropsNatCallModuleInitialRuns (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsModuleInitialRunsAtPrims Source.Model.prims.withNatCalls
    (NatExternal.extend (dispatcher program)) MpzGhost.withMalloc program dispatcherIds P function
    declaration code

end CertiLean.EndToEnd
