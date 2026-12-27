/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntOfNat
public import CertiLean.Contract.Of.BitVec
public import CertiLean.EndToEnd.Closing.Once
public import CertiLean.Simulation.Contract.Route

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The validator route of the closing theorem under the contracts

The closing route of `Closing.Input.CalleeEntryReady.callRefines_linked` for a declaration whose
body calls the comparisons `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` and
`Int.decLe`, whose Clight functions `lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le`,
`lean_int_dec_eq`, `lean_int_dec_lt` and `lean_int_dec_le` refine only under the contracts of the
slow paths `lean_nat_big_*` and `lean_int_big_*` and, for the `Int` orders, of the header's
`lean_unbox` (`Contract.NatComparison.callsRefineAt_prim`), the `ofNat`, `ofInt` and `ofBitVec`
conversions of `lean.h`, and `Int.ofNat`, whose `lean_nat_to_int` may allocate an MPZ object
(`Contract.IntOfNat.callsRefineAt_prim`).

* `EndToEnd.ContractCallRefinesTied`: `CallRefines` at the runtime
  `ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)` and projection identifiers
  `projectionIds` restricted to the worlds and source states of the memory-reading invariant
  `MpzTied (MpzGhost.withWord entry entryHeap) entry` (`ClightCallRunAt`), for every entry world
  `entry` and entry heap `entryHeap`, so that a call may allocate an MPZ object;
  `EndToEnd.ContractCallRefines` is it at `dispatcher program` and `dispatcherIds`, whose runtime
  is `EndToEnd.contractRuntime`. The ghost's word reading is a satisfiability model of the
  contracts, not the runtime MPZ layout (`MpzGhost.withWord`, Simulation/Contract/BigSizeToInt.lean).
  It is `EndToEnd.ContractCallRefinesOver` at a runtime that does not depend on the ghost; that
  claim takes a runtime `base ghost` at the route ghost, for contracts outside the layer.
* `Closing.Input.CalleeEntryReady.contractCallRefinesAt_linked`: the earlier statement of
  `ContractCallRefines`, with the old definitions written out: at the
  runtime `ContractLayer.extend runtime (MpzGhost.ofHeap entry entryHeap)`, for every entry heap
  whose objects lie below `entry.sourceNext`, under the old invariant (the world extends `entry`
  and every MPZ object of the heap that it maps is one of the entry heap), which does not read
  the memory, before and after the call (`ClightCallRunWhen`).
* `Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied`: the body of a declaration certified
  over its generated callee (`CalleeBodyReady`) that passes `ContractLine.check` refines as a
  module of one declaration under `MpzTied` (`BodiesRefineAt`).
* `Closing.Input.CalleeEntryReady.closedCallRunAt`: the knot of one declaration under any
  invariant: from the calls of the primitives and the body of the declaration (`BodiesRefineAt`,
  from the arguments of the parameters that are not void), every run of the body with its calls
  closed is a `ClightCallRunAt` of its function from all of the arguments.
* `Closing.ContractSelection`: the comparisons, the `ofNat` and `ofInt` conversions and the
  `ofBitVec` constructors (`lean_uintN_of_nat_mk`) of `lean.h` that a body calls, with their
  identifiers; `ContractSelection.Slices` the program facts of each selected one, which
  `ContractSelection.slices_slicesPrograms` instantiates.
* `Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked`: with header-row and narrow
  conversion links (`Header.ExternLink`), the slices of a selection in the program
  (`ContractSelection.Slices`) and, when selected, the slice of `lean_nat_to_int`
  (`Contract.IntOfNat.Slice`), over a runtime with the `lean_is_scalar` layer and the function map
  `Closing.Input.contractFunctionsTied`, the Clight function of the declaration refines its body
  with the calls of the declaration closed under the contracts (`ContractCallRefinesTied`, claim
  compiler IR → C refinement under the contract scope), at every list `excluded` of `ContractLine.check`;
  `contractCallRefines_linked` is it at `dispatcher program` and `dispatcherIds`
  (`ContractCallRefines`). On the callee and line routes it applies at
  `ready.toCalleeEntryReady` and `ready.calleeBody`, whose generated callee is `ready.callee` by
  definition.
  Both it and `contractCallRefinesAt_linked` (the earlier statement, at the ghost of the
  entry heap with `Int.ofNat` unselected) are instances of
  `Closing.Input.CalleeEntryReady.contractCallRunAt_linked`, the run under
  `MpzTied ghost entry` at every framed ghost (at `MpzGhost.withWord` when `Int.ofNat` is
  selected), which is `contractCallRunAt_with` at no further function: that theorem joins a map
  `extra` of further functions whose calls refine (`CallsRefineAt`) to the function map.
* `EndToEnd.ContractOnceCallRefines` and
  `Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`: the contract route at a body
  that reads closed terms through their once cells (`CalleeBodyReadyWith` at a table of once
  cells), over the primitives that read the warm cells (`Primitives.withWarmCells`), from every
  caller world in which the cells are warm (`OnceStatics.Warm`), at the function map
  `Closing.Input.contractCellFunctions`, which maps neither the declaration nor a cell; its call
  is `ClightCallRunAt.of_locatedRecursive_warm` at that premise.
* `BodyProfile.contractWith`: the profile `BodyProfile.dispatcher` at the runtime with the contracts
  at a ghost, and `BodyProfile.contract` its instance at `MpzGhost.withWord`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace MpzGhost

/-- A call may use the digit table supplied by its entry world. Its allocation law
holds at every memory, independently of the objects already mapped by the caller. -/
instance digitsRoute (entry : BlockAllocation) : entry.digits.ghost.Route entry :=
  ⟨entry.digits.ghost_framed, fun memory _ => Contract.digitsHeaded_satisfiable entry.digits memory⟩

/-- The ghost of a heap through a world has the frame law: its reading of a block does not read
the memory. -/
theorem ofHeap_framed (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    (ofHeap allocation heap).Framed where
  agrees := by
    intro _ _ _ _
    rfl
  count := by
    intro _ _ _ _ _
    rfl

end MpzGhost

/--
The typed closed calls of the module `[declaration]` over the primitives that read the warm cells
of the stored values `stored` (`Primitives.withWarmCells`) refine under `good` at a function map
`restricted` whose every mapped name is not the declaration, has no stored value and has the same
function in `functions` (`restricts`), when the typed calls of `primitives` refine under `good` at
`functions`: the closed call of a mapped name is no run of the body of the declaration
(`Source.closedCall_cases`), so it is a call of `primitives`
(`Primitives.withWarmCells_call_other`).
-/
theorem CallsRefineAt.closedCall_withWarmCells
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {declaration : Lean.Compiler.LCNF.Decl .impure} {primitives : CertiLean.Runtime.Primitives}
    {functions restricted : Lean.Name → Option Clight.Function}
    {stored : Lean.Name → Option CertiLean.Runtime.Value}
    (restricts :
      ∀ name function, restricted name = some function →
        name ≠ declaration.name ∧ stored name = none ∧ functions name = some function)
    (refined :
      CallsRefineAt good program runtime projectionIds [declaration] functions primitives.call) :
    CallsRefineAt good program runtime projectionIds [declaration] restricted
      (Source.closedCall (rt := CertiLean.Runtime.model (primitives.withWarmCells stored))
        [declaration] (primitives.withWarmCells stored).call Source.Model.enter
        Source.Model.leave) := by
  intro name arguments state finalState result call function mapped
  obtain ⟨notOwn, unstored, original⟩ := restricts name function mapped
  rcases Source.closedCall_cases call.2 with primitive | ⟨d, member, named, -⟩
  · rw [CertiLean.Runtime.Primitives.withWarmCells_call_other unstored] at primitive
    exact refined name arguments state finalState result ⟨call.1, primitive⟩ function original
  · rw [List.mem_singleton] at member
    subst member
    exact absurd named.symm notOwn

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The runtime interface of the closed theorems with the contracts of the slow paths at the ghost
`MpzGhost.withWord entry entryHeap` of the entry world `entry` and the entry heap `entryHeap`: the
runtime of `ContractCallRefines`. -/
noncomputable def contractRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend (dispatcher program) (MpzGhost.withWord entry entryHeap)

/-- Refine a closed call with the same ghost in the entry tie, the runtime, and the
return tie. In particular `entry.digits.ghost` fixes the digit table for the entire run. -/
def ContractCallRefinesAt (entry : BlockAllocation) (ghost : MpzGhost)
    (runtime : Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` with its calls closed under the contracts over the runtime `base
ghost` at the route ghost `ghost`, under the memory-reading invariant: for every entry world `entry`
and entry heap `entryHeap`, in the model of the top-half primitives whose calls of `declaration` run
its body (`Primitives.closeCalls [declaration]`), every terminating run of `code` entered with
arguments of the parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to
`result` in `bodyState` is a `ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)`
of `function` in `clightModel program (ContractLayer.extend (base ghost) ghost)` at `ghost =
MpzGhost.withWord entry entryHeap`, at the projection identifiers `projectionIds`, from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result type
of `declaration`: from every caller world that extends `entry` and whose memory the ghost ties to
the source heap of the caller (`MpzTied`), to such a world. `MpzTied` reads the memory, so the run
may allocate MPZ objects (`lean_big_size_t_to_int` behind `Int.ofNat`); at the caller's own world
and heap the entry premise is `MpzGhost.withWord_mpzTied`. The ghost's word reading is a
satisfiability model of the contracts, not the runtime MPZ layout (`MpzGhost.withWord`).
`ContractCallRefinesTied` is it at a runtime that does not depend on the ghost; a runtime that does
adds contracts at the route ghost, as the Nat arithmetic of `lean.h` does.
-/
def ContractCallRefinesOver (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ContractCallRefinesAt entry (MpzGhost.withWord entry entryHeap)
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) program projectionIds function declaration code

/-- `ContractCallRefinesOver` at a runtime `runtime` that does not depend on the ghost: the
runtime of every run is `ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)`. -/
def ContractCallRefinesTied (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesOver (fun _ => runtime) program projectionIds function declaration code

/--
`ContractCallRefinesTied` over the runtime of the closed theorems `dispatcher program` at the
projection identifiers `dispatcherIds`: every terminating run of `code` is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (contractRuntime program entry entryHeap)`.
-/
def ContractCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesTied program (dispatcher program) dispatcherIds function declaration code

/--
The claim of the contract route at a body that reads closed terms through their once cells: the
Clight function `function` of the checked program `program` refines the impure LCNF body `code` of
the declaration `declaration` with its calls closed under the contracts, over the warm once cells
`statics`, under the memory-reading invariant. For every entry world `entry` and entry heap
`entryHeap`, in the model of the top-half primitives whose calls of the names of `statics` read
their stored values (`Primitives.withWarmCells statics.stored`) and whose calls of `declaration`
run its body (`Primitives.closeCalls [declaration]`), every terminating run of `code` entered with
arguments of the parameter types of `declaration`, bound in the frame `Source.Model.enter state`,
to `result` in `bodyState` gives the conclusion of a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (contractRuntime program entry entryHeap)` at the projection identifiers
`dispatcherIds`, from `state` to `Source.Model.leave state bodyState` with `result` of the
generated type of the result type of `declaration`, for every caller world that extends `entry`,
whose memory the ghost ties to the source heap of the caller (`MpzTied`) and in which the once
cells of `statics` are warm at the `reserved` blocks (`OnceStatics.Warm`, the premise of
`OnceCallRefines`: a caller world whose cell is not filled takes the cold path of the once read,
which this claim does not cover). The ghost's word reading is a satisfiability model of the
contracts, not the runtime MPZ layout (`MpzGhost.withWord`).
-/
def ContractOnceCallRefinesOver (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment
          (clightModel program (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))))
      (callerTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))))
      (continuation :
        ClightSemantics.Continuation
          (clightModel program (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      statics.Warm program.input reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps
          (clightModel program (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap)))
          (Clight1FunctionEntry program
            (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
              (MpzGhost.withWord entry entryHeap)))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        MpzTied (MpzGhost.withWord entry entryHeap) entry finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- `ContractOnceCallRefinesOver` over the runtime of the closed theorems `dispatcher program` at
the projection identifiers `dispatcherIds`: the runtime of every run is
`contractRuntime program entry entryHeap`. -/
def ContractOnceCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractOnceCallRefinesOver (fun _ => dispatcher program) program dispatcherIds statics function
    declaration code

namespace Closing

/-- The functions of `lean.h` that the contract route links by their Clight1 bodies, with their
identifiers: the comparisons `selected` over the identifiers `ids`
(`Contract.NatComparison.functions`), the `lean_uintN_of_nat` functions of the kinds
`ofNatSelected false` and the `lean_intN_of_nat` functions of the kinds `ofNatSelected true` over
the identifiers `ofNatIds` (`Contract.OfNat.functions`), and the `lean_intN_of_int` functions of
the kinds `ofIntSelected` over the identifiers `ofIntIds` and the identifier `scalarToInt64` of
`lean_scalar_to_int64` (`Contract.OfNat.ofIntFunctions`), and the `lean_uintN_of_nat_mk` functions
of the kinds `ofBitVecSelected` over the parameters of `ofBitVecIds`, the identifiers
`ofBitVecMk` of their bodies and the identifiers `decIds` of `lean_dec`
(`Contract.OfBitVec.ofBitVecFunctions`). -/
structure ContractSelection where
  selected : Contract.NatComparison → Bool
  ids : Contract.NatComparison → NatCompareClight.Identifiers
  ofNatSelected : Bool → Source.ScalarKind → Bool
  ofNatIds : Source.ScalarKind → OfNatClight.Identifiers
  ofIntSelected : Source.ScalarKind → Bool
  ofIntIds : Source.ScalarKind → OfNatClight.Identifiers
  scalarToInt64 : Clight.Ident
  ofBitVecSelected : Source.ScalarKind → Bool
  ofBitVecIds : Source.ScalarKind → OfNatClight.Identifiers
  ofBitVecMk : Source.ScalarKind → OfNatClight.MkIdentifiers
  decIds : CtorReleaseHeaderClight.Identifiers

/-- The program facts of the functions of `selection` in the checked program `program`: the slice
of each selected comparison (`Contract.NatComparison.Slice`), of each selected `lean_uintN_of_nat`
(`Contract.OfNat.Slice`) and `lean_intN_of_nat` (`Contract.OfNat.IntSlice`), and of each selected
`lean_intN_of_int` with `lean_scalar_to_int64` (`Contract.OfNat.OfIntSlice`), and of each selected
`lean_uintN_of_nat_mk` with `lean_dec` (`Contract.OfBitVec.OfBitVecSlice`). -/
structure ContractSelection.Slices (selection : ContractSelection) (program : CheckedProgram) :
    Prop where
  comparisons : ∀ c : Contract.NatComparison, selection.selected c = true →
    c.Slice program (selection.ids c)
  ofNat : ∀ signed kind, selection.ofNatSelected signed kind = true →
    cond signed (Contract.OfNat.IntSlice program (selection.ofNatIds kind))
      (Contract.OfNat.Slice program (selection.ofNatIds kind))
  ofInt : ∀ kind, selection.ofIntSelected kind = true →
    Contract.OfNat.OfIntSlice program (selection.ofIntIds kind) selection.scalarToInt64
  ofBitVec : ∀ kind, selection.ofBitVecSelected kind = true →
    Contract.OfBitVec.OfBitVecSlice program kind (selection.ofBitVecIds kind)
      (selection.ofBitVecMk kind) selection.decIds

/-- `ContractSelection.Slices` has instances: every comparison at
`Contract.NatComparison.slicesIdentifiers` in `Contract.NatComparison.slicesProgram`
(`Contract.NatComparison.slice_slicesProgram`), and every `ofNat` conversion of both signednesses
and every `ofInt` conversion at `OfNatClight.sliceIdentifiers` and
`Contract.OfNat.scalarToInt64Identifier` in `Contract.OfNat.ofIntSlicesProgram`
(`Contract.OfNat.ofIntSlice_ofIntSlicesProgram`), and every `ofBitVec` constructor at
`OfNatClight.sliceIdentifiers`, `Contract.OfBitVec.mkIdentifiers` and
`Contract.OfBitVec.decIdentifiers` in `Contract.OfBitVec.ofBitVecSlicesProgram`
(`Contract.OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram`). -/
theorem ContractSelection.slices_slicesPrograms :
    ContractSelection.Slices
        { selected := fun _ => true, ids := Contract.NatComparison.slicesIdentifiers
          ofNatSelected := fun _ _ => false, ofNatIds := fun _ => OfNatClight.sliceIdentifiers
          ofIntSelected := fun _ => false, ofIntIds := fun _ => OfNatClight.sliceIdentifiers
          scalarToInt64 := Contract.OfNat.scalarToInt64Identifier
          ofBitVecSelected := fun _ => false, ofBitVecIds := fun _ => OfNatClight.sliceIdentifiers
          ofBitVecMk := Contract.OfBitVec.mkIdentifiers
          decIds := Contract.OfBitVec.decIdentifiers }
        Contract.NatComparison.slicesProgram ∧
      ContractSelection.Slices
        { selected := fun _ => false, ids := Contract.NatComparison.slicesIdentifiers
          ofNatSelected := fun _ _ => true, ofNatIds := fun _ => OfNatClight.sliceIdentifiers
          ofIntSelected := fun _ => true, ofIntIds := fun _ => OfNatClight.sliceIdentifiers
          scalarToInt64 := Contract.OfNat.scalarToInt64Identifier
          ofBitVecSelected := fun _ => false, ofBitVecIds := fun _ => OfNatClight.sliceIdentifiers
          ofBitVecMk := Contract.OfBitVec.mkIdentifiers
          decIds := Contract.OfBitVec.decIdentifiers }
        Contract.OfNat.ofIntSlicesProgram ∧
      ContractSelection.Slices
        { selected := fun _ => false, ids := Contract.NatComparison.slicesIdentifiers
          ofNatSelected := fun _ _ => false, ofNatIds := fun _ => OfNatClight.sliceIdentifiers
          ofIntSelected := fun _ => false, ofIntIds := fun _ => OfNatClight.sliceIdentifiers
          scalarToInt64 := Contract.OfNat.scalarToInt64Identifier
          ofBitVecSelected := fun _ => true, ofBitVecIds := fun _ => OfNatClight.sliceIdentifiers
          ofBitVecMk := Contract.OfBitVec.mkIdentifiers
          decIds := Contract.OfBitVec.decIdentifiers }
        Contract.OfBitVec.ofBitVecSlicesProgram :=
  ⟨{ comparisons := fun c _ => Contract.NatComparison.slice_slicesProgram c
     ofNat := fun _ _ unselected => absurd unselected Bool.false_ne_true
     ofInt := fun _ unselected => absurd unselected Bool.false_ne_true
     ofBitVec := fun _ unselected => absurd unselected Bool.false_ne_true },
    { comparisons := fun _ unselected => absurd unselected Bool.false_ne_true
      ofNat := fun signed _ _ => by
        cases signed
        · exact Contract.OfNat.ofIntSlice_ofIntSlicesProgram.toSlice
        · exact show Contract.OfNat.IntSlice Contract.OfNat.ofIntSlicesProgram
              OfNatClight.sliceIdentifiers from
            { Contract.OfNat.ofIntSlice_ofIntSlicesProgram with unbox_ne_intResult := by decide }
      ofInt := fun _ _ => Contract.OfNat.ofIntSlice_ofIntSlicesProgram
      ofBitVec := fun _ unselected => absurd unselected Bool.false_ne_true },
    { comparisons := fun _ unselected => absurd unselected Bool.false_ne_true
      ofNat := fun _ _ unselected => absurd unselected Bool.false_ne_true
      ofInt := fun _ unselected => absurd unselected Bool.false_ne_true
      ofBitVec := fun kind _ => Contract.OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram kind }⟩

namespace Input

variable {input : Input}

/--
**The body of a declaration refines under the memory-reading invariant, as a module of one
declaration.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a
function map `functions` that maps the declaration to `input.function`, a ghost `ghost` with the
frame law (`MpzGhost.Framed`) and an entry world `entry`, if the body `input.code` is certified
over the generated callee of the declaration (`CalleeBodyReady`) and passes `ContractLine.check`,
then the declaration alone is a module whose body refines under `MpzTied ghost entry`
(`BodiesRefineAt`). The body simulation is `CalleeBodyReady.framedLocatedRecursive_mpzTied`, the
call is `ClightCallRunAt.of_locatedRecursive`: the entry of the callee keeps every existing block
(`MpzTied.of_preservesExistingBlocks`) and the source heap (`bindParams`), and the return leaves
the heap of the body. The primitives may allocate MPZ objects: no premise on the literals or the
calls of the primitives.
-/
theorem CalleeEntryReady.bodiesRefineAt_mpzTied (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (own : functions input.declaration.name = some input.function)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds
        [input.declaration] primitives functions (ready.callee body input.program runtime)
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    BodiesRefineAt (MpzTied ghost entry) input.program runtime projectionIds
      [input.declaration] primitives functions := by
  intro R closed refined d member code value function mapped arguments state boundState result
    bodyState typed bound execution
  rw [List.mem_singleton] at member
  subst member
  cases Option.some.inj (own.symm.trans mapped)
  cases value.symm.trans ready.value
  let callee := ready.callee body input.program runtime
  have boundHeap : boundState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        bodyReady.framedLocatedRecursive_mpzTied rfl rfl closed framed refined line
          callee.returnTypesReady)
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ relation tied extension preserved => by
        obtain ⟨entryExtension, ties⟩ :=
          tied.of_preservesExistingBlocks framed relation extension preserved
        exact ⟨entryExtension, boundHeap ▸ ties⟩)
      execution fun _ _ tied => tied

/-- The declaration of an input whose `CalleeEntryReady` holds has no canonical name that is a
modeled extern (`Source.externNames`): its name is no primitive (`CalleeEntryReady.notExtern`). -/
theorem CalleeEntryReady.canonical_ne (ready : input.CalleeEntryReady) {f : Name}
    (extern : f ∈ Source.externNames) :
    ∀ d ∈ [input.declaration], Source.canonical d.name ≠ f := by
  intro d member named
  rw [List.mem_singleton] at member
  subst member
  apply ready.notExtern
  rcases Source.eq_or_mem_of_canonical named with same | mem
  · rw [same]
    exact List.mem_append_left _ extern
  · exact List.mem_append_left _ mem

variable (input) in
/-- The Clight function of the declaration at its name, at every other name the function of the
list `links` (`List.lookup`), at the other names the Clight1 `dec` wrappers of the
comparisons `selection.selected` over the identifiers `selection.ids`
(`Contract.NatComparison.functions`), and at the other names the Clight1 `lean_uintN_of_nat`
functions of the kinds `selection.ofNatSelected false` and the Clight1 `lean_intN_of_nat`
functions of the kinds `selection.ofNatSelected true` over the identifiers `selection.ofNatIds`
(`Contract.OfNat.functions` at each signedness), and at the other names the Clight1
`lean_intN_of_int` functions of the kinds `selection.ofIntSelected` over the identifiers
`selection.ofIntIds` and the identifier `selection.scalarToInt64` of `lean_scalar_to_int64`
(`Contract.OfNat.ofIntFunctions`), and at the other names the Clight1 `lean_uintN_of_nat_mk`
functions of the kinds `selection.ofBitVecSelected` over the parameters of
`selection.ofBitVecIds` and the identifiers `selection.ofBitVecMk`
(`Contract.OfBitVec.ofBitVecFunctions`). -/
def contractFunctions (links : List (Name × Clight.Function)) (selection : ContractSelection) :
    Name → Option Clight.Function :=
  fun name =>
    (input.functions name).or
      (((links.lookup name).or
          (Contract.NatComparison.functions selection.selected selection.ids name)).or
        ((Contract.OfNat.functions (selection.ofNatSelected false) selection.ofNatIds false
            name).or
          ((Contract.OfNat.functions (selection.ofNatSelected true) selection.ofNatIds true
              name).or
            ((Contract.OfNat.ofIntFunctions selection.ofIntSelected selection.ofIntIds
                selection.scalarToInt64 name).or
              (Contract.OfBitVec.ofBitVecFunctions selection.ofBitVecSelected
                selection.ofBitVecIds selection.ofBitVecMk name)))))

variable (input) in
/-- `input.contractFunctions links selection` and, at the other names, when `intSelected`, the
Clight1 `lean_nat_to_int` of `Int.ofNat` over the identifiers `intIds`
(`Contract.IntOfNat.functions`): the function map of `contractCallRefinesTied_linked`. -/
def contractFunctionsTied (links : List (Name × Clight.Function)) (selection : ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers) : Name → Option Clight.Function :=
  fun name =>
    (input.contractFunctions links selection name).or
      (cond intSelected (Contract.IntOfNat.functions intIds name) none)

variable (input) in
/-- `input.contractFunctionsTied links selection intSelected intIds` and then the further map
`extra` at the names other than the declaration of `input` and the names of the entries of the
table `cells` of once cells, and none at those: the function map of
`contractOnceCallRefinesOver_with`, whose body calls no declaration of its module and reads the
cells through `Primitives.withWarmCells`. -/
def contractCellFunctions (links : List (Name × Clight.Function)) (selection : ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (extra : Name → Option Clight.Function)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if name == input.declaration.name || cells.any (·.1 == name) then none
    else (input.contractFunctionsTied links selection intSelected intIds name).or (extra name)

/--
**The primitive calls of the contract route refine under every predicate with the frame law of the
contracts.**

The premises of `CalleeEntryReady.contractPrimitivesRefineAt` at a predicate `good` of the world,
the source state and the memory in place of `MpzTied ghost entry`: when `good` at a world related
to the source state gives the tie of `ghost` at every memory that keeps every existing block
(`tied`), when `good` holds at every later world and memory of such a step at the same source
state (`keeps`), and when the typed calls of `Int.ofNat` refine under `good` if it is selected
(`ints`), the typed calls of the top-half primitives refine under `good` at every runtime `runtime`
with the contracts of the registry at `ghost` (`contracts`), `projectionIds` and the function map
`input.contractFunctionsTied links selection intSelected intIds` (`CallsRefineAt`). The calls are
joined by `CallsRefineAt.or` as in `CalleeEntryReady.contractPrimitivesRefineAt`; the comparisons
are `Contract.NatComparison.callsRefineAt_of_runs` of `Contract.NatComparison.clightCallRunAt`.
`CalleeEntryReady.contractPrimitivesRefineAt` is it at `MpzTied ghost entry`.
-/
theorem CalleeEntryReady.contractPrimitivesRefineAt_of (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → memory.PreservesExistingBlocks laterMemory →
            ghost.Ties allocation state.heap laterMemory)
    (keeps :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory →
            allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
              good laterAllocation state laterMemory)
    (ints :
      intSelected = true →
        CallsRefineAt good input.program runtime projectionIds [input.declaration]
          (Contract.IntOfNat.functions intIds) Source.Model.prims.call) :
    CallsRefineAt good input.program runtime projectionIds [input.declaration]
      (input.contractFunctionsTied links selection intSelected intIds)
      Source.Model.prims.call := by
  obtain ⟨header⟩ := input.headerCertificates.2
  exact CallsRefineAt.or
    (CallsRefineAt.or
      (fun name _ _ _ _ call _ mapped => by
        have unmapped : input.functions name = none :=
          ite_eq_right fun same : name = input.declaration.name =>
            ready.notExtern (same ▸ Source.Model.Prim.mem_primNames call.2)
        rw [unmapped] at mapped
        cases mapped)
      (((Header.callsRefineAt_externLinks input.programCertificate input.program rfl header
          _ projectionIds linked ready.undeclared
          fun _ _ _ _ _ _ relation holds extension preserved =>
            keeps relation holds extension preserved).or
        (Contract.NatComparison.callsRefineAt_of_runs
          (fun c chosen => Contract.NatComparison.clightCallRunAt (sliced.comparisons c chosen)
            isScalar contracts
            (fun _ _ _ _ relation holds preserved => tied relation holds preserved)
            (fun _ _ _ _ _ relation holds extension preserved =>
              keeps relation holds extension preserved))
          fun d member c =>
            ready.canonical_ne (f := c.source) (by cases c <;> decide +kernel) d member)).or
        ((Contract.OfNat.callsRefineAt_prim (signed := false) (sliced.ofNat false)
          isScalar contracts keeps fun d member _ =>
            ready.canonical_ne (Source.Model.ofNatNames_facts _
              (Source.ScalarKind.ofNatName_mem rfl)).1 d member).or
          ((Contract.OfNat.callsRefineAt_prim (signed := true) (sliced.ofNat true)
            isScalar contracts keeps fun d member _ =>
              ready.canonical_ne (Source.Model.ofNatNames_facts _
                (Source.ScalarKind.ofNatName_mem rfl)).1 d member).or
            ((Contract.OfNat.callsRefineAt_ofInt sliced.ofInt isScalar contracts
              keeps fun d member _ =>
                ready.canonical_ne (Source.Model.ofIntNames_facts _
                  (Source.ScalarKind.ofIntName_mem rfl)).1 d member).or
              (Contract.OfBitVec.callsRefineAt_ofBitVec sliced.ofBitVec isScalar
                contracts keeps fun d member _ =>
                  ready.canonical_ne (Source.Model.ofBitVecNames_facts _
                    (Source.ScalarKind.ofBitVecName_mem rfl)).1 d member))))))
    (by
      cases intSelected
      · intro _ _ _ _ _ _ _ mapped
        cases mapped
      · exact ints rfl)

/-- The only allocating conversion needs a route ghost exactly when it is selected. -/
theorem CalleeEntryReady.contractPrimitivesAtRoute (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {entry : BlockAllocation} {ghost : MpzGhost} (framed : ghost.Framed)
    (intGhost : intSelected = true → ghost.Route entry)
    (layer : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost) :
    CallsRefineAt (MpzTied ghost entry) input.program runtime
      projectionIds [input.declaration]
      (input.contractFunctionsTied links selection intSelected intIds)
      Source.Model.prims.call :=
  ready.contractPrimitivesRefineAt_of links linked isScalar
    (layer.mono Contract.mem_layerRegistry_of_mem_registry) sliced
    (fun _ _ _ _ _ relation tied preserved =>
      (MpzTied.of_preservesExistingBlocks framed relation tied (BlockAllocation.Extends.refl _)
        preserved).2)
    (fun _ _ _ _ _ _ relation tied extension preserved =>
      MpzTied.of_preservesExistingBlocks framed relation tied extension preserved)
    fun selected => by
      haveI := intGhost selected
      exact Contract.IntOfNat.callsRefineAt_prim_of
        (fun step typed => Contract.IntOfNat.clightCallRunAt_route (intSliced selected)
          isScalar layer step typed)
        (ready.canonical_ne (by decide +kernel))

/--
**The primitive calls of the contract route refine under the memory-reading invariant.**

For an input whose `CalleeEntryReady` holds, a list `links` of extern names with Clight functions,
each the function of the table body of its name over an injective naming or the table body of a
narrow conversion (`Header.ExternLink`), a runtime `runtime` that includes the `lean_is_scalar`
layer (`isScalar`), a selection `selection` whose slices are in `input.program`
(`ContractSelection.Slices`), a selection `intSelected` of `Int.ofNat` whose slice is in
`input.program` when selected (`intSliced`), and a ghost `ghost` with the frame law (`framed`) that
is `MpzGhost.withWord entry entryHeap` when `Int.ofNat` is selected (`intGhost`): the typed calls of
the top-half primitives refine under `MpzTied ghost entry` at
`ContractLayer.extend runtime ghost`, `projectionIds` and the function map
`input.contractFunctionsTied links selection intSelected intIds` (`CallsRefineAt`). The calls are
joined by `CallsRefineAt.or`: a call of the declaration's own name is no primitive (`notExtern`),
the linked externs (`Header.callsRefineAt_externLinks`), the comparisons
(`Contract.NatComparison.callsRefineAt_prim`), the `ofNat`, `ofInt` and `ofBitVec` externs
(`Contract.OfNat.callsRefineAt_prim`, `Contract.OfNat.callsRefineAt_ofInt`,
`Contract.OfBitVec.callsRefineAt_ofBitVec`), each with the keep
`MpzTied.of_preservesExistingBlocks`, and `Int.ofNat` (`Contract.IntOfNat.callsRefineAt_prim` at
the layer contracts `ContractLayer.includesOf_extend`).
-/
theorem CalleeEntryReady.contractPrimitivesRefineAt (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {entry : BlockAllocation} {ghost : MpzGhost} (framed : ghost.Framed)
    (intGhost : intSelected = true → ∃ entryHeap, ghost = MpzGhost.withWord entry entryHeap) :
    CallsRefineAt (MpzTied ghost entry) input.program (ContractLayer.extend runtime ghost)
      projectionIds [input.declaration]
      (input.contractFunctionsTied links selection intSelected intIds)
      Source.Model.prims.call :=
  ready.contractPrimitivesAtRoute links linked (isScalar.lift _) sliced intSliced framed (fun selected => by
    obtain ⟨entryHeap, rfl⟩ := intGhost selected
    infer_instance) (ContractLayer.includesOf_extend _ _)

/--
**The knot of one declaration.** For an input whose `CalleeEntryReady` holds, a function map
`functions` that maps the name of its declaration to `input.function` (`own`), and an invariant
`good`: if the typed calls of the top-half primitives refine under `good` (`primitiveRuns`,
`CallsRefineAt`) and the body refines at the primitives with the partial applications at the
arities of the declaration in both argument forms (`bodies`, `BodiesRefineAtEntries`), then every
terminating run of the body with the calls of the declaration closed, entered with arguments of the
parameter types, is a `ClightCallRunAt good` of `input.function` from all of the arguments. The
knot is `callsRefineEntriesAt_closeCalls`, whose primitive calls are of names the declaration does
not have (`CalleeEntryReady.undeclared`); the run from all of the arguments is
`ClightCallRunAt.allArguments` at `CalleeEntryReady.parameters_length`.
-/
theorem CalleeEntryReady.closedCallRunAt (ready : input.CalleeEntryReady)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {functions : Name → Option Clight.Function}
    (own : functions input.declaration.name = some input.function)
    (primitiveRuns :
      CallsRefineAt good input.program runtime projectionIds [input.declaration] functions
        Source.Model.prims.call)
    (bodies :
      BodiesRefineAtEntries good input.program runtime projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])) functions) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
          entryState input.code (.returned result bodyState) →
      ClightCallRunAt good input.program runtime projectionIds input.function
        (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result := by
  have length : ∀ d ∈ [input.declaration], ∀ function, functions d.name = some function →
      (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length :=
    fun d member function mapped => by
      rw [List.mem_singleton] at member
      subst member
      cases Option.some.inj (own.symm.trans mapped)
      exact ready.parameters_length
  have entries := callsRefineEntriesAt_closeCalls
    (CallsRefineWith.entries (run := ClightCallRunAt good input.program runtime projectionIds)
      (fun name _ _ _ _ call d member named =>
        ready.undeclared d member (named ▸ Source.Model.Prim.mem_primNames call))
      primitiveRuns)
    length bodies
  have refined :=
    CallsRefineWith.ofEntries (run := ClightCallRunAt good input.program runtime projectionIds)
      (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
      length entries
  intro arguments state entryState result bodyState typed bound execution
  exact ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound) ready.parameters_length
    (bodies (Source.Model.prims.closeCalls [input.declaration]).call
      (fun _ _ _ _ _ call => call) refined entries input.declaration (List.mem_singleton_self _)
      input.code ready.value input.function own arguments state entryState result bodyState typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
        (Source.Model.prims.closeCalls [input.declaration]).call _ _ _).symm.trans bound)
      execution)

/-- Close the declaration over a framed ghost. Calls of Int.ofNat use route
satisfiability, so the same proof works for every table of digits. -/
theorem CalleeEntryReady.contractCallAtRoute (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {entry : BlockAllocation} {ghost : MpzGhost} (framed : ghost.Framed)
    (intGhost : intSelected = true → ghost.Route entry)
    (layer : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    {extra : Name → Option Clight.Function}
    (extraRefined :
      CallsRefineAt (MpzTied ghost entry) input.program runtime
        projectionIds [input.declaration] extra Source.Model.prims.call)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        runtime projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => (input.contractFunctionsTied links selection intSelected intIds name).or
          (extra name))
        (ready.callee body input.program runtime) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ContractCallRefinesAt entry ghost runtime input.program projectionIds
      input.function input.declaration input.code := by
  have own : (input.contractFunctionsTied links selection intSelected intIds
      input.declaration.name).or (extra input.declaration.name) = some input.function := by
    change (((input.functions input.declaration.name).or _).or _).or _ = _
    rw [show input.functions input.declaration.name = some input.function from ite_eq_left rfl,
      Option.some_or, Option.some_or, Option.some_or]
  exact ready.closedCallRunAt own
    ((ready.contractPrimitivesAtRoute links linked isScalar sliced intSliced framed
      intGhost layer).or extraRefined)
    (ready.bodiesRefineAt_mpzTied body own framed (entry := entry) bodyReady line).entries

/--
**The body of a declaration runs under the memory-reading invariant at every framed ghost, linked
with header-row and conversion functions, the comparisons and `Int.ofNat`, over a runtime with the
`lean_is_scalar` layer (compiler IR → C refinement under the contract scope).**

The premises of `contractCallRefinesTied_linked` at one entry world `entry` and one ghost `ghost`
with the frame law (`framed`) in place of `MpzGhost.withWord entry entryHeap`, where `Int.ofNat`,
whose call may allocate an MPZ object, is selected only at a ghost `MpzGhost.withWord entry
entryHeap` (`intGhost`): if the body `input.code` is certified over the generated callee of the
declaration at `ContractLayer.extend runtime ghost` and `projectionIds` for the top-half
primitives with the partial applications at the arities of the declaration and the function map
`input.contractFunctionsTied links selection intSelected intIds`, at the other names a map
`extra` whose typed primitive calls refine under `MpzTied ghost entry` (`extraRefined`,
`CallsRefineAt`), (`CalleeBodyReady`), and the body passes `ContractLine.check excluded` for some
list `excluded`, then every terminating run of the body with the calls of the declaration closed,
entered with arguments of the parameter types, is a `ClightCallRunAt (MpzTied ghost entry)` of
`input.function` over `ContractLayer.extend runtime ghost`. The body is
`CalleeEntryReady.bodiesRefineAt_mpzTied` at `framed`; the primitive calls are
`CalleeEntryReady.contractPrimitivesRefineAt` joined with `extraRefined` (`CallsRefineAt.or`); the
knot is `CalleeEntryReady.closedCallRunAt`.
`contractCallRunAt_linked` is it at the map `extra` of no name; the Nat arithmetic of `lean.h`
takes `extra` as the Clight1 functions of its selected kinds
(`Closing.Input.CalleeEntryReady.natArithCallRefines_linked`).
-/
theorem CalleeEntryReady.contractCallRunAt_with (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {entry : BlockAllocation} {ghost : MpzGhost} (framed : ghost.Framed)
    (intGhost : intSelected = true → ∃ entryHeap, ghost = MpzGhost.withWord entry entryHeap)
    {extra : Name → Option Clight.Function}
    (extraRefined :
      CallsRefineAt (MpzTied ghost entry) input.program (ContractLayer.extend runtime ghost)
        projectionIds [input.declaration] extra Source.Model.prims.call)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => (input.contractFunctionsTied links selection intSelected intIds name).or
          (extra name))
        (ready.callee body input.program (ContractLayer.extend runtime ghost)) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
          entryState input.code (.returned result bodyState) →
      ClightCallRunAt (MpzTied ghost entry) input.program (ContractLayer.extend runtime ghost)
        projectionIds input.function (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result :=
  ready.contractCallAtRoute body links linked (isScalar.lift _) sliced intSliced framed (fun selected => by
    obtain ⟨entryHeap, rfl⟩ := intGhost selected
    infer_instance) (ContractLayer.includesOf_extend _ _) extraRefined bodyReady line

/--
**The body of a declaration runs under the memory-reading invariant at every framed ghost, linked
with header-row and conversion functions, the comparisons and `Int.ofNat`, over a runtime with the
`lean_is_scalar` layer (compiler IR → C refinement under the contract scope).**

`contractCallRunAt_with` at the map `extra` of no name: the premises of
`contractCallRefinesTied_linked` at one entry world `entry` and one ghost `ghost` with the frame
law (`framed`) in place of `MpzGhost.withWord entry entryHeap`, where `Int.ofNat` is selected only
at a ghost `MpzGhost.withWord entry entryHeap` (`intGhost`), give a
`ClightCallRunAt (MpzTied ghost entry)` of `input.function` over
`ContractLayer.extend runtime ghost` for every terminating run of the body.
`contractCallRefinesTied_linked` is it at `MpzGhost.withWord` (`MpzGhost.withWord_framed`), and
`contractCallRefinesAt_linked` at `MpzGhost.ofHeap` (`MpzGhost.ofHeap_framed`), with `Int.ofNat`
unselected.
-/
theorem CalleeEntryReady.contractCallRunAt_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {entry : BlockAllocation} {ghost : MpzGhost} (framed : ghost.Framed)
    (intGhost : intSelected = true → ∃ entryHeap, ghost = MpzGhost.withWord entry entryHeap)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsTied links selection intSelected intIds)
        (ready.callee body input.program (ContractLayer.extend runtime ghost)) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
          entryState input.code (.returned result bodyState) →
      ClightCallRunAt (MpzTied ghost entry) input.program (ContractLayer.extend runtime ghost)
        projectionIds input.function (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result :=
  ready.contractCallRunAt_with body links linked isScalar sliced intSliced framed intGhost
    (extra := fun _ => none) (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    (by simpa only [Option.or_none] using bodyReady) line

/--
**The body of a declaration refines under its closed calls and the contracts, linked with
header-row and conversion functions, the comparisons and `Int.ofNat`, over a runtime with the
`lean_is_scalar` layer (compiler IR → C refinement under the contract scope).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions, each the function of the table body of its name
over an injective naming or the table body of a narrow conversion (`Header.ExternLink`), a runtime
`runtime` that includes the `lean_is_scalar` layer (`isScalar`), projection identifiers
`projectionIds`, a selection `selection` of comparisons and `ofNat`, `ofInt` and `ofBitVec`
conversions whose slices are in `input.program` (`ContractSelection.Slices`), and a selection
`intSelected` of `Int.ofNat` whose slice of `lean_nat_to_int` at the identifiers `intIds` is in
`input.program` when selected (`intSliced`): if for every entry world and entry heap the body
`input.code` is certified over the generated callee of the declaration at
`ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)` and `projectionIds` for the
top-half primitives with the partial applications at the arities of the declaration and the
function map `input.contractFunctionsTied links selection intSelected intIds`
(`CalleeBodyReady`), and the body passes `ContractLine.check excluded` for some list `excluded`,
then the Clight function `input.function` refines the body with the calls of the declaration
closed under the contracts over `runtime` (`ContractCallRefinesTied`). It is
`contractCallRunAt_linked` at the ghost `MpzGhost.withWord entry entryHeap` of every entry world
and entry heap (`MpzGhost.withWord_framed`). The theorem holds at every list `excluded`, `[]`
included, so the body may call `Int.ofNat`.
-/
theorem CalleeEntryReady.contractCallRefinesTied_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsTied links selection intSelected intIds)
        (ready.callee body input.program
          (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ContractCallRefinesTied input.program runtime projectionIds input.function
      input.declaration input.code := by
  intro entry entryHeap
  exact ready.contractCallRunAt_linked body links linked isScalar sliced intSliced
    (MpzGhost.withWord_framed entry entryHeap) (fun _ => ⟨entryHeap, rfl⟩)
    (bodyReady entry entryHeap) line

/--
**The body of a declaration refines under its closed calls and the contracts at the runtime of the
closed theorems (compiler IR → C refinement under the contract scope).**

`contractCallRefinesTied_linked` over the runtime of the closed theorems `dispatcher input.program`
(whose `lean_is_scalar` layer is `dataRuntimeIncludes_dispatcher`) at the projection identifiers
`dispatcherIds`: if for every entry world and entry heap the body `input.code` is certified over
the generated callee of the declaration at `contractRuntime` (`CalleeBodyReady`), and the body
passes `ContractLine.check`, then the Clight function `input.function` refines the body with the
calls of the declaration closed under the contracts (`ContractCallRefines`).
-/
theorem CalleeEntryReady.contractCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (contractRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsTied links selection intSelected intIds)
        (ready.callee body input.program (contractRuntime input.program entry entryHeap))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ContractCallRefines input.program input.function input.declaration input.code :=
  ready.contractCallRefinesTied_linked body links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced bodyReady line

/--
**The body of a declaration that reads once cells refines under its closed calls and the contracts
at every base runtime (compiler IR → C refinement under the contract scope).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions, each the function of the table body of its name
over an injective naming or the table body of a narrow conversion (`Header.ExternLink`), a base
runtime `base` of every ghost with the `lean_is_scalar` layer (`isScalar`), projection identifiers
`projectionIds`, a selection `selection` whose slices are in `input.program`
(`ContractSelection.Slices`), a selection `intSelected` of `Int.ofNat` whose slice is in
`input.program` when selected (`intSliced`), a further function map `extra` whose typed calls
refine at `ContractLayer.extend (base ghost) ghost` at the ghost `MpzGhost.withWord entry entryHeap`
of every entry world and entry heap (`extraRefined`), and a table `cells` of once cells
`(c, type, slot, cell)`, none of whose names is the declaration of the input (`notOwn`) or is
called by the emitter context of the input as a standard extern (`externs`): if for every entry
world and entry heap the body `input.code` is certified with the once reads of `cells` over the
generated callee of the declaration at that runtime and `projectionIds` for the top-half
primitives with the partial applications at the arities of the declaration and the function map
`input.contractCellFunctions links selection intSelected intIds extra cells`
(`CalleeBodyReadyWith`), and the body passes `ContractLine.check excluded` for some list
`excluded`, then for every value `value` of the generated type of each cell (`valueTyped`) the
Clight function `input.function` refines the body with the calls of the declaration closed under
the contracts over the warm cells with the stored values `value`
(`ContractOnceCallRefinesOver base`).

The body is certified over the primitives that read the warm cells
(`CalleeBodyReadyWith.withWarmCells`); its calls refine at the function map, which maps neither
the declaration nor a cell, by `CallsRefineAt.closedCall_withWarmCells` from the primitive calls
of the contract route (`CalleeEntryReady.contractPrimitivesRefineAt` at the ghost
`MpzGhost.withWord entry entryHeap`) joined with those of `extra` (`CallsRefineAt.or`); its
simulation is `CalleeBodyReadyWith.framedLocatedRecursive_mpzTied`, whose cells are filled at every
root world that extends a warm caller world (`RootFrame.OnceFilled.of_warm`,
`OnceStatics.Warm.transport`) and whose reads of a cell return its stored value
(`Primitives.withWarmCells_call_eq`); and the call is `ClightCallRunAt.of_locatedRecursive_warm`
at the premise that the cells are warm at the reserved blocks, which are valid.
-/
theorem CalleeEntryReady.contractOnceCallRefinesOver_with (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {extra : Name → Option Clight.Function}
    (extraRefined : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) input.program
        (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap))
        projectionIds [input.declaration] extra Source.Model.prims.call)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyWith input.programCertificate input.program
        (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractCellFunctions links selection intSelected intIds extra cells)
        (ready.callee body input.program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap)))
        false [] cells false false input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    ContractOnceCallRefinesOver base input.program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ input.function input.declaration
      input.code := by
  intro entry entryHeap arguments state entryState result bodyState typed bound execution reserved
    allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    relation tied reservedValid warm related casted
  let statics : OnceStatics := ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩
  let callee := ready.callee body input.program
    (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
      (MpzGhost.withWord entry entryHeap))
  have framed := MpzGhost.withWord_framed entry entryHeap
  have restricts : ∀ name function,
      input.contractCellFunctions links selection intSelected intIds extra cells name =
          some function →
        name ≠ input.declaration.name ∧ statics.stored name = none ∧
          (input.contractFunctionsTied links selection intSelected intIds name).or (extra name) =
            some function := by
    intro name function mapped
    unfold contractCellFunctions at mapped
    split at mapped
    · cases mapped
    · rename_i fresh
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at fresh
      refine ⟨fresh.1, ?_, mapped⟩
      have absent : (cells.map fun entry => (entry.1, entry.2.2)).any (·.1 == name) = false := by
        rw [Bool.eq_false_iff]
        intro any
        apply fresh.2
        obtain ⟨triple, member, same⟩ := List.any_eq_true.mp any
        obtain ⟨cellEntry, entryMember, rfl⟩ := List.mem_map.mp member
        exact List.any_eq_true.mpr ⟨cellEntry, entryMember, same⟩
      simp [statics, OnceStatics.stored, absent]
  have warmReady := CalleeBodyReadyWith.withWarmCells (stored := statics.stored)
    (fun other otherInfo cName stored otherRequired => by
      obtain ⟨_, _, member⟩ := OnceStatics.exists_mem_of_stored stored
      obtain ⟨cellEntry, entryMember, same⟩ := List.mem_map.mp member
      have : cellEntry.1 = other := congrArg Prod.fst same
      subst this
      exact externs cellEntry entryMember otherInfo cName otherRequired)
    (fun other stored => by
      cases mapped :
          input.contractCellFunctions links selection intSelected intIds extra cells other with
      | none => rfl
      | some function =>
          rw [(restricts other function mapped).2.1] at stored
          cases stored)
    (bodyReady entry entryHeap)
  have refined := CallsRefineAt.closedCall_withWarmCells (projectionIds := projectionIds)
    (primitives := Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
    restricts
    ((ready.contractPrimitivesRefineAt links linked (isScalar _) sliced intSliced framed
      fun _ => ⟨entryHeap, rfl⟩).or (extraRefined entry entryHeap))
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact
    ClightCallRunAt.of_locatedRecursive_warm callee
      (warm := fun reserved allocation memory =>
        statics.Warm input.program.input reserved allocation memory ∧
          ∀ block, reserved block → memory.validBlock block)
      (fun _ _ _ _ ⟨warmed, valid⟩ _ _ _ extension =>
        warmReady.framedLocatedRecursive_mpzTied rfl rfl (fun _ _ _ _ _ call => call) framed
          refined
          (CallsRefineWith.entries_of_voidChecked (run := ClightCallRunAt _ _ _ projectionIds)
            (fun d member _ _ _ => ⟨d, member, rfl⟩) refined)
          line callee.returnTypesReady (value := value) valueTyped
          (fun member => fun initSymbol =>
            RootFrame.OnceFilled.of_warm
              (warmed.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
              (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)
              valid initSymbol)
          (fun cellEntry member => fun call => by
            obtain ⟨name, type, slot, cell⟩ := cellEntry
            rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
            · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                (OnceStatics.stored_of_mem
                  (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)) prim
            · rw [List.mem_singleton] at dMember
              subst dMember
              exact absurd named.symm (notOwn _ member)))
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ relation tied extension preserved => by
        obtain ⟨entryExtension, ties⟩ :=
          tied.of_preservesExistingBlocks framed relation extension preserved
        exact ⟨entryExtension, boundHeap ▸ ties⟩)
      execution (fun _ _ tied => tied) reserved allocation memory argumentValues caller
      callerLocals callerTemps continuation temporary relation tied reservedValid
      ⟨warm, reservedValid⟩
      (related.nonvoid (bindParams_length_eq_of_some bound) callee.parameters_length casted) casted

/--
**`ContractOnceCallRefinesOver` at a base runtime (compiler IR → C refinement under the contract scope).**
`contractOnceCallRefinesOver_with` at the base runtime `fun _ => base` of every runtime `base`
with the adapted `lean_is_scalar` (`isScalar`) and every table `projectionIds` of projection
identifiers, with no further function map, with the body certified at `ContractLayer.extend base
(MpzGhost.withWord entry entryHeap)` over the function map
`input.contractCellFunctions links selection intSelected intIds (fun _ => none) cells`.
`ContractOnceCallRefines` is it at `dispatcher input.program` (`dataRuntimeIncludes_dispatcher`)
and `dispatcherIds`, with the body at `contractRuntime`; `HeaderContractOnceCallRefines` is it at
the data runtime layers over `dispatcherBase` at the generated-main projection identifiers.
-/
theorem CalleeEntryReady.contractOnceCallRefinesOver_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyWith input.programCertificate input.program
        (ContractLayer.extend base (MpzGhost.withWord entry entryHeap)) projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractCellFunctions links selection intSelected intIds (fun _ => none) cells)
        (ready.callee body input.program
          (ContractLayer.extend base (MpzGhost.withWord entry entryHeap)))
        false [] cells false false input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    ContractOnceCallRefinesOver (fun _ => base) input.program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ input.function input.declaration
      input.code :=
  ready.contractOnceCallRefinesOver_with body links linked (fun _ => isScalar) sliced intSliced
    (extra := fun _ => none) (fun _ _ _ _ _ _ _ _ _ mapped => nomatch mapped) notOwn externs
    bodyReady line value valueTyped

/--
**The body of a declaration refines under its closed calls and the contracts, linked with
header-row and conversion functions and the comparisons, over a runtime with the `lean_is_scalar`
layer (compiler IR → C refinement under the contract scope): the earlier non-allocating statement.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions, each the function of the table body of its name
over an injective naming or the table body of a narrow conversion (`Header.ExternLink`), a
runtime `runtime` that includes the `lean_is_scalar` layer (`isScalar`), projection identifiers
`projectionIds`, and a selection `selection` of comparisons and `ofNat`, `ofInt` and `ofBitVec`
conversions whose slices are in `input.program` (`ContractSelection.Slices`), if for every entry
world and entry heap the body `input.code` is certified over the generated callee of the
declaration at `ContractLayer.extend runtime (MpzGhost.ofHeap entry entryHeap)` and
`projectionIds` for the top-half primitives with the partial applications at the arities of the
declaration and the function map `input.contractFunctions links selection` (`CalleeBodyReady`),
and the body passes `ContractLine.check excluded` for some list `excluded`, then the Clight
function `input.function` refines the body with the calls of the declaration closed under the
contracts over `runtime`: for every entry world `entry` and entry heap `entryHeap` whose objects
lie below `entry.sourceNext`, every terminating run of the body is a `ClightCallRunWhen` of
`input.function` over `ContractLayer.extend runtime (MpzGhost.ofHeap entry entryHeap)` under the
invariant that the world extends `entry` and every MPZ object of the heap that it maps is one of
`entryHeap` that `entry` maps, which does not read the memory.

It is the earlier statement with its definitions written out (the definitions
`ContractCallRefinesAt`, `ContractCallRefinesWith`, `ContractInvariant` and `MpzGhost.MpzWithin`
of b576ef1c1 are not kept, since at this ghost the old invariant is `MpzTied` at every memory),
then at `excluded = Source.Model.allocatingNames`, the `Nat.add`, `Nat.sub`, `Nat.mul` and
`Int.ofNat` externs; it holds at every list. It is proved by the tied route: `contractCallRunAt_linked` at the ghost `MpzGhost.ofHeap entry entryHeap`
(`MpzGhost.ofHeap_framed`) with `Int.ofNat` unselected, whose function map is
`input.contractFunctions links selection` (`Option.or_none`), and the run under
`MpzTied (MpzGhost.ofHeap entry entryHeap) entry` is the run under the old invariant
(`ClightCallRunAt.of_good`): the old invariant gives the tie through `MpzGhost.ofHeap_ties` and the
extension; back, the ghost reads a block only when the entry world maps an address to it, and since
the world extends `entry` and maps the addresses below its frontier injectively, that address is
the address of the object, so the object is below `entry.sourceNext` with the same payload in
`entryHeap`.
The entry heap bound is not used. At `dispatcher input.program` and `dispatcherIds` it is the
earlier statement of `ContractCallRefines` (the regression example of
tests/CertiLeanTest/Decide/ContractGhost.lean).
-/
theorem CalleeEntryReady.contractCallRefinesAt_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (ContractLayer.extend runtime (MpzGhost.ofHeap entry entryHeap)) projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctions links selection)
        (ready.callee body input.program
          (ContractLayer.extend runtime (MpzGhost.ofHeap entry entryHeap)))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      (∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        entryHeap address = some object → address < entry.sourceNext) →
      ∀ arguments state entryState result bodyState,
        ParametersTyped input.declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
            input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
            entryState input.code (.returned result bodyState) →
        ClightCallRunWhen
          (fun allocation callState => entry.Extends allocation ∧
            ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄ ⦃value : Int⦄,
              address < allocation.sourceNext → callState.heap address = some object →
                object.payload = .mpz value →
                  address < entry.sourceNext ∧
                    ∃ entryObject : CertiLean.Runtime.HeapObject,
                      entryHeap address = some entryObject ∧ entryObject.payload = .mpz value)
          input.program (ContractLayer.extend runtime (MpzGhost.ofHeap entry entryHeap))
          projectionIds input.function (GeneratedValueType · input.declaration.type) arguments state
          (Source.Model.leave state bodyState) result := by
  intro entry entryHeap _ arguments state entryState result bodyState typed bound execution
  have unselected :
      input.contractFunctionsTied links selection false Contract.IntOfNat.lp64Identifiers =
        input.contractFunctions links selection :=
    funext fun _ => Option.or_none
  refine ClightCallRunAt.of_good (good := MpzTied (MpzGhost.ofHeap entry entryHeap) entry) ?_ ?_
    (ready.contractCallRunAt_linked body links linked isScalar sliced
      (intSelected := false) (intIds := Contract.IntOfNat.lp64Identifiers) nofun
      (MpzGhost.ofHeap_framed entry entryHeap) nofun (unselected ▸ bodyReady entry entryHeap) line
      arguments state entryState result bodyState typed bound execution)
  · intro allocation callState memory invariant
    obtain ⟨extension, within⟩ := invariant
    refine ⟨extension, ?_⟩
    intro address object value below found payload
    obtain ⟨entryBelow, entryObject, entryFound, entryPayload⟩ := within below found payload
    have block : allocation.embedding address = entry.embedding address :=
      extension.toBlock_eq entryBelow
    rw [block]
    exact MpzGhost.ofHeap_ties entry entryHeap memory entryBelow entryFound entryPayload
  · intro allocation callState memory tied
    refine ⟨tied.1, ?_⟩
    intro address object value below found payload
    have read := tied.2 below found payload
    by_cases mapped :
        ∃ other, other < entry.sourceNext ∧
          entry.embedding other = allocation.embedding address
    · have chosen := Classical.choose_spec mapped
      have same : Classical.choose mapped = address :=
        allocation.embedding.injective_below
          (Nat.lt_of_lt_of_le chosen.1 tied.1.sourceBound) below
          ((tied.1.toBlock_eq chosen.1).trans chosen.2)
      simp only [MpzGhost.ofHeap, mapped, ↓reduceDIte, same] at read
      refine ⟨same ▸ chosen.1, ?_⟩
      split at read
      · next _ _ _ entryFound =>
        cases read
        exact ⟨_, entryFound, rfl⟩
      · cases read
    · simp only [MpzGhost.ofHeap, mapped, ↓reduceDIte] at read
      cases read

/-- A definition of the lowered file at `identifier` that no other file of a program replaces
(`Kept`) is a definition of the program, for example
the `lean_nat_big_*` runtime function and the compare function of a comparison
(`Contract.NatComparison.Slice`), which certify finds by `List.lookup`. -/
theorem lowered_mem {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (lookup : input.evaluation.lowered.definitions.lookup identifier = some definition)
    (kept : Kept (identifier, definition)) :
    (identifier, definition) ∈ input.program.input.definitions :=
  input.mem_program (mem_of_lookup lookup) kept

/-- A definition of the LP64 header at `identifier` is a definition of the program of an input
with that header (`inlineClosure = false`, and not `filtered`: `Closing.Input.header`), for example
the external `lean_unbox` that the `lean_scalar_to_int` of `Int.decLt` and `Int.decLe` calls
(`Contract.NatComparison.IntSlice`), which certify finds by `List.lookup`. -/
theorem header_mem {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (lp64 : input.inlineClosure = false)
    (lookup : lp64Header.definitions.lookup identifier = some definition)
    (unfiltered : input.filtered = false) :
    (identifier, definition) ∈ input.program.input.definitions := by
  have member : (identifier, definition) ∈ input.header.definitions := by
    unfold Input.header
    rw [unfiltered, lp64]
    exact mem_of_lookup lookup
  exact input.programCertificate.headerDefinition_mem member

/-- A definition of the inline-closure header at `identifier` is a definition of the program of an
input with that header (`inlineClosure = true`, and not `filtered`: `Closing.Input.header`), for
example the internal `lean_unbox` that `lean_nat_to_int` calls
(`Tactic.Header.NatToInt.computes_natToInt_small`) and that the `lean_scalar_to_int` of `Int.decLt`
and `Int.decLe` calls (`Contract.NatComparison.UnboxMember.internal`), and the external `lean_dec`,
which certify finds by `List.lookup` (`Tactic.Certify.Calls.dispatcherMember?`). -/
theorem inlineHeader_mem {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (inline : input.inlineClosure = true)
    (lookup : lp64InlineClosureHeader.definitions.lookup identifier = some definition)
    (unfiltered : input.filtered = false) :
    (identifier, definition) ∈ input.program.input.definitions := by
  have member : (identifier, definition) ∈ input.header.definitions := by
    unfold Input.header
    rw [unfiltered, inline]
    exact mem_of_lookup lookup
  exact input.programCertificate.headerDefinition_mem member

end Input

end Closing

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC

/--
The profile `BodyProfile.dispatcher program globals` at every runtime `runtime` that includes the
five data layers (`data`): the same facts, with the specialized-boxing, constructor, scalar-set and
reference-count layers of `data`. `BodyProfile.contractWith` takes it at the runtime with the
contracts, and the Nat arithmetic route at the runtime with the contracts of its slow paths too.
-/
noncomputable def BodyProfile.contractOver {runtime : Runtime.Interface} (program : CheckedProgram)
    (globals : GlobalInfo) (data : DataRuntimeIncludes runtime program EndToEnd.dispatcherIds) :
    BodyProfile program runtime EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.withLP64Header
    { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
      boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
      littleEndian := some ⟨rfl⟩
      scalarBoxingLayer := some ⟨data.scalarBoxing⟩
      constructorLayer := some ⟨data.constructor⟩
      setterLayer := some ⟨data.scalarSet⟩
      externCalls := some ⟨fun _ _ _ _ _ call => call⟩
      decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
      counts := some ⟨⟨data.refCount, EndToEnd.lp64OwnershipHeader⟩⟩ }

/--
The profile `BodyProfile.dispatcher program globals` at the runtime with the contracts at the ghost
`ghost`, `ContractLayer.extend (EndToEnd.dispatcher program) ghost`: `BodyProfile.contractOver` with
the data layers of the dispatcher lifted to the contract layer (`DataRuntimeIncludes.lift`). The
contract route takes it at `MpzGhost.withWord entry entryHeap` (`BodyProfile.contract`).
-/
noncomputable def BodyProfile.contractWith (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) :
    BodyProfile program (ContractLayer.extend (EndToEnd.dispatcher program) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.contractOver program globals
    ((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _)

/-- `BodyProfile.contractWith` at the ghost `MpzGhost.withWord entry entryHeap`, the runtime
`EndToEnd.contractRuntime program entry entryHeap` of the contract route. -/
noncomputable def BodyProfile.contract (program : CheckedProgram) (globals : GlobalInfo)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile program (EndToEnd.contractRuntime program entry entryHeap) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.contractWith program globals (MpzGhost.withWord entry entryHeap)

end CertiLean.CompCert.V318.Concrete.Runtime
