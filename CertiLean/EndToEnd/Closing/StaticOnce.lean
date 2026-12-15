/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Once

/-!
# The claim of a body that reads ground statics and once cells

A body that reads ground statics (`let x := s`, lowered to a load of the global of `s`) and closed
terms through their once cells (`let x := c`, lowered to the once read of `c`), in any order and in
every arm of its `cases`, refines in the caller worlds where the statics are placed and the once
cells are warm. This module states that claim and proves it, for a body certified at both tables
(`CalleeBodyReadyWith` with the statics `pointers` and the cells `cells`), at the function map of a
list of header links (`Header.ExternLink`), with no names when the list is empty:

* `WarmCallRefines`: `CallRefines` over the primitives that return the stored values `stored` of
  the names read (`Primitives.withWarmCells`), for every caller world that satisfies the premise
  `premise`. `StaticCallRefines` is its instance at `StaticValues.stored` and `StaticValues.Placed`,
  and `OnceCallRefines` at `OnceStatics.stored` and `OnceStatics.Warm` (both by definition);
* `WarmCallRefines.mono`: a claim under a premise holds under every stronger premise;
* `Closing.Input.CalleeEntryReady.staticOnceCellsLinkedCallRefinesAt`: the claim at both tables,
  under the premise that the statics are placed at the signatures of the context of the
  declaration (`StaticValues.PlacedAt`: a `lean_object *` word or a C scalar) and the cells are
  warm (`OnceStatics.Warm`); `Closing.Input.CalleeEntryReady.staticOnceCellsCallRefinesAt` is its
  instance with no link;
* `Closing.Input.CalleeEntryReady.staticOnceCellsLinkedCallRefines`: its corollary at a table whose
  names the context gives only object signatures, under `StaticValues.Placed`;
  `Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines` is its instance with no link.
-/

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

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` with its calls closed, over the stored values `stored`
under the premise `premise` of the caller world: in the model of the top-half primitives whose
calls of the names with a stored value return it (`Primitives.withWarmCells stored`: no
arguments, the state unchanged) and whose calls of `declaration` run its body
(`Primitives.closeCalls [declaration]`), every terminating run of `code` entered with arguments of
the parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in
`bodyState` gives the conclusion of a `ClightCallRun` of `function` in
`clightModel program (dispatcher program)` at the projection identifiers `dispatcherIds`, from
`state` to `Source.Model.leave state bodyState` with `result` of the generated type of the result
type of `declaration`, for every caller world at `reserved` blocks whose allocation and memory
satisfy `premise`. `StaticCallRefines program statics` is `WarmCallRefines program statics.stored
(statics.Placed program.input)` and `OnceCallRefines program statics` is
`WarmCallRefines program statics.stored (statics.Warm program.input)`, both by definition.
-/
def WarmCallRefines (program : CheckedProgram) (stored : Name → Option SourceValue)
    (premise : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      premise reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (dispatcher program))
          (Clight1FunctionEntry program (dispatcher program))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- `WarmCallRefines` under the premise `premise` gives it under every premise `stronger` that
implies `premise` at every caller world. -/
theorem WarmCallRefines.mono {program : CheckedProgram} {stored : Name → Option SourceValue}
    {premise stronger : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : WarmCallRefines program stored premise function declaration code)
    (implies : ∀ reserved allocation memory, stronger reserved allocation memory →
      premise reserved allocation memory) :
    WarmCallRefines program stored stronger function declaration code :=
  fun arguments state entryState result bodyState typed bound execution reserved allocation
      memory argumentValues caller callerLocals callerTemps continuation temporary relation
      reservedValid holds =>
    refines arguments state entryState result bodyState typed bound execution reserved allocation
      memory argumentValues caller callerLocals callerTemps continuation temporary relation
      reservedValid (implies reserved allocation memory holds)

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration that reads statics and once cells and calls header-table functions
refines under its closed calls (claim level 1 under the premises `StaticValues.PlacedAt` and
`OnceStatics.Warm` of the caller world).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions, each the function of the table body of its name
over an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or
`UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias
`USize.toBitVec`, or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias
`UInt64.toBitVec` (`Header.ExternLink`), a table `pointers` of statics that passes
`staticTableCheck`, and a table `cells` of entries `(c, type, slot, cell)`, none of whose names is
the declaration of the input (`notOwn`) or is called by the emitter context of the input as a
standard extern (`externs`), none of the names of both tables a name of `links` (`pointersApart`,
`cellsApart`), when the body
`input.code` is certified over the generated callee `ready.callee body` of the declaration for the
top-half primitives with the partial applications at the arities of the declaration, the function
map of the lookup of `links`, the statics `pointers` and the once cells `cells`
(`CalleeBodyReadyWith`), at the runtime `EndToEnd.dispatcher input.program`, then for all source
values `value` whose value at the name of each entry of `cells` has the IR type of the entry
(`GeneratedValueType`), the Clight function `input.function` refines the body over the stored values
of both tables with the values `value` (`StaticValues.storedWithCells`), for every caller world in
which the statics are placed at the signatures of the context of the declaration
(`StaticValues.PlacedAt`, each global holding, at the chunk of the value of its name, a value
related to it: a tagged scalar or a heap address in a `lean_object *` global, or a C scalar)
and the cells are warm (`OnceStatics.Warm`) (`WarmCallRefines`). This covers every ground read,
every scalar ground read and every once read of `EmitC.Direct.closedTermReadName` at every `let`
of the body, in every arm of its `cases`, next to the calls of the linked functions. The
certificate holds over the primitives that read both tables (`CalleeBodyReadyWith.withWarmCells`);
its framed simulation is
`CalleeBodyReadyWith.framedLocatedRecursive` at the root frame of the caller's world, where the
statics are placed, every cell is filled (`RootFrame.OnceFilled.of_warm`) and every read of a name
of a table returns its value (`Primitives.withWarmCells_call_eq`; the name is not the declaration,
so its closed call is the primitive call). The closed calls refine over the lookup of `links`
(`CalleeEntryReady.callsRefine_links`): a linked name has no stored value, so its call is a call of
the source model.
-/
theorem CalleeEntryReady.staticOnceCellsLinkedCallRefinesAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : input.staticTableCheck pointers = true)
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (pointersApart : (pointers.all fun entry => (links.lookup entry.1).isNone) = true)
    (cellsApart : (cells.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false pointers cells false false input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    WarmCallRefines input.program
      ((StaticValues.mk pointers value).storedWithCells
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value))
      (fun reserved allocation memory =>
        (StaticValues.mk pointers value).PlacedAt input.directContext input.program.input reserved
          allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
            input.program.input reserved allocation memory)
      input.function input.declaration input.code := by
  obtain ⟨own, staticExterns⟩ := of_staticTableCheck checked
  have warmReady := CalleeBodyReadyWith.withWarmCells
    (stored := (StaticValues.mk pointers value).storedWithCells
      (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value))
    (fun other otherInfo cName found otherRequired => by
      rcases StaticValues.exists_mem_of_storedWithCells found with
        ⟨_, member⟩ | ⟨_, _, member⟩
      · exact staticExterns _ member otherInfo cName otherRequired
      · obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
        have : entry.1 = other := congrArg Prod.fst same
        subst this
        exact externs entry entryMember otherInfo cName otherRequired)
    (fun other found => by
      rcases StaticValues.exists_mem_of_storedWithCells found with
        ⟨_, member⟩ | ⟨_, _, member⟩
      · exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp pointersApart _ member)
      · obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
        have : entry.1 = other := congrArg Prod.fst same
        subst this
        exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp cellsApart _ entryMember))
    bodyReady
  have refined := ready.callsRefine_links linked (dispatcher input.program) dispatcherIds
    (primitives := (Source.Model.prims.withPartialApply
      (GlobalInfo.ofDecls [input.declaration])).withWarmCells
        ((StaticValues.mk pointers value).storedWithCells
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value)))
    fun name _ _ _ _ isLinked call => by
      have unstored : (StaticValues.mk pointers value).storedWithCells
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value) name = none := by
        cases found : (StaticValues.mk pointers value).storedWithCells
            (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value) name with
        | none => rfl
        | some _ =>
          have unlinked : links.lookup name = none := by
            rcases StaticValues.exists_mem_of_storedWithCells (by rw [found]; rfl) with
              ⟨_, member⟩ | ⟨_, _, member⟩
            · exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp pointersApart _ member)
            · obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
              have : entry.1 = name := congrArg Prod.fst same
              subst this
              exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp cellsApart _ entryMember)
          rw [unlinked] at isLinked
          cases isLinked
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other unstored] at call
      exact call
  have returns := (ready.callee body input.program (dispatcher input.program)).returnTypesReady
  change ReturnTypeReadiness.CodeReady input.directContext input.declaration.type input.code
    at returns
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid premise related casted
  obtain ⟨placed, warm⟩ := premise
  exact (ready.callee body input.program (dispatcher input.program)).callRun_at
    (invariant := fun _ => True) caller callerLocals callerTemps continuation temporary
    (fun _ _ rootAllocation extension => by
      change FramedLocatedRecursiveOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input.code
      exact FramedLocatedRecursive.on _
        (CalleeBodyReadyWith.framedLocatedRecursive rfl rfl (fun _ _ _ _ _ call => call)
          (refined.warm _)
          (fun _ _ => CallsRefineEntries.warm _
            (CallsRefineWith.entries_of_unmapped
              (Header.lookup_eq_none_of_externLinks linked ready.undeclared) refined))
          warmReady returns
          (staticValue := value)
          (placed.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
          (fun entry member => fun call => by
            obtain ⟨name, identifier⟩ := entry
            rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
            · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                (StaticValues.storedWithCells_of_static member) prim
            · rw [List.mem_singleton] at dMember
              subst dMember
              exact absurd named.symm (own _ member))
          (value := value) valueTyped
          (fun member => fun initSymbol =>
            RootFrame.OnceFilled.of_warm
              (warm.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
              (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)
              reservedValid initSymbol)
          (fun entry member => fun call => by
            obtain ⟨name, type, slot, cell⟩ := entry
            rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
            · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                (StaticValues.storedWithCells_of_cell
                  (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)) prim
            · rw [List.mem_singleton] at dMember
              subst dMember
              exact absurd named.symm (notOwn _ member))
          (fun allowed => nomatch allowed) (.true _ _ _)))
    bound
    (SourceStateTyped.of_bindParams
      (ready.callee body input.program (dispatcher input.program)).parameterTypes typed
      (SourceStateTyped.enter _ state) bound)
    trivial execution relation reservedValid
    (related.nonvoid (bindParams_length_eq_of_some bound)
      (ready.callee body input.program (dispatcher input.program)).parameters_length casted)
    casted

/--
**The body of a declaration that reads statics and once cells and calls header-table functions
refines under its closed calls (claim level 1 under the premises `StaticValues.Placed` and
`OnceStatics.Warm` of the caller world).**

`CalleeEntryReady.staticOnceCellsLinkedCallRefinesAt` at a table that passes `groundTableCheck`,
whose names the context of the declaration gives only object signatures
(`objects_of_groundTableCheck`), so that a table placed with tagged scalars or heap addresses is
placed at the signatures of the context (`StaticValues.Placed.placedAt`): under the premises of that
theorem, the Clight function `input.function` refines the body over the stored values of both
tables in every caller world in which the statics are placed (`StaticValues.Placed`) and the cells
are warm (`WarmCallRefines`, `WarmCallRefines.mono`).
-/
theorem CalleeEntryReady.staticOnceCellsLinkedCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (pointersApart : (pointers.all fun entry => (links.lookup entry.1).isNone) = true)
    (cellsApart : (cells.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false pointers cells false false input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    WarmCallRefines input.program
      ((StaticValues.mk pointers value).storedWithCells
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value))
      (fun reserved allocation memory =>
        (StaticValues.mk pointers value).Placed input.program.input reserved allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
            input.program.input reserved allocation memory)
      input.function input.declaration input.code :=
  (ready.staticOnceCellsLinkedCallRefinesAt body links linked
    (objects_of_groundTableCheck checked).1 notOwn externs pointersApart cellsApart bodyReady value
    valueTyped).mono
    fun _ _ _ premise => ⟨premise.1.placedAt (objects_of_groundTableCheck checked).2, premise.2⟩

/--
**The body of a declaration that reads statics and once cells refines under its closed calls
(claim level 1 under the premises `StaticValues.Placed` and `OnceStatics.Warm` of the caller
world).**

`CalleeEntryReady.staticOnceCellsLinkedCallRefines` with no link: for an input whose
`CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a table `pointers` of statics
that passes `groundTableCheck` and a table `cells` of entries `(c, type, slot, cell)`, none of whose
names is the declaration of the input (`notOwn`) or is called by the emitter context of the input as
a standard extern (`externs`), when the body `input.code` is certified over the generated callee
`ready.callee body` of the declaration for the top-half primitives with the partial applications at
the arities of the declaration, the function map with no names, the statics `pointers` and the once
cells `cells` (`CalleeBodyReadyWith`), at the runtime `EndToEnd.dispatcher input.program`, then for
all source values `value` whose value at the name of each entry of `cells` has the IR type of the
entry (`GeneratedValueType`), the Clight function `input.function` refines the body over the stored
values of both tables (`StaticValues.storedWithCells`) in every caller world in which the statics
are placed and the cells are warm (`WarmCallRefines`).
-/
theorem CalleeEntryReady.staticOnceCellsCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers cells false false input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    WarmCallRefines input.program
      ((StaticValues.mk pointers value).storedWithCells
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value))
      (fun reserved allocation memory =>
        (StaticValues.mk pointers value).Placed input.program.input reserved allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
            input.program.input reserved allocation memory)
      input.function input.declaration input.code :=
  ready.staticOnceCellsLinkedCallRefines body [] (Header.externLinks_of_headerLinks
    Header.headerLinks_nil) checked notOwn externs (List.all_eq_true.mpr fun _ _ => rfl)
    (List.all_eq_true.mpr fun _ _ => rfl) bodyReady value valueTyped

/--
**The body of a declaration that reads statics and once cells refines under its closed calls
(claim level 1 under the premises `StaticValues.PlacedAt` and `OnceStatics.Warm` of the caller
world).**

`CalleeEntryReady.staticOnceCellsLinkedCallRefinesAt` with no link: for a table `pointers` of
statics that passes `staticTableCheck` and a table `cells` of once cells as in
`CalleeEntryReady.staticOnceCellsCallRefines`, when the body is certified at both tables with the
function map with no names, the Clight function `input.function` refines the body over the stored
values of both tables in every caller world in which the statics are placed at the signatures of
the context of the declaration (`StaticValues.PlacedAt`) and the cells are warm
(`WarmCallRefines`).
-/
theorem CalleeEntryReady.staticOnceCellsCallRefinesAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : input.staticTableCheck pointers = true)
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers cells false false input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    WarmCallRefines input.program
      ((StaticValues.mk pointers value).storedWithCells
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value))
      (fun reserved allocation memory =>
        (StaticValues.mk pointers value).PlacedAt input.directContext input.program.input reserved
            allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
            input.program.input reserved allocation memory)
      input.function input.declaration input.code :=
  ready.staticOnceCellsLinkedCallRefinesAt body [] (Header.externLinks_of_headerLinks
    Header.headerLinks_nil) checked notOwn externs (List.all_eq_true.mpr fun _ _ => rfl)
    (List.all_eq_true.mpr fun _ _ => rfl) bodyReady value valueTyped

end Closing.Input

end CertiLean.EndToEnd
