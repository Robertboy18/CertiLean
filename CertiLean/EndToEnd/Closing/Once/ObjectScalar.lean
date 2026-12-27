/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Warm.Reach

/-!
# Object once reads whose initializers start with a scalar once read

A closed term of an object type may read a scalar once cell and box it, as in
`some Int8.minValue`: its initializer starts with the scalar once read of the cell, then builds
its result from constructors and boxes. The cold claim of such an initializer is the claim of the
scalar once route (`OnceColdCallRefinesAt`), whose source runs read the cell warm
(`Primitives.withWarmCells`). This file gives the object claim of a body that reads such closed
terms, one depth up, for every program:

* `scalarRead_keepsReach_warm`: the source runs of a body that starts with a warm read of a cell
  that stores a scalar and goes on with a body that `constructorsCheck names []` accepts, over
  warm reads of tagged statics named by `names`, satisfy `KeepsReach`: the read binds a scalar,
  which no constructor takes as an object field, and a box of it is tagged or a new object
  without object fields;
* `Closing.Input.CalleeEntryReady.onceObjectScalarInitCallRefines`: the claim of
  `CalleeEntryReady.onceObjectInitRunsCallRefines` at depth `depth + 1` when the initializer of
  each read has the claim `OnceColdCallRefinesAt` at depth `depth` on a body that starts with
  the read of a cell that stores a scalar, followed by constructors and boxes
  (`InitRunsWith.of_callRefinesAt`, `scalarRead_keepsReach_warm`, `KeepsReach.objectFacts`);
* `OnceInitialWith.of_mixedCellsDefinedCheck`: every claim at the initial memory of the program
  over a table of object cells and of scalar cells with fixed stored values, by the kernel's check
  `OnceStatics.cellsDefinedCheck` at the 64-bit chunk for the object cells and at the slot chunk
  of the stored value for the scalar cells;
* `OnceStatics.stored_eq_of_agree` and `OnceColdCallRefinesAt.of_agree`: the stored values of a
  table, and the claim `OnceColdCallRefinesAt`, at every map of stored values that agrees with the
  map of the claim at the cells of the body and of the table;
* `mixedStored`: the stored values of a table of object cells, at a map of values, and
  of scalar cells, at fixed values;
* `OnceObjectScalarRefines` and `OnceObjectScalarRefines.of_cellsDefinedCheck`: the object claim
  from the initial memory of the program at the mixed stored values of every map whose values at
  the object cells are objects of their IR types, from that claim at every such map;
* `Closing.Input.CalleeEntryReady.onceObjectScalarRefines`: that claim at depth `depth + 1` from
  the scalar claims of the initializers at the fixed stored values of the scalar cells.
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
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- **A warm scalar read followed by constructors keeps constructor values.** For the declaration
`declaration` of a closed term whose body is the `let` of `read`, the call without arguments of
a name `cell` whose stored value in `cells` is a scalar, followed by a body `next` that
`constructorsCheck names []` accepts, when every name of `names` has a tagged stored value in
`cells` and no name read is the name of `declaration`, the source runs of the body in the empty
frame (`Source.Model.enter`), left with the caller's locals, satisfy `KeepsReach`: the read leaves
the state unchanged (`Primitives.withWarmCells_call_eq`) and binds a local outside the names that
`constructorsCheck` tracks, so `constructorsCheck_keeps` applies to `next`. Every table, closed
term and body. -/
theorem scalarRead_keepsReach_warm {cells : Lean.Name → Option SourceValue}
    {declaration : Decl .impure} {names : List Lean.Name}
    (tagged : ∀ name ∈ names,
      (∃ payload, cells name = some (.tagged payload)) ∧ declaration.name ≠ name)
    {read : LetDecl .impure} {cell : Lean.Name} {scalar : CertiLean.Runtime.Scalar}
    (readValue : read.value = .fap cell #[]) (stored : cells cell = some (.scalar scalar))
    (undeclared : declaration.name ≠ cell) {next code : Code .impure}
    (shape : code = .let read next) (checked : constructorsCheck names [] next = true) :
    KeepsReach fun state initialized result => ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells cells).closeCalls [declaration])) .empty
        (Source.Model.enter state) code (.returned result bodyState) ∧
      Source.Model.leave state bodyState = initialized := by
  intro before after result run
  obtain ⟨bodyState, execution, rfl⟩ := run
  subst shape
  obtain ⟨readState, readResult, evaluated, rest⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
  rw [readValue] at evaluated
  have invert :
      ∀ {model : RuntimeModel} {state finalState : model.State} {type : Lean.Expr}
        {arguments : Array (Arg .impure)} {result : model.Value},
        EvalLet model state type (.fap cell arguments) finalState result →
          ∃ values, model.call cell values state finalState result := by
    intro model state finalState type arguments result evaluation
    cases evaluation with
    | fullApply _ calling => exact ⟨_, calling⟩
  obtain ⟨_, call⟩ := invert evaluated
  rcases Source.closedCall_cases call with primitive | ⟨other, otherMember, named, -⟩
  · obtain ⟨rfl, rfl⟩ := CertiLean.Runtime.Primitives.withWarmCells_call_eq stored primitive
    obtain ⟨keeps, reach⟩ := constructorsCheck_keeps rfl rfl
      (withWarmCells_closeCalls_keepsReach fun name member =>
        ⟨(tagged name member).1, fun d declared => by
          obtain rfl := List.mem_singleton.mp declared
          exact (tagged name member).2⟩)
      rest checked (fun _ member => by cases member) rfl
    exact ⟨rfl, keeps, reach⟩
  · obtain rfl := List.mem_singleton.mp otherMember
    exact absurd named undeclared

/-- **A table of object and scalar cells at the initial memory.** For a certify input, a table
whose cells named in `objects` hold objects and whose other cells hold the values `scalars` (the
stored values of the scalar cells, fixed) passes `OnceStatics.cellsDefinedCheck` on the lowered
definitions at the 64-bit chunk of `static lean_object * c;` for the object cells and at the slot
chunk of the stored value for the scalar cells. Then every claim holds at the initial memory of
the program (`OnceInitialWith`): the slot chunk of every value takes at most 64 bits
(`OnceStatics.chunkSize_slotChunk_le`), and at a scalar cell it is the checked chunk, so
`OnceInitialWith.of_cellsDefinedCheck` applies. Every program, table and claim. -/
theorem OnceInitialWith.of_mixedCellsDefinedCheck {input : Closing.Input} {table : OnceStatics}
    {objects : List Lean.Name} {scalars : Lean.Name → SourceValue} {claim : Prop}
    (scalarValues :
      ∀ entry ∈ table.cells, objects.contains entry.1 = false →
        table.value entry.1 = scalars entry.1)
    (checked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions table.cells
        (fun name =>
          if objects.contains name then .int64 else OnceStatics.slotChunk (scalars name)) = true)
    (holds : claim) : OnceInitialWith input.program table claim :=
  OnceInitialWith.of_cellsDefinedCheck
    (fun entry member => by
      by_cases contained : objects.contains entry.1 = true
      · simp only [contained, ↓reduceIte]
        exact OnceStatics.chunkSize_slotChunk_le _
      · have outside := Bool.eq_false_iff.mpr contained
        simp only [outside, Bool.false_eq_true, ↓reduceIte, scalarValues entry member outside]
        exact Nat.le_refl _)
    checked holds

/-- **The stored values of a table depend on its entries only.** Two maps of stored values that
agree at the names of the entries of `cells` give the same stored values over `cells`
(`OnceStatics.stored`). Every table and map. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.stored_eq_of_agree
    {cells : List (Name × Clight.Ident × Clight.Ident)} {value other : Name → SourceValue}
    (agree : ∀ entry ∈ cells, other entry.1 = value entry.1) :
    OnceStatics.stored ⟨cells, other⟩ = OnceStatics.stored ⟨cells, value⟩ := by
  funext name
  unfold OnceStatics.stored
  split
  · rename_i any
    obtain ⟨entry, member, same⟩ := List.any_eq_true.mp any
    obtain rfl := beq_iff_eq.mp same
    exact congrArg some (agree entry member)
  · rfl

/-- **The claim of a once body depends on the stored values of its cells only.** The claim
`OnceColdCallRefinesAt` of a body over the cells `statics` and the table `table` at the stored
values `value` holds at every map `other` that agrees with `value` at the names of the entries of
both lists: the warm reads of the body read the stored values at the names of `statics` only, and
from a caller world at `other`, the caller cells kept at the names of `table` give a caller world
at `value` (`ColdOrWarm` reads them and the stored values at the entries only). Every program,
depth, table, body and map. -/
theorem OnceColdCallRefinesAt.of_agree {program : CheckedProgram} {depth : Nat}
    {statics table : List (Name × Clight.Ident × Clight.Ident)} {value other : Name → SourceValue}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (agreeStatics : ∀ entry ∈ statics, other entry.1 = value entry.1)
    (agreeTable : ∀ entry ∈ table, other entry.1 = value entry.1)
    (claim :
      OnceColdCallRefinesAt program depth ⟨statics, value⟩ ⟨table, value⟩ function declaration
        code) :
    OnceColdCallRefinesAt program depth ⟨statics, other⟩ ⟨table, other⟩ function declaration
      code := by
  have stored := OnceStatics.stored_eq_of_agree agreeStatics
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory cells argumentValues caller callerLocals callerTemps continuation temporary relation
    valid coldOrWarm filled argumentsRelated casted
  rw [stored] at bound execution
  let kept : Name → Option SourceValue := fun name =>
    if table.any (·.1 == name) then cells name else none
  refine claim arguments state entryState result bodyState typed bound execution reserved
    allocation memory kept argumentValues caller callerLocals callerTemps continuation temporary
    relation valid ?_ ?_ argumentsRelated casted
  · intro entry member
    obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, state⟩ :=
      coldOrWarm entry member
    have any : table.any (·.1 == entry.1) = true :=
      List.any_eq_true.mpr ⟨entry, member, beq_self_eq_true _⟩
    have keptEq : kept entry.1 = cells entry.1 := by simp only [kept, any, ↓reduceIte]
    refine ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, ?_⟩
    rw [keptEq]
    dsimp only at state ⊢
    rw [← agreeTable entry member]
    exact state
  · intro name found stored
    simp only [kept] at stored
    split at stored
    · rename_i any
      obtain ⟨entry, member, same⟩ := List.any_eq_true.mp any
      obtain rfl := beq_iff_eq.mp same
      exact (filled _ _ stored).trans (agreeTable entry member)
    · cases stored

/-- The stored values of a table of object cells and scalar cells: the value `value name` at the
name of each entry of `types` (the object cells and their IR types), and the fixed value
`scalars name` at the other names (the scalar cells). -/
def mixedStored (types : List (Name × Lean.Expr)) (scalars value : Name → SourceValue)
    (name : Name) : SourceValue :=
  if (types.map Prod.fst).contains name then value name else scalars name

/-- At the name of an entry of `types`, the mixed stored value is `value`. -/
theorem mixedStored_of_mem {types : List (Name × Lean.Expr)}
    {scalars value : Name → SourceValue} {entry : Name × Lean.Expr} (member : entry ∈ types) :
    mixedStored types scalars value entry.1 = value entry.1 := by
  have contained : (types.map Prod.fst).contains entry.1 = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem member)
  simp only [mixedStored, contained, ↓reduceIte]

/-- At the name of no entry of `types`, the mixed stored value is `scalars`. -/
theorem mixedStored_of_not_contains {types : List (Name × Lean.Expr)}
    {scalars value : Name → SourceValue} {name : Name}
    (outside : (types.map Prod.fst).contains name = false) :
    mixedStored types scalars value name = scalars name := by
  simp only [mixedStored, outside, Bool.false_eq_true, ↓reduceIte]

/-- The object claim of a body at depth `depth` from the initial memory of the program, over a
table of object cells and of scalar cells with fixed stored values: for every map `value` of names
to source values whose value at the name of each entry of `types` is an object of the IR type of
the entry, at the stored values `mixedStored types scalars value` (`value` at the
object cells, `scalars` at the others) the program has an initial memory with a world at its
frontier and a reserved set of valid blocks, related to a source state, in which the cells `table`
are cold or warm with every source cell empty (`OnceInitialWith`), and the claim
`OnceCellsCallRefinesAt program depth` over the cells `statics` of the body and the table `table`
holds there under the initializers `inits` at those stored values. -/
def OnceObjectScalarRefines (program : CheckedProgram) (depth : Nat)
    (types : List (Name × Lean.Expr)) (scalars : Name → SourceValue)
    (statics table : List (Name × Clight.Ident × Clight.Ident))
    (inits : (Name → SourceValue) → Name →
      Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ value : Name → SourceValue,
    (∀ entry ∈ types, GeneratedValueType (value entry.1) entry.2 ∧
      CertiLean.Runtime.Value.IsObject (value entry.1)) →
    OnceInitialWith program ⟨table, mixedStored types scalars value⟩
      (OnceCellsCallRefinesAt program depth
        ⟨statics, mixedStored types scalars value⟩
        ⟨table, mixedStored types scalars value⟩
        (inits (mixedStored types scalars value)) function declaration code)

/-- **The object claim over object and scalar cells from the initial memory.** For a certify
input whose lowered definitions declare the slots and the cells of `table` as the C emitter does
(`OnceStatics.cellsDefinedCheck` at the 64-bit chunk of `static lean_object * c;` for the cells
named in `types` and at the slot chunk of `scalars name` for the others), the claim
`OnceCellsCallRefinesAt` at the mixed stored values of every map whose values at `types` are
objects of their IR types gives `OnceObjectScalarRefines`
(`OnceInitialWith.of_mixedCellsDefinedCheck` at the objects `types.map Prod.fst`). Every program,
table, body and depth. -/
theorem OnceObjectScalarRefines.of_cellsDefinedCheck {input : Closing.Input} {depth : Nat}
    {types : List (Name × Lean.Expr)} {scalars : Name → SourceValue}
    {statics table : List (Name × Clight.Ident × Clight.Ident)}
    {inits : (Name → SourceValue) → Name →
      Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (checked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions table
        (fun name =>
          if (types.map Prod.fst).contains name then .int64
          else OnceStatics.slotChunk (scalars name)) = true)
    (claim : ∀ value : Name → SourceValue,
      (∀ entry ∈ types, GeneratedValueType (value entry.1) entry.2 ∧
        CertiLean.Runtime.Value.IsObject (value entry.1)) →
      OnceCellsCallRefinesAt input.program depth
        ⟨statics, mixedStored types scalars value⟩
        ⟨table, mixedStored types scalars value⟩
        (inits (mixedStored types scalars value)) function declaration code) :
    OnceObjectScalarRefines input.program depth types scalars statics table inits function
      declaration code :=
  fun value facts =>
    OnceInitialWith.of_mixedCellsDefinedCheck (objects := types.map Prod.fst)
      (fun _ _ outside => mixedStored_of_not_contains outside) checked
      (claim value facts)

namespace Closing.Input

variable {input : Input}

/--
**The object claim one depth up from the scalar claims of the initializers.** The claim of
`CalleeEntryReady.onceObjectInitRunsCallRefines` at depth `depth + 1` when the initializer of each
read `read` is the generated function, without parameters, of a declaration `initDecl read`
without parameters whose body `initCode read` is the `let` of `initRead read`, the call without
arguments of the cell `initCell read`, followed by `initNext read`, and whose scalar claim
`OnceColdCallRefinesAt` at depth `depth` over its cells `initCells read` and the table
`⟨inner read, value⟩` holds. The stored value of `initCell read` in the table of its cells is a
scalar, the declaration is not named `initCell read`, `initNext read` is built from constructors
and boxes (`constructorsCheck [] []`) and the IR type of the read is lowered to an object pointer.
The source run of the read is the run of `initCode read` over the warm reads of the stored values
of its cells: `InitRunsWith.of_callRefinesAt` gives its run premise, `scalarRead_keepsReach_warm`
and `KeepsReach.objectFacts` its result premise. Every program, chain of reads and initializer.
-/
theorem CalleeEntryReady.onceObjectScalarInitCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    (reads : List (ObjectColdRead input)) {next : Code .impure}
    (inner : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = reads.foldr (fun read next => .let read.declaration next) next)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (ownApart :
      ∀ read ∈ reads, ∀ entry ∈ inner read,
        ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) entry)
    (apart :
      reads.Pairwise (fun first second =>
        ScalarColdRead.EntriesApart (first.name, first.slot, first.cell)
            (second.name, second.slot, second.cell) ∧
          (∀ later ∈ inner second,
            ScalarColdRead.EntriesApart (first.name, first.slot, first.cell) later) ∧
          ∀ earlier ∈ inner first,
            ScalarColdRead.EntriesApart earlier (second.name, second.slot, second.cell) ∧
              ∀ later ∈ inner second, ScalarColdRead.EntriesApart earlier later))
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (value : Name → SourceValue)
    (valueFacts :
      ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type ∧
        CertiLean.Runtime.Value.IsObject (value read.name))
    (initDecl : ObjectColdRead input → Decl .impure)
    (initCode : ObjectColdRead input → Code .impure)
    (initRead : ObjectColdRead input → LetDecl .impure)
    (initCell : ObjectColdRead input → Name)
    (initNext : ObjectColdRead input → Code .impure)
    (initCells : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    (initFound :
      ∀ read ∈ reads,
        inits read.name = some (fun state initialized result => ∃ bodyState,
          Exec (CertiLean.Runtime.model
              ((Source.Model.prims.withWarmCells
                  (OnceStatics.stored ⟨initCells read, value⟩)).closeCalls [initDecl read]))
            .empty (Source.Model.enter state) (initCode read) (.returned result bodyState) ∧
          Source.Model.leave state bodyState = initialized))
    (initsAt : ∀ name, (inits name).isSome = true → ∃ read ∈ reads, read.name = name)
    (parameters : ∀ read ∈ reads, read.initFunction.parameters = [])
    (noParams : ∀ read ∈ reads, (initDecl read).params.toList = [])
    (initClaims :
      ∀ read ∈ reads,
        OnceColdCallRefinesAt input.program depth ⟨initCells read, value⟩ ⟨inner read, value⟩
          read.initFunction (initDecl read) (initCode read))
    (initShape : ∀ read ∈ reads, initCode read = .let (initRead read) (initNext read))
    (readValue : ∀ read ∈ reads, (initRead read).value = .fap (initCell read) #[])
    (scalarStored :
      ∀ read ∈ reads, ∃ scalar,
        OnceStatics.stored ⟨initCells read, value⟩ (initCell read) = some (.scalar scalar))
    (fresh : ∀ read ∈ reads, (initDecl read).name ≠ initCell read)
    (checked : ∀ read ∈ reads, constructorsCheck [] [] (initNext read) = true)
    (object :
      ∀ read ∈ reads,
        Direct.ofImpureType read.declaration.type = .ok Surface.CType.leanObjectPointer) :
    OnceCellsCallRefinesAt input.program (depth + 1)
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)), value⟩
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)) ++ reads.flatMap inner, value⟩
      inits input.function input.declaration input.code :=
  ready.onceObjectInitRunsCallRefines body links linked reads inner shape unlinked ownApart apart
    bodyReady value valueFacts
    (fun read state initialized result => ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells
              (OnceStatics.stored ⟨initCells read, value⟩)).closeCalls [initDecl read]))
        .empty (Source.Model.enter state) (initCode read) (.returned result bodyState) ∧
      Source.Model.leave state bodyState = initialized)
    initFound initsAt
    (fun read member =>
      InitRunsWith.of_callRefinesAt (parameters read member) (noParams read member)
        (initClaims read member))
    (fun read member =>
      KeepsReach.objectFacts
        (scalarRead_keepsReach_warm (declaration := initDecl read) (names := [])
          (fun _ found => by cases found) (readValue read member)
          (scalarStored read member).choose_spec (fresh read member) (initShape read member)
          (checked read member))
        (object read member))

/--
**The object claim over object and scalar cells, from the scalar claims of the initializers.**
The claim `OnceObjectScalarRefines` at depth `depth + 1` of a body whose object once reads `reads`
(their names and IR types in `types`) have initializers that start with the read of a scalar once
cell, as in `CalleeEntryReady.onceObjectScalarInitCallRefines`, when the scalar claim
`OnceColdCallRefinesAt` of each initializer holds at depth `depth` at the fixed stored values
`scalars`, no cell of an initializer and no cell of `inner` is named in `types`, and the lowered
definitions declare the cells of the table as the C emitter does (64-bit slots for the cells named
in `types`, the slot chunk of `scalars name` for the others). At every map `value` whose values at
`types` are objects of their IR types, the stored values `mixedStored types scalars value` agree
with `scalars` at the cells of the initializers (`OnceColdCallRefinesAt.of_agree`,
`OnceStatics.stored_eq_of_agree`) and with `value` at the reads (`mixedStored_of_mem`), so
`CalleeEntryReady.onceObjectScalarInitCallRefines` applies there and
`OnceObjectScalarRefines.of_cellsDefinedCheck` concludes. Every program, chain of reads and
initializer.
-/
theorem CalleeEntryReady.onceObjectScalarRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    (reads : List (ObjectColdRead input)) {next : Code .impure}
    (inner : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = reads.foldr (fun read next => .let read.declaration next) next)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (ownApart :
      ∀ read ∈ reads, ∀ entry ∈ inner read,
        ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) entry)
    (apart :
      reads.Pairwise (fun first second =>
        ScalarColdRead.EntriesApart (first.name, first.slot, first.cell)
            (second.name, second.slot, second.cell) ∧
          (∀ later ∈ inner second,
            ScalarColdRead.EntriesApart (first.name, first.slot, first.cell) later) ∧
          ∀ earlier ∈ inner first,
            ScalarColdRead.EntriesApart earlier (second.name, second.slot, second.cell) ∧
              ∀ later ∈ inner second, ScalarColdRead.EntriesApart earlier later))
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (types : List (Name × Lean.Expr)) (scalars : Name → SourceValue)
    (typesAt : ∀ read ∈ reads, (read.name, read.declaration.type) ∈ types)
    (initDecl : ObjectColdRead input → Decl .impure)
    (initCode : ObjectColdRead input → Code .impure)
    (initRead : ObjectColdRead input → LetDecl .impure)
    (initCell : ObjectColdRead input → Name)
    (initNext : ObjectColdRead input → Code .impure)
    (initCells : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (inits : (Name → SourceValue) → Name →
      Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (initFound :
      ∀ value : Name → SourceValue, ∀ read ∈ reads,
        inits value read.name = some (fun state initialized result => ∃ bodyState,
          Exec (CertiLean.Runtime.model
              ((Source.Model.prims.withWarmCells
                  (OnceStatics.stored ⟨initCells read, value⟩)).closeCalls [initDecl read]))
            .empty (Source.Model.enter state) (initCode read) (.returned result bodyState) ∧
          Source.Model.leave state bodyState = initialized))
    (initsAt :
      ∀ value : Name → SourceValue, ∀ name, (inits value name).isSome = true →
        ∃ read ∈ reads, read.name = name)
    (parameters : ∀ read ∈ reads, read.initFunction.parameters = [])
    (noParams : ∀ read ∈ reads, (initDecl read).params.toList = [])
    (initClaims :
      ∀ read ∈ reads,
        OnceColdCallRefinesAt input.program depth ⟨initCells read, scalars⟩
          ⟨inner read, scalars⟩ read.initFunction (initDecl read) (initCode read))
    (cellsOutside :
      ∀ read ∈ reads, ∀ entry ∈ initCells read, (types.map Prod.fst).contains entry.1 = false)
    (innerOutside :
      ∀ read ∈ reads, ∀ entry ∈ inner read, (types.map Prod.fst).contains entry.1 = false)
    (initShape : ∀ read ∈ reads, initCode read = .let (initRead read) (initNext read))
    (readValue : ∀ read ∈ reads, (initRead read).value = .fap (initCell read) #[])
    (scalarStored :
      ∀ read ∈ reads, ∃ scalar,
        OnceStatics.stored ⟨initCells read, scalars⟩ (initCell read) = some (.scalar scalar))
    (fresh : ∀ read ∈ reads, (initDecl read).name ≠ initCell read)
    (checked : ∀ read ∈ reads, constructorsCheck [] [] (initNext read) = true)
    (object :
      ∀ read ∈ reads,
        Direct.ofImpureType read.declaration.type = .ok Surface.CType.leanObjectPointer)
    (cellsChecked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
        (reads.map (fun read => (read.name, read.slot, read.cell)) ++ reads.flatMap inner)
        (fun name =>
          if (types.map Prod.fst).contains name then .int64
          else OnceStatics.slotChunk (scalars name)) = true) :
    OnceObjectScalarRefines input.program (depth + 1) types scalars
      (reads.map (fun read => (read.name, read.slot, read.cell)))
      (reads.map (fun read => (read.name, read.slot, read.cell)) ++ reads.flatMap inner)
      inits input.function input.declaration input.code :=
  OnceObjectScalarRefines.of_cellsDefinedCheck cellsChecked fun value facts =>
    have cellsAgree (read : ObjectColdRead input) (member : read ∈ reads) :
        ∀ entry ∈ initCells read, mixedStored types scalars value entry.1 = scalars entry.1 :=
      fun entry within => mixedStored_of_not_contains (cellsOutside read member entry within)
    ready.onceObjectScalarInitCallRefines body links linked reads inner shape unlinked ownApart
      apart bodyReady (mixedStored types scalars value)
      (fun read member => by
        rw [mixedStored_of_mem (typesAt read member)]
        exact facts _ (typesAt read member))
      initDecl initCode initRead initCell initNext initCells (initFound _) (initsAt _) parameters
      noParams
      (fun read member =>
        OnceColdCallRefinesAt.of_agree (cellsAgree read member)
          (fun entry within => mixedStored_of_not_contains (innerOutside read member entry within))
          (initClaims read member))
      initShape readValue
      (fun read member =>
        have stored := OnceStatics.stored_eq_of_agree (cellsAgree read member)
        ⟨(scalarStored read member).choose,
          (congrFun stored _).trans (scalarStored read member).choose_spec⟩)
      fresh checked object

end Closing.Input

end CertiLean.EndToEnd
