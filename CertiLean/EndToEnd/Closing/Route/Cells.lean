/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.InitReadLet
public import CertiLean.EndToEnd.Closing.Warm.Tables
public import CertiLean.Simulation.Concrete.Heap.Covered.Keeping
public import CertiLean.Simulation.Concrete.Heap.ModelKeeping
public import CertiLean.Simulation.Concrete.Heap.TableKeeping
public import CertiLean.Tactic.Certify.Route.Mark

/-!
# Initializer calls and publication of their results

A counted body that reads closed terms runs from the memories where the once cells of these terms
are warm. This file reaches such memories: the initializers of the cells run one after another, and
each result fills its cell. The facts that the body needs stay true: the state relation, the counts
and the tie (`TieHeld`).

* `CellReady.run` calls the nullary initializer from a world containing its dependencies.
* `RouteTie.fillResult` carries the tie through the reserved stores and the mark step for both
  direct assignment (`RouteTie.assignConstant`) and once publication (`RouteTie.fillCell`).
* `RouteTie.fillCell`: a cold once cell can be filled with every value. The stores of the cold read
  exist, the facts hold after them, the cell is warm, and every reserved block outside the cell is
  unchanged.
* `CellUnit`: the initializer of a cell in the source, with its module and the closed terms that it
  reads. `CellInitializer`: it is a function of the program.
* `InitializersRun`: the initializers run in the source, one after another.
  `InitializersCalled`: they run in C, and the stores of the cold read fill the cells.
* `CellReady`, `CellsReady`: each initializer refines its source body while the cells before it are
  warm. `delFreeCheck` is a check of one of its parts, that no body has a `del`.
* `RouteTie.markReady`: the walk of `lean_mark_persistent` can mark every object that an initializer
  makes. The premise is a set of switches of the tie (`RouteNeeds.MarksAll`), and no condition on the
  objects.
* `InitializersRun.called`: **if the initializers run in the source, they run in C**, from every
  memory where the cells are cold, for every program. After them every cell is warm with its value.
* `Closing.TablesWarm.subset`: warm tables stay warm with fewer members, statics and cells.

`RouteTie.reenter` gives the tie of the filled world with this world as the entry, so a call may
follow.

All results hold for every program, need, code map, world, memory and framed ghost.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {input : Clight.ProgramInput} {projectionIds : ProjectionHeaderClight.Identifiers}
  {reserved : Block → Prop} {room : Nat} {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- Store the initializer's result and mark it if it is an object. The store also covers the
case where the result already points to persistent data. -/
def ConstantStores (input : Clight.ProgramInput) (value : SourceValue) (target : Value)
    (slot : Block) (memory filled : Memory.State) : Prop :=
  ∃ stored, memory.store (OnceStatics.slotChunk value) slot 0 target = some stored ∧
    MarkCellMemory input value target stored filled

/-- Fill a slot after the initializer returns. Both a direct store and a cold once publication
use reserved stores and the same mark step. The action describes the stores specific to the slot. -/
theorem RouteTie.fillResult (framed : ghost.Framed) {later : CertiLean.Runtime.State}
    {value : SourceValue} {target : Value} {post : Memory.State → Prop}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (related : allocation.ValueRelation value target)
    (ready : need.MarkReady input allocation [value] state)
    (mark : CertiLean.Runtime.MarkCell value state later)
    (action : ∀ good : CertiLean.Runtime.State → Memory.State → Prop, good state memory →
      (∀ ⦃state before after chunk block offset word⦄, reserved block → good state before →
        before.store chunk block offset word = some after → good state after) →
      (∀ ⦃stored⦄, good state stored → ∃ marked,
        MarkCellMemory input value target stored marked ∧ good later marked ∧
          stored.PreservesReservedBlocks reserved marked) →
      ∃ filled, good later filled ∧ post filled) :
    ∃ filled, TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation later filled ∧ post filled := by
  refine action (TieHeld projectionIds reserved room
      (RouteTie need code strings ghost.headed entry) allocation) held
    (fun _ _ _ _ _ _ _ inside tied store =>
      tied.storeReserved (step (projectionIds := projectionIds) framed.headed).jump inside store) ?_
  intro stored tied
  cases value with
  | scalar scalar =>
      obtain rfl : later = state := mark
      exact ⟨stored, rfl, tied, .refl _ _⟩
  | tagged | heap => exact markPersistent framed tied ready related mark

/-- A writable reserved global takes the returned word. Marking preserves the tie, the word in
the global and every other reserved block. -/
theorem RouteTie.assignConstant (framed : ghost.Framed) {later : CertiLean.Runtime.State}
    {slot : Block} {value : SourceValue} {target : Value}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (inside : reserved slot)
    (writable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (related : allocation.ValueRelation value target)
    (ready : need.MarkReady input allocation [value] state)
    (mark : CertiLean.Runtime.MarkCell value state later) :
    ∃ filled,
      TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
        allocation later filled ∧
      ConstantStores input value target slot memory filled ∧
      filled.load (OnceStatics.slotChunk value) slot 0 = some target ∧
      memory.PreservesReservedBlocks (fun block => reserved block ∧ block ≠ slot) filled := by
  refine fillResult framed held related ready mark ?_
  intro good initial keeps walk
  obtain ⟨stored, store⟩ := memory.store_exists_of_validAccess _ _ _ target writable
  obtain ⟨filled, marked, after, kept⟩ := walk (keeps inside initial store)
  refine ⟨filled, after, ⟨stored, store, marked⟩, ?_,
    ⟨?_, fun block other => ?_⟩⟩
  · rw [← (kept.agrees slot inside).load, Memory.State.load_store_same store,
      OnceStatics.decode_encode_slotChunk related.representation]
  · exact (Memory.State.nextBlock_store store) ▸ kept.frontierMonotone
  · exact (Memory.State.store_agreesAt_of_ne other.2 store).trans (kept.agrees block other.1)

/-- The step of the cold read (`Runtime.MarkCell`) keeps every persistent value persistent. -/
theorem _root_.CertiLean.Runtime.MarkCell.preserves_persistent {value other : SourceValue}
    {state later : CertiLean.Runtime.State} (mark : CertiLean.Runtime.MarkCell value state later)
    (persistent : state.Persistent other) : later.Persistent other := by
  cases value with
  | scalar =>
      obtain rfl : later = state := mark
      exact persistent
  | tagged | heap =>
      exact CertiLean.Runtime.MarkPersistentRun.preserves_persistent mark persistent

/-- A source publication rule paired with the actual stores and loads it
performs. The proof of the memory walk must preserve the tie and all
reserved blocks for every held heap. -/
structure CellWalk (need : RouteConfig) where
  source : SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  memory : Clight.ProgramInput → SourceValue → Value → Memory.State → Memory.State → Prop
  preserves : ∀ {v x s t}, source v s t → s.Persistent x → t.Persistent x
  walk : ∀ {input : Clight.ProgramInput} {projectionIds : ProjectionHeaderClight.Identifiers}
      {reserved : Block → Prop} {room : Nat} {code : Name → Value} {strings : Prop}
      {ghost : MpzGhost} {entry allocation : BlockAllocation}
      {state later : CertiLean.Runtime.State} {initial : Memory.State}
      {value : SourceValue} {target : Value},
    ghost.Framed →
    TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state initial →
    need.MarkReady input allocation [value] state →
    allocation.ValueRelation value target → source value state later →
    ∃ marked, memory input value target initial marked ∧
      TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
        allocation later marked ∧ initial.PreservesReservedBlocks reserved marked

/-- The usual cold-cell marking rules supply such a walk. -/
def CellWalk.ordinary (need : RouteConfig) : CellWalk need where
  source := CertiLean.Runtime.MarkCell
  memory := MarkCellMemory
  preserves := fun h => h.preserves_persistent
  walk := by
    intro _ _ _ _ _ _ _ _ _ state later _ value _ framed held ready related mark
    cases value with
    | scalar =>
      obtain rfl : later = state := mark
      exact ⟨_, rfl, held, .refl _ _⟩
    | tagged | heap => exact RouteTie.markPersistent framed held ready related mark

/-- Publish the result with a proved memory walk. -/
theorem CellWalk.fillCell (method : CellWalk need) (framed : ghost.Framed) {later : CertiLean.Runtime.State} {name : Name}
    {slotIdent cellIdent : Clight.Ident} {value : SourceValue} {target : Value}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (cold : (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).ColdOrWarm input
      (fun _ => none) reserved allocation memory)
    (related : allocation.ValueRelation value target)
    (ready : need.MarkReady input allocation [value] state)
    (mark : method.source value state later) :
    ∃ slot cell filled, (Global.ofProgram input).findSymbol slotIdent = some slot ∧
      (Global.ofProgram input).findSymbol cellIdent = some cell ∧
        OnceStatics.FillStoresWith (method.memory input value target) value target slot cell
          memory filled ∧
          TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
            allocation later filled ∧
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
            allocation filled ∧ OnceCellUnlocked filled cell ∧
          memory.PreservesReservedBlocks
            ((OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).OutsideCells input
              reserved) filled := by
  obtain ⟨slot, cell, filled, slotSymbol, cellSymbol, stores, after, warm, unlocked, preserved⟩ :=
    cold.exists_fillWith (method.memory input value target)
      (good := TieHeld projectionIds reserved room
        (RouteTie need code strings ghost.headed entry) allocation)
      (later := later) related held
      (fun _ _ _ _ _ _ _ inside tied store =>
        tied.storeReserved (RouteTie.step (projectionIds := projectionIds) framed.headed).jump
          inside store)
      (fun _ tied => method.walk framed tied ready related mark)
  exact ⟨slot, cell, filled, slotSymbol, cellSymbol, stores, after, warm, unlocked,
    preserved.mono fun block outside => ⟨outside.1,
      fun same => (outside.2 _ List.mem_cons_self).1 (same ▸ slotSymbol),
      fun same => (outside.2 _ List.mem_cons_self).2 (same ▸ cellSymbol)⟩⟩

/-- **A cold once cell can be filled with every value under the tie of a counted body.** Let the
cell of `(name, slotIdent, cellIdent)` be cold in `memory`, let `target` be the word of `value`,
and let the source step of the cold read end in `later` (`Runtime.MarkCell`: the marks of
`lean_mark_persistent` for an object, no change for a scalar). Let the walk be able to mark every
object that it visits (`RouteNeeds.MarkReady`, which holds of every scalar and tagged word). Then
the stores of the cold read after its initializer exist (`OnceStatics.FillStores`). After them the
state relation, the counts and the tie hold at `later`, the cell is warm with `value` and
unlocked, and every reserved block outside the slot and the cell is unchanged. -/
theorem RouteTie.fillCell (framed : ghost.Framed) {later : CertiLean.Runtime.State} {name : Name}
    {slotIdent cellIdent : Clight.Ident} {value : SourceValue} {target : Value}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (cold : (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).ColdOrWarm input
      (fun _ => none) reserved allocation memory)
    (related : allocation.ValueRelation value target)
    (ready : need.MarkReady input allocation [value] state)
    (mark : CertiLean.Runtime.MarkCell value state later) :
    ∃ slot cell filled, (Global.ofProgram input).findSymbol slotIdent = some slot ∧
      (Global.ofProgram input).findSymbol cellIdent = some cell ∧
        OnceStatics.FillStores input value target slot cell memory filled ∧
          TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
            allocation later filled ∧
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
            allocation filled ∧ OnceCellUnlocked filled cell ∧
          memory.PreservesReservedBlocks
            ((OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).OutsideCells input
              reserved) filled :=
  (CellWalk.ordinary need).fillCell framed held cold related ready mark

/-! ## A list of cells -/

/-- A table of statics that is placed at the signatures of a direct context stays placed in every
later world and in every memory that agrees at the blocks of its symbols. -/
theorem StaticValues.PlacedAt.transport_of_agrees {context : Direct.Context}
    {statics : StaticValues} {later : BlockAllocation} {final : Memory.State}
    (placed : statics.PlacedAt context input reserved allocation memory)
    (extension : allocation.Extends later)
    (agrees : ∀ static ∈ statics.pointers, ∀ block,
      (Global.ofProgram input).findSymbol static.2 = some block → reserved block →
        memory.AgreesAt final block) :
    statics.PlacedAt context input reserved later final := by
  intro static member
  obtain ⟨block, word, symbol, inside, typed, load, related⟩ := placed static member
  exact ⟨block, word, symbol, inside, typed,
    ((agrees static member block symbol inside).load _ _).symm.trans load,
    related.transport extension⟩

/-- A table whose source cells hold the stored values is warm. -/
theorem OnceStatics.ColdOrWarm.warm {statics : OnceStatics}
    (filled : statics.ColdOrWarm input (fun name => some (statics.value name)) reserved allocation
      memory) : statics.Warm input reserved allocation memory := by
  intro cell member
  obtain ⟨slot, state, slotSymbol, slotReserved, stateSymbol, stateReserved, -,
    ⟨empty, -⟩ | ⟨stored, target, found, one, load, related⟩⟩ := filled cell member
  · cases empty
  · obtain rfl : statics.value cell.1 = stored := Option.some.inj found
    exact ⟨slot, state, target, slotSymbol, slotReserved, stateSymbol, stateReserved, one, load,
      related⟩

/-- **The initializer of a once cell.** The function `function` of `program` at the identifier that
`inits` lists for the closed term of `cell` has no parameter, and `code` is the body of this closed
term in `declarations`, which also has the module `P` that the body calls. -/
structure CellInitializer (program : CheckedProgram) (declarations P : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (cell : Name × Expr × Clight.Ident × Clight.Ident)
    (function : Clight.Function) (code : Code .impure) : Prop where
  defined : ∃ init, (cell.1, init) ∈ inits ∧
    (init, .function (.internal function)) ∈ program.input.definitions
  parameters : function.parameters = []
  recorded : ∃ declaration ∈ declarations, declaration.name = cell.1 ∧
    declaration.value = .code code
  calls : ∀ declaration ∈ P, declaration ∈ declarations

/-- **The initializer of a once cell in the source**: the closed term `cell` with its type and its
identifiers, the body `code` of this closed term, the declarations `calls` of the module that it
calls, and the closed terms that they read, the statics `pointers` and the once cells `cells`. At
`externs = .tables gives` the source model of the module has the calls of the tables of standard externs, with
`smallTags` a `cases` of it reads only tags below `2 ^ 32`. -/
structure CellUnit where
  /-- The closed term. -/
  cell : Name × Expr × Clight.Ident × Clight.Ident
  /-- Its body. -/
  code : Code .impure
  /-- The declarations of its module. -/
  calls : List (Decl .impure)
  /-- The statics that the module reads. -/
  pointers : List (Name × Clight.Ident)
  /-- The once cells that the module reads. -/
  cells : List (Name × Expr × Clight.Ident × Clight.Ident)
  /-- Whether the module calls the tables of standard externs (`Primitives.withTables`), and the
  answers of its foreign calls. -/
  externs : Source.Model.Externs := .none
  /-- Whether a `cases` of the module reads only tags below `2 ^ 32` (`Primitives.smallTags`). -/
  smallTags : Bool := false

/-- **The initializers of a list of once cells run in the source, one after another**, from the state
`state` to `final`, with the values `value`. For each cell in turn:

* `source`: the body of its closed term returns the value of the cell, in the calls of its module,
  where the closed terms that it reads have their values;
* `mark`: the source step of the cold read (`Runtime.MarkCell`) leads from there to `marked`;
* `rest`: the later initializers run from `marked`. -/
inductive InitializersRun (value : Name → SourceValue) :
    List CellUnit → CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  | nil {state : CertiLean.Runtime.State} : InitializersRun value [] state state
  | cons {unit : CellUnit} {later : List CellUnit}
      {state last marked final : CertiLean.Runtime.State}
      (source : Exec (CertiLean.Runtime.model
          (((Source.Model.routePrims unit.externs unit.smallTags).withWarmCells
            (Closing.tablesStored unit.pointers unit.cells value)).closeCalls unit.calls)) .empty
        (Source.Model.enter state) unit.code (.returned (value unit.cell.1) last))
      (mark : CertiLean.Runtime.MarkCell (value unit.cell.1) (Source.Model.leave state last) marked)
      (rest : InitializersRun value later marked final) :
      InitializersRun value (unit :: later) state final

/-- **The initializers of a list of once cells run in C, one after another**, from the memory `memory`
to `final`, with the source values `value`. For each cell in turn:

* `named`, `defined`: `inits` lists the identifier `init` for the closed term, and `function` is the
  function of `program` at this identifier;
* `returns`: the call of `function` without arguments returns the word `target` in `middle`;
* `slotSymbol`, `stateSymbol`, `stores`: the stores of the cold read fill the cell with this word
  (`OnceStatics.FillStores`), which leads to `last`;
* `rest`: the later initializers run from `last`.

No lock is taken while an initializer runs, so this is not a call of `lean_obj_once_cold`. -/
inductive InitializersCalled (program : CheckedProgram) (runtime : Runtime.Interface)
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → Memory.State → Memory.State → Prop
  | nil {memory : Memory.State} : InitializersCalled program runtime inits value [] memory memory
  | cons {cell : Name × Expr × Clight.Ident × Clight.Ident}
      {later : List (Name × Expr × Clight.Ident × Clight.Ident)} {init : Clight.Ident}
      {function : Clight.Function} {target : Value} {slot state : Block}
      {memory middle last final : Memory.State}
      {traces : List (clightModel program runtime).Trace}
      (named : (cell.1, init) ∈ inits)
      (defined : (init, .function (.internal function)) ∈ program.input.definitions)
      (returns : ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some .one) function (ClightSemantics.emptyLocalEnvironment _)
            (ClightSemantics.emptyTempEnvironment _) .stop) memory)
        traces
        (.executing function .skip .stop (ClightSemantics.emptyLocalEnvironment _)
          ((ClightSemantics.emptyTempEnvironment _).set .one target) middle))
      (slotSymbol : (Global.ofProgram program.input).findSymbol cell.2.2.1 = some slot)
      (stateSymbol : (Global.ofProgram program.input).findSymbol cell.2.2.2 = some state)
      (stores : OnceStatics.FillStores program.input (value cell.1) target slot state middle last)
      (rest : InitializersCalled program runtime inits value later last final) :
      InitializersCalled program runtime inits value (cell :: later) memory final

/-- The first cell uses the specified walk. The subsequent cells here
use ordinary publication. An ordered launch composes these single steps. -/
inductive CellWalk.Called (method : CellWalk need) (program : CheckedProgram) (runtime : Runtime.Interface)
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → Memory.State → Memory.State → Prop
  | nil {memory : Memory.State} : CellWalk.Called method program runtime inits value [] memory memory
  | cons {cell : Name × Expr × Clight.Ident × Clight.Ident}
      {later : List (Name × Expr × Clight.Ident × Clight.Ident)} {init : Clight.Ident}
      {function : Clight.Function} {target : Value} {slot state : Block}
      {memory middle last final : Memory.State}
      {traces : List (clightModel program runtime).Trace}
      (named : (cell.1, init) ∈ inits)
      (defined : (init, .function (.internal function)) ∈ program.input.definitions)
      (returns : ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some .one) function (ClightSemantics.emptyLocalEnvironment _)
            (ClightSemantics.emptyTempEnvironment _) .stop) memory)
        traces
        (.executing function .skip .stop (ClightSemantics.emptyLocalEnvironment _)
          ((ClightSemantics.emptyTempEnvironment _).set .one target) middle))
      (slotSymbol : (Global.ofProgram program.input).findSymbol cell.2.2.1 = some slot)
      (stateSymbol : (Global.ofProgram program.input).findSymbol cell.2.2.2 = some state)
      (stores : OnceStatics.FillStoresWith (method.memory program.input (value cell.1) target)
        (value cell.1) target slot state middle last)
      (rest : InitializersCalled program runtime inits value later last final) :
      CellWalk.Called method program runtime inits value (cell :: later) memory final

/-- Extra source checks do not change the sequence of ordinary stores. -/
theorem CellWalk.Called.project {method : CellWalk need}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {inits : List (Name × Clight.Ident)} {value : Name → SourceValue}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {last : Memory.State}
    (h : method.Called program runtime inits value cells memory last)
    (same : method.memory = MarkCellMemory) :
    InitializersCalled program runtime inits value cells memory last := by
  cases h with
  | nil => exact .nil
  | cons named defined returns slot cell stores later =>
    rw [same] at stores
    exact .cons named defined returns slot cell stores later

/-- At the ordinary walk this is the existing call trace. -/
theorem CellWalk.Called.ordinary {program : CheckedProgram} {runtime : Runtime.Interface}
    {inits : List (Name × Clight.Ident)} {value : Name → SourceValue}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {last : Memory.State}
    (h : (CellWalk.ordinary need).Called program runtime inits value cells memory last) :
    InitializersCalled program runtime inits value cells memory last :=
  h.project rfl

/-- The table of once cells of a list of cells with their types. -/
abbrev cellTable (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (value : Name → SourceValue) : OnceStatics :=
  ⟨cells.map fun cell => (cell.1, cell.2.2), value⟩

/-- **No body of `codes` has a `del`** (`DelFree`), also in the bodies of its join points and in its
alternatives: a walk of at most `fuel` nodes, which fails when there are more. -/
def _root_.CertiLean.delFreeCheck : Nat → List (Code .impure) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, code :: rest =>
      match code with
      | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next
      | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next =>
          delFreeCheck fuel (next :: rest)
      | .jp declaration next => delFreeCheck fuel (declaration.value :: next :: rest)
      | .cases cases => delFreeCheck fuel (cases.alts.toList.map (·.getCode) ++ rest)
      | .jmp _ _ | .return _ | .unreach _ => delFreeCheck fuel rest
      | _ => false

/-- The check `delFreeCheck` is sound, for every list of bodies and at every bound. -/
theorem _root_.CertiLean.DelFree.of_check {fuel : Nat} : ∀ {codes : List (Code .impure)},
    delFreeCheck fuel codes = true → ∀ code ∈ codes, DelFree code := by
  induction fuel with
  | zero =>
      intro codes checked code member
      cases codes with
      | nil => cases member
      | cons => cases checked
  | succ fuel ih =>
      intro codes checked code member
      cases codes with
      | nil => cases member
      | cons first rest =>
          have one : ∀ {next : Code .impure}, delFreeCheck fuel (next :: rest) = true →
              DelFree next ∧ ∀ other ∈ rest, DelFree other := fun checked =>
            ⟨ih checked _ List.mem_cons_self, fun other inside =>
              ih checked other (List.mem_cons_of_mem _ inside)⟩
          suffices both : DelFree first ∧ ∀ other ∈ rest, DelFree other by
            rcases List.mem_cons.mp member with rfl | inside
            · exact both.1
            · exact both.2 code inside
          unfold delFreeCheck at checked
          cases first with
          | jp declaration next =>
              have all := ih checked
              exact ⟨.jp (all _ List.mem_cons_self)
                (all _ (List.mem_cons_of_mem _ List.mem_cons_self)), fun other inside =>
                  all other (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside))⟩
          | cases cases =>
              have all := ih checked
              exact ⟨.cases fun alternative inside =>
                  all _ (List.mem_append_left _ (List.mem_map_of_mem inside)), fun other inside =>
                all other (List.mem_append_right _ inside)⟩
          | jmp => exact ⟨.jmp, ih checked⟩
          | «return» => exact ⟨.return, ih checked⟩
          | unreach => exact ⟨.unreach, ih checked⟩
          | «let» => exact ⟨.let (one checked).1, (one checked).2⟩
          | oset => exact ⟨.oset (one checked).1, (one checked).2⟩
          | uset => exact ⟨.uset (one checked).1, (one checked).2⟩
          | sset => exact ⟨.sset (one checked).1, (one checked).2⟩
          | setTag => exact ⟨.setTag (one checked).1, (one checked).2⟩
          | inc => exact ⟨.inc (one checked).1, (one checked).2⟩
          | dec => exact ⟨.dec (one checked).1, (one checked).2⟩
          | del => cases checked
          | «fun» _ _ pure => cases pure

/-- The bodies of the declarations of `declarations`. -/
def _root_.CertiLean.bodiesOf (declarations : List (Decl .impure)) : List (Code .impure) :=
  declarations.filterMap fun declaration => match declaration.value with
    | .code body => some body
    | .extern _ => none

/-- A module whose bodies pass `delFreeCheck` has no `del`. -/
theorem _root_.CertiLean.DelFree.of_bodies {fuel : Nat} {declarations : List (Decl .impure)}
    (checked : delFreeCheck fuel (bodiesOf declarations) = true) :
    ∀ declaration ∈ declarations, ∀ body, declaration.value = .code body → DelFree body :=
  fun declaration member body value => .of_check checked body
    (List.mem_filterMap.mpr ⟨declaration, member, by rw [value]⟩)

/-- **The initializer of a once cell refines its source body in C**, after the cells `filled`. A
function of `program` is the initializer of the cell of `unit`, with the body of `unit`
(`CellInitializer`). The inputs `own` of its module and the closed terms that it reads are parts of
`members`, `pointers` and `filled`, no body of its module has a `del`, and for all values of the cells
that it reads of their types, each source run of its body has a run of the call of the function, from
every caller world of `good` where these statics are placed and these cells are warm. Its result has
the type of the cell. -/
def CellReady (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (unit : CellUnit) : Prop :=
  ∃ (function : Clight.Function) (own : List Closing.Input),
    CellInitializer program declarations unit.calls inits unit.cell function unit.code ∧
      (own ⊆ members ∧ unit.pointers ⊆ pointers ∧ unit.cells ⊆ filled) ∧
        (DelFree unit.code ∧ ∀ declaration ∈ unit.calls, ∀ body,
          declaration.value = .code body → DelFree body) ∧
          ∀ value : Name → SourceValue,
            (∀ earlier ∈ unit.cells, GeneratedValueType (value earlier.1) earlier.2.1) →
              ∀ state result last,
                Exec (CertiLean.Runtime.model
                    (((Source.Model.routePrims unit.externs unit.smallTags).withWarmCells
                      (Closing.tablesStored unit.pointers unit.cells value)).closeCalls unit.calls))
                    .empty (Source.Model.enter state) unit.code (.returned result last) →
                  ClightCallRunAtWarm good
                    (Closing.TablesWarm own program.input unit.pointers unit.cells value) program
                    runtime projectionIds function (GeneratedValueType · unit.cell.2.1) [] state
                    (Source.Model.leave state last) result

/-- **Every initializer of a list is ready after the cells before it** (`CellReady`), when the cells
`filled` come before the list: a conjunction with one member for each initializer. -/
def CellsReady (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → List CellUnit → Prop
  | _, [] => True
  | filled, unit :: later =>
      CellReady good program runtime projectionIds declarations inits members pointers filled unit ∧
        CellsReady good program runtime projectionIds declarations inits members pointers
          (filled ++ [unit.cell]) later

/-! ## The marks of a cell -/

/-- A 64-bit load never returns a 32-bit word. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Memory.State.load_int64_ne_int {memory : Memory.State}
    {block : Block} {offset : Int} {word : UInt32} :
    memory.load .int64 block offset ≠ some (.int word) := by
  intro found
  unfold Memory.State.load at found
  split at found
  · have same := Option.some.inj found
    unfold Memory.decode at same
    split at same
    · cases same
    · revert same
      generalize Memory.projectValue _ _ = projected
      cases projected <;> exact fun same => nomatch same
  · cases found

/-- A code map at which no closure object has a block (`EmbeddedClosureHeapRelation.no_closures`). A
fact at every code map also holds at this one, which excludes closures. -/
def noCode : Name → Value := fun _ => .int 0

/-- At `noCode` no object that is related to its block is a closure: its code pointer is a 64-bit
word of the block. -/
theorem EmbeddedClosureHeapRelation.no_closures {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {heap : CertiLean.Runtime.Heap}
    (related : EmbeddedClosureHeapRelation embedding noCode heap memory) {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} (lookup : heap address = some object) {function : Name}
    {arity : Nat} {fixedArgs : List SourceValue} :
    object.payload ≠ .closure function arity fixedArgs := fun payload =>
  Memory.State.load_int64_ne_int (related _ _ _ _ _ lookup payload).functionRead

/-- The tie at `noCode` holds at every code map: at `noCode` the heap has no closure
(`EmbeddedClosureHeapRelation.no_closures`), so the relation of the closures says nothing. -/
theorem RouteTie.changeCode (tied : RouteTie need noCode strings ghost entry allocation state memory)
    (code : Name → Value) : RouteTie need code strings ghost entry allocation state memory :=
  { tied with
    closureHeap := fun on _ _ _ _ _ lookup payload =>
      absurd payload ((tied.closureHeap on).no_closures lookup) }

/-- **The switches of the tie that give what the walk of `lean_mark_persistent` reads** at every object
other than a closure (`RouteNeeds.Marks`): the arrays, the finished tasks, and with `drops` or both
`tags` and `closures` the headers of the strings and scalar arrays and the relation of the closures.
It does not say that the walk ends: an external object that is not persistent has no mark step. -/
def RouteNeeds.MarksAll (need : RouteNeeds) : Prop :=
  need.arrays = true ∧ (need.drops || need.tags) = true ∧ (need.drops || need.closures) = true ∧
    need.tasks = true

/-- **The walk finds what it reads at every object that is new since `start`** (`RouteNeeds.MarkReady`),
from every worklist, when the objects before `start` are persistent and the tie holds at `noCode` with
the switches `RouteNeeds.MarksAll`: the blocks of the global symbols lie below the frontier of
`start`. -/
theorem RouteTie.markReady {start : BlockAllocation}
    (held : TieHeld projectionIds reserved room (RouteTie need noCode strings ghost entry)
      allocation state memory)
    (all : need.MarksAll) (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (globals : ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
      block.toNat < start.targetNext.toNat) (sources : List SourceValue) :
    need.MarkReady input allocation sources state := by
  refine RouteNeeds.MarksFrom.markReady (start := start) (fun address object _ lookup counted => ?_)
    extension (fun _ _ => held.relation.heapAddressBelow) globals
  refine ⟨Nat.not_lt.mp fun below => ?_, ?_⟩
  · obtain ⟨_, found, uncounted⟩ := old address below address rfl
    cases lookup.symm.trans found
    exact counted uncounted
  · cases payload : object.payload with
    | closure => exact absurd payload ((held.tied.closureHeap all.2.2.1).no_closures lookup)
    | array => exact all.1
    | scalarArray | string => exact all.2.1
    | task state => cases state <;> first | exact all.2.2.2 | trivial
    | _ => trivial

/-- The premise `Closing.TablesWarm` passes to a part of the tables: to fewer members, statics and
cells with the same values. -/
theorem _root_.CertiLean.EndToEnd.Closing.TablesWarm.subset
    {members fewerMembers : List Closing.Input}
    {pointers fewerPointers : List (Name × Clight.Ident)}
    {cells fewerCells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue}
    (warm : Closing.TablesWarm members input pointers cells value reserved
      allocation memory)
    (inMembers : fewerMembers ⊆ members) (inPointers : fewerPointers ⊆ pointers)
    (inCells : fewerCells ⊆ cells) :
    Closing.TablesWarm fewerMembers input fewerPointers fewerCells value reserved
      allocation memory :=
  ⟨fun member memberIn static staticIn => warm.1 member (inMembers memberIn) static
    (inPointers staticIn), fun _ listed =>
      have ⟨cell, member, same⟩ := List.mem_map.mp listed
      warm.2 _ (List.mem_map.mpr ⟨cell, inCells member, same⟩)⟩

/-! ## The fill -/

/-- A nullary initializer runs in the world containing its dependencies. Its call preserves
the reserved globals and old persistent objects. Both kinds of slot use this call. -/
theorem CellReady.run {program : CheckedProgram} {runtime : Runtime.Interface}
    {declarations : List (Decl .impure)} {inits pointers : List (Name × Clight.Ident)}
    {members : List Closing.Input} {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {unit : CellUnit} {value : Name → SourceValue} {start : BlockAllocation}
    {lastState : CertiLean.Runtime.State}
    (ready : CellReady (WithCounts 0 (RouteTie need noCode strings ghost.headed entry)) program
      runtime projectionIds declarations inits members pointers filled unit)
    (source : Exec (CertiLean.Runtime.model
      (((Source.Model.routePrims unit.externs unit.smallTags).withWarmCells
        (Closing.tablesStored unit.pointers unit.cells value)).closeCalls unit.calls)) .empty
      (Source.Model.enter state) unit.code (.returned (value unit.cell.1) lastState))
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (tables : Closing.TablesWarm members program.input pointers filled value reserved allocation memory)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1) :
    ∃ init function target middle world traces,
      (unit.cell.1, init) ∈ inits ∧
      (init, .function (.internal function)) ∈ program.input.definitions ∧
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some .one) function (ClightSemantics.emptyLocalEnvironment _)
            (ClightSemantics.emptyTempEnvironment _) .stop) memory)
        traces
        (.executing function .skip .stop (ClightSemantics.emptyLocalEnvironment _)
          ((ClightSemantics.emptyTempEnvironment _).set .one target) middle) ∧
      allocation.Extends world ∧ memory.PreservesReservedBlocks reserved middle ∧
      TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry)
        world (Source.Model.leave state lastState) middle ∧
      world.ValueRelation (value unit.cell.1) target ∧
      GeneratedValueType (value unit.cell.1) unit.cell.2.1 ∧
      ∀ address, address < start.sourceNext →
        (Source.Model.leave state lastState).Persistent (.heap address) := by
  obtain ⟨function, own, initializer, ⟨inMembers, inPointers, inFilled⟩, ⟨bodyFree, free⟩,
    claim⟩ := ready
  obtain ⟨init, named, defined⟩ := initializer.defined
  -- The initializer runs from the world where the earlier cells are warm.
  obtain ⟨target, middle, world, traces, returns, grown, kept, relation, ⟨counts, tied⟩, related,
      resultTyped⟩ :=
    claim value (fun earlier member => typed earlier (inFilled member)) state _ lastState source
      reserved allocation memory [] function (ClightSemantics.emptyLocalEnvironment _)
      (ClightSemantics.emptyTempEnvironment _) .stop .one held.relation
      ⟨held.counts, held.tied⟩ valid (tables.subset inMembers inPointers inFilled) .nil
      (by rw [initializer.parameters]; exact .nil)
  -- The objects before `start` stay persistent.
  have stays : ∀ address, address < start.sourceNext →
      (Source.Model.leave state lastState).Persistent (.heap address) := fun address below =>
    Exec.persistent
      ((((Source.Model.prims_keepsUncounted.withSmallTags _).withTablesIf _).withWarmCells
        _).withPartialApply _ |>.closedCall free)
      source bodyFree JoinEnv.empty_delFree
      (fun _ _ found => held.relation.sourceNext_eq ▸ held.relation.heapAddressBelow found)
      (old address below)
  exact ⟨init, function, target, middle, world, traces, named, defined, returns, grown, kept,
    ⟨relation, counts, tied⟩, related, resultTyped, stays⟩

/-- Execution of one initializer at a given incoming world. In addition to its
return value the call must justify the next mark and preserve old persistent data. -/
def CellStep (need : RouteConfig) (codes : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (entry start : BlockAllocation) (program : CheckedProgram)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (value : Name → SourceValue)
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (unit : CellUnit)
    (state returned : CertiLean.Runtime.State)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  start.Extends allocation →
  (∀ address, address < start.sourceNext → state.Persistent (.heap address)) →
  TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry)
    allocation state memory →
  (∀ block, reserved block → memory.validBlock block) →
  Closing.TablesWarm members program.input pointers filled value reserved allocation memory →
  (∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1) →
  ∃ init function target middle world traces,
    (unit.cell.1, init) ∈ inits ∧
    (init, .function (.internal function)) ∈ program.input.definitions ∧
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal function) []
        (.call (some .one) function (ClightSemantics.emptyLocalEnvironment _)
          (ClightSemantics.emptyTempEnvironment _) .stop) memory)
      traces
      (.executing function .skip .stop (ClightSemantics.emptyLocalEnvironment _)
        ((ClightSemantics.emptyTempEnvironment _).set .one target) middle) ∧
    allocation.Extends world ∧ memory.PreservesReservedBlocks reserved middle ∧
    TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry)
      world returned middle ∧
    world.ValueRelation (value unit.cell.1) target ∧
    GeneratedValueType (value unit.cell.1) unit.cell.2.1 ∧
    need.MarkReady program.input world [value unit.cell.1] returned ∧
    ∀ address, address < start.sourceNext →
      returned.Persistent (.heap address)

/-- A sequence of calls at one fixed code map. Each call starts with the earlier cells
warm and returns a value whose reachable objects can be marked. The proof of this
condition may use the concrete source state produced by the initializer. -/
def CellStages (need : RouteConfig) (codes : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (entry start : BlockAllocation) (program : CheckedProgram)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (value : Name → SourceValue) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → List CellUnit →
      CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  | _, [], state, final => state = final
  | filled, unit :: later, state, final =>
    ∃ returned marked,
      CertiLean.Runtime.MarkCell (value unit.cell.1) returned marked ∧
      (∀ ⦃reserved allocation memory⦄,
        CellStep need codes strings ghost entry start program runtime projectionIds inits members
          pointers value filled unit state returned reserved allocation memory) ∧
      CellStages need codes strings ghost entry start program runtime projectionIds inits
        members pointers value (filled ++ [unit.cell]) later marked final

/-- Only the first initializer may use facts about this particular memory.
Every later initializer still has to work at every preceding result. -/
def CellLaunch (need : RouteConfig) (codes : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (entry start : BlockAllocation) (program : CheckedProgram)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → List CellUnit →
      CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  | _, [], state, final => state = final
  | filled, unit :: later, state, final =>
    ∃ returned marked,
      CertiLean.Runtime.MarkCell (value unit.cell.1) returned marked ∧
      CellStep need codes strings ghost entry start program runtime projectionIds inits members
        pointers value filled unit state returned reserved allocation memory ∧
      CellStages need codes strings ghost entry start program runtime projectionIds inits
        members pointers value (filled ++ [unit.cell]) later marked final

/-- Launch the first cell with a chosen walk. -/
def CellWalk.Launch (method : CellWalk need) (codes : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (entry start : BlockAllocation) (program : CheckedProgram)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → List CellUnit →
      CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  | _, [], state, final => state = final
  | filled, unit :: later, state, final =>
    ∃ returned marked,
      method.source (value unit.cell.1) returned marked ∧
      CellStep need codes strings ghost entry start program runtime projectionIds inits members
        pointers value filled unit state returned reserved allocation memory ∧
      CellStages need codes strings ghost entry start program runtime projectionIds inits
        members pointers value (filled ++ [unit.cell]) later marked final

/-- A standard launch requires no additional marking rule. -/
theorem CellLaunch.ordinary {program : CheckedProgram}
    {runtime : Runtime.Interface} {codes : Name → Value}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (runs : CellLaunch need codes strings ghost entry start program runtime projectionIds inits
      members pointers value reserved allocation memory filled units state final) :
    (CellWalk.ordinary need).Launch codes strings ghost entry start program runtime projectionIds
      inits members pointers value reserved allocation memory filled units state final := by
  cases units <;> exact runs

/-- Specialize the first of a sequence of uniform calls to the current world. -/
theorem CellStages.launch {program : CheckedProgram}
    {runtime : Runtime.Interface} {codes : Name → Value}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (runs : CellStages need codes strings ghost entry start program runtime projectionIds inits
      members pointers value filled units state final) :
    CellLaunch need codes strings ghost entry start program runtime projectionIds inits members
      pointers value reserved allocation memory filled units state final := by
  cases units with
  | nil => exact runs
  | cons u rest =>
    obtain ⟨_, _, mark, first, later⟩ := runs
    exact ⟨_, _, mark, @first reserved allocation memory, later⟩

/-- The heap and actual memory before publication, together with the
completed stores. A reader can recover facts about newly uncounted
blocks that the ordinary tie only records for counted objects. -/
def CellWalk.Published (method : CellWalk need)
    (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (input : Clight.ProgramInput) (v : SourceValue)
    (world : BlockAllocation) (final : CertiLean.Runtime.State) (last : Memory.State) : Prop :=
  ∃ returned middle target slot cell,
    method.source v returned final ∧
    TieHeld ids reserved 0 good world returned middle ∧
    world.ValueRelation v target ∧ reserved slot ∧ reserved cell ∧
    OnceStatics.FillStoresWith (method.memory input v target) v target slot cell middle last

/-- A single publication retains its complete before and after relation.
An empty sequence leaves both the memory and its allocation unchanged. -/
theorem CellWalk.Launch.calledAfterWith {method : CellWalk need} (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {codes : Name → Value}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (runs : method.Launch codes strings ghost entry start program runtime projectionIds inits
      members pointers value reserved allocation memory filled units state final)
    (distinct : ((filled ++ units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.2 ≠ unit.cell.2.2.1 ∧
      static.2 ≠ unit.cell.2.2.2)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun name => some (value name))
      reserved allocation memory)
    (cold : ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved allocation
        memory) :
    ∃ later last, allocation.Extends later ∧
      method.Called program runtime inits value (units.map (·.cell)) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
        program.input reserved later last) ∧
      (cellTable (filled ++ units.map (·.cell)) value).ColdOrWarm program.input
        (fun name => some (value name)) reserved later last ∧
      memory.PreservesReservedBlocks
        ((cellTable (units.map (·.cell)) value).OutsideCells program.input reserved) last ∧
      (∀ cell ∈ filled ++ units.map (·.cell), GeneratedValueType (value cell.1) cell.2.1) ∧
      (units = [] → later = allocation ∧ last = memory) ∧
      ∀ u, units = [u] → method.Published projectionIds reserved
        (RouteTie need codes strings ghost.headed entry) program.input (value u.cell.1)
        later final last := by
  induction units generalizing state filled allocation memory method with
  | nil =>
      have eq : state = final := runs
      subst final
      refine ⟨allocation, memory, .refl _, .nil, held, valid, placed, ?_, .refl _ _, ?_,
        fun _ => ⟨rfl, rfl⟩, fun _ => nofun⟩
      · rw [List.map_nil, List.append_nil]
        exact warm
      · rw [List.map_nil, List.append_nil]
        exact typed
  | cons unit later ih =>
      obtain ⟨returned, marked, mark, first, rest⟩ := runs
      have injective := (Global.ofProgram_symbolsDistinct program.input).injective
      have tables : Closing.TablesWarm members program.input pointers filled value reserved allocation
          memory := ⟨placed, warm.warm⟩
      obtain ⟨init, function, target, middle, world, traces, named, defined, returns, grown, kept,
        initial, related, resultTyped, canMark, stays⟩ :=
        first extension old held valid tables typed
      have cold := fun other member typed => (cold other member typed).transport grown kept
      -- Its result fills the cell.
      obtain ⟨slot, state, last, slotSymbol, stateSymbol, stores, after, isWarm, unlocked, outside⟩ :=
        method.fillCell framed (name := unit.cell.1) (slotIdent := unit.cell.2.2.1)
          (cellIdent := unit.cell.2.2.2) (value := value unit.cell.1) initial
          (fun other member => by
            obtain rfl := List.mem_singleton.mp member
            exact cold unit List.mem_cons_self resultTyped _ List.mem_cons_self)
          related
          canMark
          mark
      -- Every other named block keeps its contents.
      have keeps : ∀ {identifier block},
          (Global.ofProgram program.input).findSymbol identifier = some block → reserved block →
            identifier ≠ unit.cell.2.2.1 → identifier ≠ unit.cell.2.2.2 →
              middle.AgreesAt last block := by
        intro identifier block symbol inside notSlot notState
        refine outside.agrees block ⟨inside, fun other member => ?_⟩
        obtain rfl := List.mem_singleton.mp member
        exact ⟨fun same => notSlot (injective _ _ _ symbol same),
          fun same => notState (injective _ _ _ symbol same)⟩
      have differ : ∀ other, other ∈ filled ∨ other ∈ later.map (·.cell) →
          ∀ identifier ∈ [other.2.2.1, other.2.2.2],
            identifier ≠ unit.cell.2.2.1 ∧ identifier ≠ unit.cell.2.2.2 := by
        intro other listed identifier named
        rw [List.map_cons, List.flatMap_append, List.flatMap_cons, List.nodup_append] at distinct
        obtain ⟨-, rest, across⟩ := distinct
        rcases listed with member | member
        · have inside : identifier ∈ filled.flatMap fun cell => [cell.2.2.1, cell.2.2.2] :=
            List.mem_flatMap.mpr ⟨other, member, named⟩
          exact ⟨across _ inside _ (List.mem_append_left _ List.mem_cons_self),
            across _ inside _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
        · have inside : identifier ∈ (later.map (·.cell)).flatMap fun cell =>
              [cell.2.2.1, cell.2.2.2] := List.mem_flatMap.mpr ⟨other, member, named⟩
          have across := (List.nodup_append.mp rest).2.2
          exact ⟨fun same => across _ List.mem_cons_self _ inside same.symm, fun same =>
            across _ (List.mem_cons_of_mem _ List.mem_cons_self) _ inside same.symm⟩
      have carry : ∀ {table : List (Name × Expr × Clight.Ident × Clight.Ident)}
          {sources : Name → Option SourceValue},
          (∀ other ∈ table, other ∈ filled ∨ other ∈ later.map (·.cell)) →
            (cellTable table value).ColdOrWarm program.input sources reserved world middle →
              (cellTable table value).ColdOrWarm program.input sources reserved world last := by
        intro table sources listed related
        refine related.transport_of_agrees (.refl _) fun named member slot state slotSymbol
          stateSymbol => ?_
        obtain ⟨slot', state', slotSymbol', slotReserved, stateSymbol', stateReserved, -⟩ :=
          related named member
        obtain rfl := Option.some.inj (slotSymbol.symm.trans slotSymbol')
        obtain rfl := Option.some.inj (stateSymbol.symm.trans stateSymbol')
        obtain ⟨other, otherMember, rfl⟩ := List.mem_map.mp member
        have first := differ other (listed other otherMember) _ List.mem_cons_self
        have second := differ other (listed other otherMember) _
          (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨keeps slotSymbol slotReserved first.1 first.2,
          keeps stateSymbol stateReserved second.1 second.2⟩
      -- The later cells are filled from there.
      obtain ⟨finalWorld, finalMemory, grows, called, finalHeld, finalValid, finalPlaced, finalWarm,
          finalKept, finalTyped, empty, _⟩ :=
        ih rest.launch.ordinary (by rw [List.append_assoc]; exact distinct)
          (fun static staticMember other member =>
            apart static staticMember other (List.mem_cons_of_mem _ member))
          (fun cell member => by
            rcases List.mem_append.mp member with member | member
            · exact typed cell member
            · obtain rfl := List.mem_singleton.mp member
              exact resultTyped)
          (extension.trans grown) (fun address below => method.preserves mark (stays address below))
          after
          (fun block inside => Nat.lt_of_lt_of_le (valid block inside)
            (Nat.le_trans kept.frontierMonotone outside.frontierMonotone))
          (fun member memberIn =>
            ((placed member memberIn).transport grown kept).transport_of_agrees (.refl _)
              fun static staticMember block symbol inside =>
                have differs := apart static staticMember unit List.mem_cons_self
                keeps symbol inside differs.1 differs.2)
          (OnceStatics.ColdOrWarm.append (first := cellTable filled value)
            (second := ⟨[(unit.cell.1, unit.cell.2.2.1, unit.cell.2.2.2)],
              fun _ => value unit.cell.1⟩)
            (firstCells := fun name => some (value name))
            (secondCells := fun _ => some (value unit.cell.1)) (by simp) (fun _ _ => rfl)
            (fun other member => by obtain rfl := List.mem_singleton.mp member; rfl)
            (fun _ _ => rfl)
            (fun other member => by obtain rfl := List.mem_singleton.mp member; rfl)
            (carry (fun _ => .inl) (warm.transport grown kept))
            (isWarm.coldOrWarm fun other member block symbol => by
              obtain rfl := List.mem_singleton.mp member
              obtain rfl := Option.some.inj (symbol.symm.trans stateSymbol)
              exact unlocked))
          (fun other member typed => carry
            (fun cell inside => by
              obtain rfl := List.mem_singleton.mp inside
              exact .inr (List.mem_map_of_mem member))
            (cold other (List.mem_cons_of_mem _ member) typed))
      refine ⟨finalWorld, finalMemory, grown.trans grows,
        .cons named defined returns slotSymbol stateSymbol stores called.ordinary, finalHeld, finalValid,
        finalPlaced, by rw [List.append_assoc] at finalWarm; exact finalWarm,
        ((kept.mono fun _ inside => inside.1).trans (outside.mono fun _ inside =>
          ⟨inside.1, fun other member => ?_⟩)).trans (finalKept.mono fun _ inside =>
            ⟨inside.1, fun other member => inside.2 other (List.mem_cons_of_mem _ member)⟩),
        by rw [List.append_assoc] at finalTyped; exact finalTyped, nofun, ?_⟩
      · obtain rfl := List.mem_singleton.mp member
        exact inside.2 _ List.mem_cons_self
      · intro u single
        cases single
        obtain ⟨rfl, rfl⟩ := empty rfl
        have same : marked = final := rest
        subst marked
        obtain ⟨_, _, slotEq, slotIn, stateEq, stateIn, _⟩ :=
          cold unit List.mem_cons_self resultTyped _ List.mem_cons_self
        cases Option.some.inj (slotEq.symm.trans slotSymbol)
        cases Option.some.inj (stateEq.symm.trans stateSymbol)
        exact ⟨_, _, _, _, _, mark, initial, related, slotIn, stateIn, stores⟩

/-- The first call can use a different proved walk. All stores retain
the same table, typing, allocation and frame properties. -/
theorem CellWalk.Launch.calledAfter {method : CellWalk need} (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {codes : Name → Value}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (runs : method.Launch codes strings ghost entry start program runtime projectionIds inits
      members pointers value reserved allocation memory filled units state final)
    (distinct : ((filled ++ units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.2 ≠ unit.cell.2.2.1 ∧
      static.2 ≠ unit.cell.2.2.2)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun name => some (value name))
      reserved allocation memory)
    (cold : ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved allocation
        memory) :
    ∃ later last, allocation.Extends later ∧
      method.Called program runtime inits value (units.map (·.cell)) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
        program.input reserved later last) ∧
      (cellTable (filled ++ units.map (·.cell)) value).ColdOrWarm program.input
        (fun name => some (value name)) reserved later last ∧
      memory.PreservesReservedBlocks
        ((cellTable (units.map (·.cell)) value).OutsideCells program.input reserved) last ∧
      ∀ cell ∈ filled ++ units.map (·.cell), GeneratedValueType (value cell.1) cell.2.1 := by
  obtain ⟨w, m, ext, ran, tied, ok, there, ready, kept, types, _⟩ :=
    runs.calledAfterWith framed distinct apart typed extension old held valid placed warm cold
  exact ⟨w, m, ext, ran, tied, ok, there, ready, kept, types⟩

/-- Publish each result and transport the previous tables and remaining cold cells
through its stores. The code map is unchanged throughout the sequence. -/
theorem CellLaunch.calledAfter (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {codes : Name → Value}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (runs : CellLaunch need codes strings ghost entry start program runtime projectionIds inits
      members pointers value reserved allocation memory filled units state final)
    (distinct : ((filled ++ units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.2 ≠ unit.cell.2.2.1 ∧
      static.2 ≠ unit.cell.2.2.2)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun name => some (value name))
      reserved allocation memory)
    (cold : ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved allocation
        memory) :
    ∃ later last, allocation.Extends later ∧
      InitializersCalled program runtime inits value (units.map (·.cell)) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
        program.input reserved later last) ∧
      (cellTable (filled ++ units.map (·.cell)) value).ColdOrWarm program.input
        (fun name => some (value name)) reserved later last ∧
      memory.PreservesReservedBlocks
        ((cellTable (units.map (·.cell)) value).OutsideCells program.input reserved) last ∧
      ∀ cell ∈ filled ++ units.map (·.cell), GeneratedValueType (value cell.1) cell.2.1 := by
  obtain ⟨later, last, grows, calls, rest⟩ :=
    runs.ordinary.calledAfter framed distinct apart typed extension old held valid placed warm cold
  exact ⟨later, last, grows, calls.ordinary, rest⟩

/-- Uniform initializer proofs may start in any world meeting the table conditions. -/
theorem CellStages.calledAfter (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {codes : Name → Value}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (runs : CellStages need codes strings ghost entry start program runtime projectionIds inits
      members pointers value filled units state final)
    (distinct : ((filled ++ units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.2 ≠ unit.cell.2.2.1 ∧
      static.2 ≠ unit.cell.2.2.2)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun name => some (value name))
      reserved allocation memory)
    (cold : ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved allocation
        memory) :
    ∃ later last, allocation.Extends later ∧
      InitializersCalled program runtime inits value (units.map (·.cell)) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
        program.input reserved later last) ∧
      (cellTable (filled ++ units.map (·.cell)) value).ColdOrWarm program.input
        (fun name => some (value name)) reserved later last ∧
      memory.PreservesReservedBlocks
        ((cellTable (units.map (·.cell)) value).OutsideCells program.input reserved) last ∧
      ∀ cell ∈ filled ++ units.map (·.cell), GeneratedValueType (value cell.1) cell.2.1 := by
  exact runs.launch.calledAfter framed distinct apart typed extension old held valid placed warm cold


/-- Each checked body yields the actual pre-publication state. Keep
the return separate so later proofs may inspect it before marking. -/
theorem CellReady.step {program : CheckedProgram} {runtime : Runtime.Interface}
    {declarations : List (Decl .impure)} {inits pointers : List (Name × Clight.Ident)}
    {members : List Closing.Input} {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {unit : CellUnit} {value : Name → SourceValue} {start : BlockAllocation}
    {lastState : CertiLean.Runtime.State}
    (ready : CellReady (WithCounts 0 (RouteTie need noCode strings ghost.headed entry)) program
      runtime projectionIds declarations inits members pointers filled unit)
    (source : Exec (CertiLean.Runtime.model
      (((Source.Model.routePrims unit.externs unit.smallTags).withWarmCells
        (Closing.tablesStored unit.pointers unit.cells value)).closeCalls unit.calls)) .empty
      (Source.Model.enter state) unit.code (.returned (value unit.cell.1) lastState))
    (all : need.MarksAll)
    (globals : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → block.toNat < start.targetNext.toNat) :
    CellStep need noCode strings ghost entry start program runtime projectionIds inits members
      pointers value filled unit state (Source.Model.leave state lastState)
      reserved allocation memory := by
  intro extension old held valid tables typed
  obtain ⟨init, function, target, middle, world, traces, named, defined, returns, grown, kept,
    initial, related, resultTyped, stays⟩ :=
    ready.run (start := start) source old held valid tables typed
  exact ⟨init, function, target, middle, world, traces, named, defined, returns, grown, kept,
    initial, related, resultTyped,
    RouteTie.markReady initial all (extension.trans grown) stays globals _, stays⟩

/-- Checked source runs at the empty code map supply all stages, including the
marking bounds obtained from the route tie. -/
theorem InitializersRun.stages {ghost : MpzGhost} {program : CheckedProgram}
    {runtime : Runtime.Interface} {declarations : List (Decl .impure)}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (all : need.MarksAll) (runs : InitializersRun value units state final)
    (ready : CellsReady (WithCounts 0 (RouteTie need noCode strings ghost.headed entry)) program
      runtime projectionIds declarations inits members pointers filled units)
    (globals : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → block.toNat < start.targetNext.toNat) :
    CellStages need noCode strings ghost entry start program runtime projectionIds
      inits members pointers value filled units state final := by
    induction runs generalizing filled with
    | nil => exact rfl
    | @cons unit later state lastState marked _ source mark _ ih =>
      obtain ⟨first, rest⟩ := ready
      refine ⟨_, _, mark, ?_, ih rest⟩
      exact fun _ _ _ => first.step source all globals

/-- **The initializers of once cells run in C when they run in the source**, after the cells `filled`,
in a world that extends the world `start` of the first cell. By induction over the list: the state
relation, the counts and the tie hold after each cell, the objects before `start` stay persistent, and
each result has the type of its cell, so the next initializer has its premises. -/
theorem InitializersRun.called_after (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {declarations : List (Decl .impure)}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (all : need.MarksAll) (runs : InitializersRun value units state final)
    (ready : CellsReady (WithCounts 0 (RouteTie need noCode strings ghost.headed entry)) program
      runtime projectionIds declarations inits members pointers filled units)
    (globals : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → block.toNat < start.targetNext.toNat)
    (distinct : ((filled ++ units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.2 ≠ unit.cell.2.2.1 ∧
      static.2 ≠ unit.cell.2.2.2)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun name => some (value name))
      reserved allocation memory)
    (cold : ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved allocation
        memory) :
    ∃ later last, allocation.Extends later ∧
      InitializersCalled program runtime inits value (units.map (·.cell)) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
        program.input reserved later last) ∧
      (cellTable (filled ++ units.map (·.cell)) value).ColdOrWarm program.input
        (fun name => some (value name)) reserved later last ∧
      memory.PreservesReservedBlocks
        ((cellTable (units.map (·.cell)) value).OutsideCells program.input reserved) last ∧
      ∀ cell ∈ filled ++ units.map (·.cell), GeneratedValueType (value cell.1) cell.2.1 := by
  exact (runs.stages all ready globals).calledAfter framed distinct apart typed extension old held valid placed warm cold

/-- **The initializers of the once cells of a counted body run in C when they run in the source**, in
every order in which each initializer reads only earlier cells. At `start`, let the state relation,
the counts and the tie at `noCode` hold, at switches with `RouteNeeds.MarksAll`, let every object be
persistent (`old`), the statics `pointers` be placed and each cell be cold once its value has its
type, and let the reserved blocks and the blocks of the global symbols be valid. Let the identifiers of
the cells be pairwise distinct (`distinct`) and apart from those of the statics (`apart`), and let
every initializer be ready after the cells before it (`CellsReady`). If the initializers run in the
source from the state of `start` to `final` (`InitializersRun`), then they run in C
(`InitializersCalled`) to a memory where, in some later world, the state relation, the counts and the
tie hold at `final`, the statics are placed, and every cell is warm with its value, which has its
type. The reserved blocks are still valid, and those outside the cells are unchanged. -/
theorem InitializersRun.called (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {declarations : List (Decl .impure)}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit} {value : Name → SourceValue}
    {start : BlockAllocation} {final : CertiLean.Runtime.State} (all : need.MarksAll)
    (runs : InitializersRun value units state final)
    (ready : CellsReady (WithCounts 0 (RouteTie need noCode strings ghost.headed entry)) program
      runtime projectionIds declarations inits members pointers [] units)
    (distinct : ((units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.2 ≠ unit.cell.2.2.1 ∧
      static.2 ≠ unit.cell.2.2.2)
    (globals : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → memory.validBlock block)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry) start
      state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved start memory)
    (cold : ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved start
        memory) :
    ∃ later filled, start.Extends later ∧
      InitializersCalled program runtime inits value (units.map (·.cell)) memory filled ∧
      TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry) later final
        filled ∧
      (∀ block, reserved block → filled.validBlock block) ∧
      Closing.TablesWarm members program.input pointers (units.map (·.cell)) value reserved later
        filled ∧
      memory.PreservesReservedBlocks
        ((cellTable (units.map (·.cell)) value).OutsideCells program.input reserved) filled ∧
      ∀ cell ∈ units.map (·.cell), GeneratedValueType (value cell.1) cell.2.1 := by
  obtain ⟨later, filled, extension, called, after, stillValid, stillPlaced, warm, kept, typed⟩ :=
    runs.called_after framed all ready
      (fun identifier block symbol => by
        rw [← held.relation.targetNext_eq]
        exact globals identifier block symbol)
      distinct apart nofun (.refl start) old held valid placed (.nil rfl) cold
  exact ⟨later, filled, extension, called, after, stillValid, ⟨stillPlaced, warm.warm⟩, kept, typed⟩

end CertiLean.CompCert.V318.Concrete.Runtime
