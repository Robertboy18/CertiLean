/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellRuns
public import CertiLean.Tactic.Certify.Route.Claim

/-!
# The claims of the counted route at a memory with its once cells filled

* `TieHeld.caller`: a world where the state relation, the counts and the tie at `noCode` hold meets
  the caller conditions of the reached memories (`ClosureCallerReady`), at every code map;
* `RunsAfterAt`: a function runs from every memory reached from one world, at one code map, for a
  body that reads scalar fields where each constructor object is placed with all of them;
  `RouteWarmModuleCallRefinesAt.runsAfter`: the claim of the counted route gives it, with no premise
  on the arguments;
* `GroundValueInitialWorld.rootsReady`: at the initial world with ground statics the statics can be
  read and no cell is filled yet, which is where the initializers start;
* `OnceStatics.typeChunk`, `OnceStatics.cellChunk`: the width of the slot of a cell, from its type;
* `CellReady.of_route`: a cell whose initializer the counted route certifies is ready;
* `AfterCells`: a statement about a function after the initializers of its once cells;
  `AfterCells.tables`: that it runs from every memory reached from there, for a module that builds
  no closure. `EndToEnd/Closing/FilledClosures.lean` has the statements for modules with closures;
* `AfterCells.FromTie`: such a statement holds wherever the counted route can start. Each form of
  the claim of the counted route gives it (`RouteTablesModuleCallRefinesOver.fromTie`);
* `FilledRunsAt`: for every source run of the initializers from a world with the statics placed and
  the cells cold, they run in C and fill the once cells, and the statement holds after them;
  `AfterCells.FromTie.filledRunsAt`: it does when every initializer is ready (`CellsReady`);
* `FilledCellRuns`: the same from the initial memory of the program
  (`AfterCells.FromTie.filledCellRuns`);
* `EvaluatedCellRuns`: the same claim together with a source run of the initializers from the
  initial state, so without a hypothesis on them. `FilledCellRuns.evaluated` gives it when every
  initializer has its source runs (`CellsSource`), as one evaluation of its body shows;
* `CountedFilledCellRuns`, `CountedEvaluatedCellRuns`: these two claims for a module that builds no
  closure.

All results hold for every program, module, table, body and world.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {need : RouteConfig} {projectionIds : ProjectionHeaderClight.Identifiers}
  {codes : Name → Value} {strings : Prop} {ghost : MpzGhost} {entry : BlockAllocation}
  {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- A reader can change its number representation exactly when the new ghost
reads every mapped big integer correctly. No other part of the caller changes. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.TieHeld.retarget_iff
    {room : Nat} {other : MpzGhost}
    (held : TieHeld projectionIds reserved room (RouteTie need codes strings ghost entry)
      allocation state memory) :
    TieHeld projectionIds reserved room (RouteTie need codes strings other entry)
      allocation state memory ↔ other.Ties allocation state.heap memory :=
  ⟨fun h => h.tied.mpz.2, fun reads =>
    ⟨held.relation, held.counts, { held.tied with mpz := ⟨held.tied.mpz.1, reads⟩ }⟩⟩

/-- With no mapped big integers, the caller of any of the three `runsAfter`
lemmas may supply its tie at an arbitrary ghost. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.TieHeld.digits_of_noMpz
    {room : Nat}
    (held : TieHeld projectionIds reserved room (RouteTie need codes strings ghost entry)
      allocation state memory)
    (none : ∀ address < allocation.sourceNext, ∀ object,
      state.heap address = some object → ∀ value, object.payload ≠ .mpz value) :
    TieHeld projectionIds reserved room
      (RouteTie need codes strings allocation.digits.ghost entry) allocation state memory :=
  held.retarget_iff.mpr fun address object value mapped found payload =>
    (none address mapped object found value payload).elim

/-- A world where the state relation, the counts and the tie at `noCode` hold meets the caller
conditions of the reached memories at every code map, when the tie has the closures of the heap
(with `drops` or `closures`): the heap has none (`EmbeddedClosureHeapRelation.no_closures`). -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.TieHeld.caller
    (closures : (need.drops || need.closures) = true)
    (held : TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost entry) allocation
      state memory) (codes : Name → Value) :
    ClosureCallerReady projectionIds codes allocation state memory reserved :=
  ⟨held.relation, held.counts, (held.tied.changeCode codes).closureHeap closures⟩

/-- The starts of one world only: `world` with the source state `state`, the memory `memory` and the
reserved blocks `reserved`. -/
def AtWorld (reserved : Block → Prop) (world : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) (blocks : Block → Prop) (start : BlockAllocation)
    (source : CertiLean.Runtime.State) (target : Memory.State) : Prop :=
  blocks = reserved ∧ start = world ∧ source = state ∧ target = memory

/-- The premise `warm` on the memories reached from the starts `start`. With `scalars` only at those
where each constructor object is placed together with all its scalar fields, with any values
(`AtCompleteFrom`): right after `lean_alloc_ctor` a scalar field is undefined. -/
def AtScalars (scalars : Bool)
    (start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (codes : Name → Value)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) :
    CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop :=
  match scalars with
  | false => fun _ => warm
  | true => AtCompleteFrom start program codes warm

/-- **The function of a module runs from the memories reached from one world, at one code map**
`codes`. The world is `world` with the source state `state`, the memory `memory` and the reserved
blocks `reserved`. The function refines from every memory reached from there by placed closures,
constructor objects and stores into the reserved blocks that meets `warm`, with no premise on the
arguments. With `scalars`, for a body that reads scalar fields or compares names, each constructor
object on the way is placed together with all its scalar fields (`AtScalars`). The source model is
that of `primitives` with the calls of the module `P` closed, at the arities `globals` of the
partial applications, and the runtime is that of the counted route over `base`. -/
def RunsAfterWithReader (reader : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (scalars : Bool) (codes : Name → Value) (globals : GlobalInfo)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (reserved : Block → Prop) (world : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  CountedRunsFromAt (AtWorld reserved world state memory) codes program
    (fun entry entryHeap =>
      base (reader entry entryHeap).headed)
    projectionIds (primitives.closeCallsAt globals P) (nonvoidEntries declaration.params.toList)
    (AtScalars scalars (AtWorld reserved world state memory) program codes warm) function
    declaration code

/-- The counted run at the concrete reader of the digit table of the entry allocation. -/
def RunsAfterAt (scalars : Bool) (codes : Name → Value) (globals : GlobalInfo)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (reserved : Block → Prop) (world : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  RunsAfterWithReader MpzGhost.withMalloc scalars codes globals base primitives warm program
    projectionIds P function declaration code reserved world state memory

section
variable {globals : GlobalInfo}
    {base : MpzGhost → Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {scalars : Bool}

/-- Transfer one world's caller and scalar conditions to all reached memories.
The entry reader must preserve the allowed framed ghosts on mapped integers. -/
private theorem RouteWarmModuleCallRefinesWith.runsAfterUsing
    {reader : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {allowed : DigitTable → MpzGhost → Prop}
    (readerLaw : ReadsFrom reader allowed)
    (accepted : allowed allocation.digits ghost) (framed : ghost.Framed)
    (reads : need.scalars = scalars)
    (caller : ClosureCallerReady projectionIds codes allocation state memory reserved)
    (held : TieHeld projectionIds reserved 0
      (RouteTie need codes (RouteStrings program) ghost entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (refines : RouteWarmModuleCallRefinesWith reader codes globals need base primitives warm program
      projectionIds P function declaration code) :
    RunsAfterWithReader reader scalars codes globals base primitives warm program projectionIds P function
      declaration code reserved allocation state memory := by
  have ready : ∀ {blocks start source target},
      AtWorld reserved allocation state memory blocks start source target →
        ClosureCallerReady projectionIds codes start source target blocks ∧
          ∀ block, blocks block → target.validBlock block := by
    rintro _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨caller, valid⟩
  intro _ _ _ _ _ typed bound execution
  refine refines.runFromWith readerLaw ready ?_ ?_ typed bound execution
  · rintro _ _ _ _ ⟨-, rfl, rfl, rfl⟩
    exact ⟨ghost, entry, accepted, framed, held.tied.withoutScalars⟩
  · cases scalars with
    | false => exact .of_noScalars reads
    | true => exact .completeFrom ready

/-- A caller proof can come from the initialized heap before projecting its tie
to the reader. The reader need not inspect or release any closure itself. -/
theorem RouteWarmModuleCallRefinesAt.runsAfterCodes
    (reads : need.scalars = scalars)
    (caller : ClosureCallerReady projectionIds codes allocation state memory reserved)
    (held : TieHeld projectionIds reserved 0
      (RouteTie need codes (RouteStrings program) allocation.digits.ghost entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (refines : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code) :
    RunsAfterAt scalars codes globals base primitives warm program projectionIds P function
      declaration code reserved allocation state memory :=
  RouteWarmModuleCallRefinesWith.runsAfterUsing ReadsFrom.digits rfl
    allocation.digits.ghost_framed reads caller held valid refines

/-- A closure-free heap permits every choice of code map. -/
theorem RouteWarmModuleCallRefinesAt.runsAfterWith
    (reads : need.scalars = scalars)
    (caller : ClosureCallerReady projectionIds codes allocation state memory reserved)
    (held : TieHeld projectionIds reserved 0
      (RouteTie need noCode (RouteStrings program) allocation.digits.ghost entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (refines : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code) :
    RunsAfterAt scalars codes globals base primitives warm program projectionIds P function
      declaration code reserved allocation state memory :=
  refines.runsAfterCodes reads caller
    ⟨held.relation, held.counts, held.tied.changeCode codes⟩ valid

/-- **The claim of the counted route at one code map, from a world where the tie holds.** Let the
state relation, the counts and the tie at `noCode` and the ghost of the world's table of digits hold at
a world with valid reserved blocks (`held`), such as the world after the initializers of the once
cells (`InitializersRun.called`), and let the tie have the closures of the heap (`closures`). At
`noCode` the heap of this world has no closure, so the tie holds at every code map
(`RouteTie.changeCode`). Then `RouteWarmModuleCallRefinesAt` gives `RunsAfterAt` at its code map, at
the switch `scalars` of the need (`reads`). For every need, table of arities, base runtime, source
primitives, caller premise, program, module, function and body. -/
theorem RouteWarmModuleCallRefinesAt.runsAfter
    (reads : need.scalars = scalars)
    (closures : (need.drops || need.closures) = true)
    (held : TieHeld projectionIds reserved 0
      (RouteTie need noCode (RouteStrings program) allocation.digits.ghost entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (refines : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code) :
    RunsAfterAt scalars codes globals base primitives warm program projectionIds P function
      declaration code reserved allocation state memory :=
  refines.runsAfterWith reads (held.caller closures codes) held valid

/-- An abstract heap certificate runs from any framed, headed starting ghost.
The entry heap supplies the numbers and the starting tie supplies their headers. -/
theorem RouteWarmModuleCallRefinesWith.runsAfterCodes
    (reads : need.scalars = scalars)
    (caller : ClosureCallerReady projectionIds codes allocation state memory reserved)
    (framed : ghost.Framed)
    (held : TieHeld projectionIds reserved 0
      (RouteTie need codes (RouteStrings program) ghost.headed entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (refines : RouteWarmModuleCallRefinesWith MpzGhost.abstractHeap codes globals need base primitives
      warm program projectionIds P function declaration code) :
    RunsAfterWithReader MpzGhost.abstractHeap scalars codes globals base primitives warm program
      projectionIds P function declaration code reserved allocation state memory :=
  refines.runsAfterUsing (ReadsFrom.heap MpzGhost.abstractHeap_ties)
    ⟨ghost, rfl⟩ framed.headed reads caller held valid

/-- In a closure-free heap the abstract certificate also runs at every code map. -/
theorem RouteWarmModuleCallRefinesWith.runsAfterWith
    (reads : need.scalars = scalars)
    (caller : ClosureCallerReady projectionIds codes allocation state memory reserved)
    (framed : ghost.Framed)
    (held : TieHeld projectionIds reserved 0
      (RouteTie need noCode (RouteStrings program) ghost.headed entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (refines : RouteWarmModuleCallRefinesWith MpzGhost.abstractHeap codes globals need base primitives
      warm program projectionIds P function declaration code) :
    RunsAfterWithReader MpzGhost.abstractHeap scalars codes globals base primitives warm program
      projectionIds P function declaration code reserved allocation state memory :=
  refines.runsAfterCodes reads caller framed
    ⟨held.relation, held.counts, held.tied.changeCode codes⟩ valid

/-- The abstract reader after initialization, when the tie itself supplies
the caller conditions. No agreement with a concrete digit table is needed. -/
theorem RouteWarmModuleCallRefinesWith.runsAfter
    (reads : need.scalars = scalars)
    (closures : (need.drops || need.closures) = true)
    (framed : ghost.Framed)
    (held : TieHeld projectionIds reserved 0
      (RouteTie need noCode (RouteStrings program) ghost.headed entry) allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (refines : RouteWarmModuleCallRefinesWith MpzGhost.abstractHeap codes globals need base primitives
      warm program projectionIds P function declaration code) :
    RunsAfterWithReader MpzGhost.abstractHeap scalars codes globals base primitives warm program
      projectionIds P function declaration code reserved allocation state memory :=
  refines.runsAfterWith reads (held.caller closures codes) framed held valid

end

/-- **The start of the initializers.** In the initial world of a module with ground statics the
statics can be read and no cell is filled yet (`RootsReady`), with the first free address as the
base. For every value of the cells. -/
theorem GroundValueInitialWorld.rootsReady {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) (cellValue : Name → SourceValue) :
    RootsReady allocation.sourceNext pointers []
      (Closing.groundCellValue pointers address cellValue)
      (GroundStatics.initialSourceOf allocation.sourceNext objects) := by
  refine ⟨⟨Nat.le_refl _, ?_, ?_⟩, ?_, nofun⟩
  · intro source object lookup
    dsimp only [GroundStatics.initialSourceOf] at lookup ⊢
    split at lookup
    · assumption
    · cases lookup
  · intro source object lookup counted
    have below : source < allocation.sourceNext := by
      dsimp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · assumption
      · cases lookup
    obtain ⟨_, found, uncounted⟩ := world.persistent_below below source rfl
    cases lookup.symm.trans found
    exact absurd uncounted counted
  · intro static member
    rw [Closing.groundCellValue_of_mem member]
    obtain ⟨block, symbol, pointerBlock, allocated, load⟩ := world.1 static member
    exact ⟨world.persistent_below allocated,
      Option.isSome_iff_exists.mpr ⟨_, ite_eq_left allocated⟩⟩

/-- The memory chunk of the slot of a once cell of the type `type`: that of its C type, and the
64-bit word for an object and for every type without a C type. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.typeChunk (type : Expr) :
    Clight.MemoryChunk :=
  match Direct.ofImpureType? type with
  | some .uint8 => .int8Unsigned
  | some .uint16 => .int16Unsigned
  | some .uint32 => .int32
  | some .float64 => .float64
  | some .float32 => .float32
  | _ => .int64

/-- The slot of a value of the type `type` is read at the chunk of the type. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.slotChunk_eq
    {value : SourceValue} {type : Expr} (typed : GeneratedValueType value type) :
    OnceStatics.slotChunk value = OnceStatics.typeChunk type := by
  cases typed with
  | tagged _ _ emission | heap _ _ emission =>
      unfold Direct.ofImpureType at emission
      unfold OnceStatics.typeChunk
      split at emission
      · rename_i found
        cases emission
        rw [found]
        rfl
      · cases emission
  | scalar scalar => cases scalar <;> rfl

/-- The memory chunk of the slot of the cell `name` in the table `cells`, by its type. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.cellChunk
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (name : Name) : Clight.MemoryChunk :=
  OnceStatics.typeChunk (((cells.lookup name).map (·.1)).getD (.bvar 0))

/-- In a table with distinct names, `cellChunk` at a cell is the chunk of its type. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.cellChunk_of_mem
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (distinct : (cells.map (·.1)).Nodup) {cell : Name × Expr × Clight.Ident × Clight.Ident}
    (member : cell ∈ cells) :
    OnceStatics.cellChunk cells cell.1 = OnceStatics.typeChunk cell.2.1 := by
  have found : cells.lookup cell.1 = some cell.2 := by
    induction cells with
    | nil => cases member
    | cons first later ih =>
        rw [List.map_cons, List.nodup_cons] at distinct
        rcases List.mem_cons.mp member with rfl | member
        · simp [List.lookup]
        · have differs : (cell.1 == first.1) = false := by
            rw [beq_eq_false_iff_ne]
            intro same
            exact distinct.1 (same ▸ List.mem_map_of_mem member)
          rw [List.lookup_cons, differs]
          exact ih distinct.2 member
  unfold OnceStatics.cellChunk
  rw [found]
  rfl

/-- The entries of `list` at the positions `positions` are a part of `list`. -/
theorem _root_.List.filterMap_getElem?_subset {α : Type _} (list : List α) (positions : List Nat) :
    positions.filterMap (fun position => list[position]?) ⊆ list := by
  intro entry member
  obtain ⟨position, -, found⟩ := List.mem_filterMap.mp member
  exact List.mem_of_getElem? found

/-- **A once cell whose initializer the counted route certifies is ready** (`CellReady`), at every
entry world. The initializer is the function `function` of the program of `first` at the identifier
`init` (`listed` at a position of `inits`, `defined` at a position of the lowered definitions),
without parameters, for the declaration `declaration` with the name, the type and the body of the
unit. Its module is that of the inputs `ownMembers`, whose bodies have no `del` (`free`), the closed
terms that it reads are parts of `pointers` and `filled` (`within`), and it has the claim of the
counted route (`refines`). For every need, base runtime, program, table and module. -/
theorem CellReady.of_route {base : MpzGhost → Runtime.Interface} {first : Closing.Input}
    {declarations : List (Decl .impure)} {inits : List (Name × Clight.Ident)}
    {members ownMembers : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {unit : CellUnit}
    {init : Clight.Ident} {function : Clight.Function} {declaration : Decl .impure}
    {position index fuel : Nat} (listed : inits[position]? = some (unit.cell.1, init))
    (defined : first.evaluation.lowered.definitions[index]? =
      some (init, .function (.internal function)))
    (parameters : function.parameters = [] ∧ declaration.params.toList = [])
    (recorded : ∀ member ∈ ownMembers, member.declaration ∈ declarations)
    (module : unit.calls = ownMembers.map Closing.Input.declaration)
    (member : declaration ∈ unit.calls)
    (same : declaration.name = unit.cell.1 ∧ declaration.type = unit.cell.2.1 ∧
      declaration.value = .code unit.code)
    (within : ownMembers ⊆ members ∧ unit.pointers ⊆ pointers ∧ unit.cells ⊆ filled)
    (free : delFreeCheck fuel (bodiesOf unit.calls) = true)
    (refines : ∀ value : Name → SourceValue,
      (∀ earlier ∈ unit.cells, GeneratedValueType (value earlier.1) earlier.2.1) →
        RouteTablesModuleCallRefinesOver need base first.program projectionIds ownMembers
          unit.pointers unit.cells value unit.calls function declaration unit.code unit.externs
          unit.smallTags)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CellReady (WithCounts 0 (RouteTie need noCode (RouteStrings first.program)
        (MpzGhost.withMalloc entry entryHeap).headed entry)) first.program
      (base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds declarations inits members pointers filled unit := by
  have inside : ∀ other ∈ unit.calls, other ∈ declarations := by
    rw [module]
    exact List.forall_mem_map.mpr recorded
  have delFree := DelFree.of_bodies free
  refine ⟨function, ownMembers,
    ⟨⟨init, List.mem_of_getElem? listed, first.mem_program (List.mem_of_getElem? defined)
        (.internal (Program.isModuleInitializer_of_parameters_eq_nil parameters.1))⟩,
      parameters.1, ⟨declaration, inside _ member, same.1, same.2.2⟩, inside⟩, within,
    ⟨delFree declaration member unit.code same.2.2, delFree⟩,
    fun value typed state result last execution => ?_⟩
  have run := refines value typed noCode entry entryHeap [] state (Source.Model.enter state) result
    last (by rw [parameters.2]; exact .nil) (by rw [parameters.2]; rfl) execution
  rw [parameters.2, same.2.1] at run
  exact run

/-- A statement about a function after the initializers of its once cells: about the values of the
closed terms, the reserved blocks, and the world, the source state and the memory that the
initializers leave. -/
abbrev AfterCells :=
  (Name → SourceValue) → (Block → Prop) → BlockAllocation → CertiLean.Runtime.State →
    Memory.State → Prop

/-- **The function of a module that builds no closure runs after the initializers**: at every code
map, from every memory reached from the one that they leave where the statics are placed and the
cells filled (`RunsAfterAt`), with no premise on the arguments. With `scalars` every constructor
object of the world has its scalar fields at its block, so the memory after the initializers is one
of these. The module `P` has the inputs `members` and reads the statics `pointers` and the cells
`cells`. Its source model is that of the counted route at the switches `externs` and `smallTags`,
and the runtime is that of the counted route over `base`. -/
def AfterCells.tables (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (externs : Source.Model.Externs) (smallTags scalars : Bool) : AfterCells := fun value reserved world state memory =>
  (scalars = true → ScalarHeapReady world state memory) ∧
    ∀ codes : Name → Value,
      RunsAfterAt scalars codes (GlobalInfo.ofDecls P) base
        ((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers cells value))
        (Closing.TablesWarm members program.input pointers cells value) program projectionIds P
        function declaration code reserved world state memory

/-- **`after` holds wherever the counted route can start**: at every world where the state relation,
the counts and the tie at `noCode` and the ghost of the world's table of digits hold, with valid
reserved blocks, for all values of the cells `cells` of their types. The world after the
initializers is one of these (`InitializersRun.called`). -/
def AfterCells.FromTie (after : AfterCells) (need : RouteConfig) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Prop :=
  ∀ ⦃value : Name → SourceValue⦄ ⦃reserved : Block → Prop⦄
    ⦃entry world : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
    (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
      TieHeld projectionIds reserved 0
        (RouteTie need noCode (RouteStrings program) world.digits.ghost entry) world state memory →
        (∀ block, reserved block → memory.validBlock block) →
          after value reserved world state memory

/-- **The claims of the counted route with closed terms hold after the initializers.** The claim
`RouteTablesModuleCallRefinesOver` at every value of the cells of their types gives
`AfterCells.tables` wherever the counted route can start, at the switch `scalars` of the need
(`reads`), when the tie has the closures of the heap (`closures`). For every need, base runtime,
program, module, tables, function and body. -/
theorem RouteTablesModuleCallRefinesOver.fromTie {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {externs : Source.Model.Externs} {smallTags scalars : Bool} (reads : need.scalars = scalars)
    (closures : (need.drops || need.closures) = true)
    (refines : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
        RouteTablesModuleCallRefinesOver need base program projectionIds members pointers cells
          value P function declaration code externs smallTags) :
    (AfterCells.tables base program projectionIds members pointers cells P function declaration code
      externs smallTags scalars).FromTie need program projectionIds cells :=
  fun _ _ _ _ _ _ typed held valid =>
    ⟨fun on => held.tied.scalarHeap (reads.trans on), fun codes =>
      (refines _ typed codes).runsAfter reads closures held valid⟩

/-- **The runs after the initializers of the once cells, at one start.** The start is the world
`allocation` with the source state `start` at `memory`, where the closed terms `pointers` have the
source addresses `address`. For all values `value`, the address of its object at each closed term,
and each source state `state`: if the initializers `units` run in the source one after another from
`start` to `state` and return these values (`InitializersRun`), then they run in C from `memory` to
a memory `filled` and fill the cells (`InitializersCalled` at their identifiers in `inits`),
`filled` represents `state` in a world where the closed terms are placed and the cells hold their
values, and `after` holds there: a statement about the function, such as that it runs from every
memory reached from there (`AfterCells.tables`). This world has the table of digits of
`allocation`, so the initializers and the function run at the same table. -/
def FilledRunsAt (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (units : List CellUnit)
    (inits : List (Name × Clight.Ident)) (address : Name → SourceAddress)
    (allocation : BlockAllocation) (start : CertiLean.Runtime.State) (memory : Memory.State)
    (after : AfterCells) : Prop :=
  let ghost := (MpzGhost.withMalloc allocation start.heap).headed
  let reserved := Closing.groundCellReserved program.input pointers address (units.map (·.cell))
  ∀ (value : Name → SourceValue) (state : CertiLean.Runtime.State),
    (∀ static ∈ pointers, value static.1 = .heap (address static.1)) →
      InitializersRun value units start state →
        ∃ (world : BlockAllocation) (filled : Memory.State),
          world.digits = allocation.digits ∧
          InitializersCalled program (base ghost) inits value
            (units.map (·.cell)) memory filled ∧
          (∀ codes, ClosureCallerReady projectionIds codes world state filled reserved) ∧
          Closing.TablesWarm members program.input pointers (units.map (·.cell)) value reserved
            world filled ∧
          after value reserved world state filled

/-- **What holds of a function after the initializers of its once cells, from the initial memory.**
  For every table of digits there are the initial memory of `program` and its world with this table,
  with the ground statics `pointers` in it
  (`GroundValueInitialWorld` over `declarations` and `strings`), at which `FilledRunsAt` holds from
  the source state of these statics: for all terminating source runs of the initializers `units`,
  one after another from this state, they run in C from the initial memory and fill the cells, and
  `after` holds at the world that they leave. The tables `ownMembers`, `ownPointers` and `own` of
  the module of the function are parts of `members`, `pointers` and the cells of `units`.

The source runs of the initializers are a hypothesis, as the source run of the function is: the
claim says nothing about an initializer that does not terminate. No premise on the memory is left.
The claim does not say that a call of `lean_obj_once` reaches the filled memory: no lock is taken
while an initializer runs. -/
def FilledCellRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (strings : List (Name × String)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (units : List CellUnit)
    (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  (ownMembers ⊆ members ∧ ownPointers ⊆ pointers ∧ own ⊆ units.map (·.cell)) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (address : Name → SourceAddress)
      (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      allocation.digits = digits ∧
      Global.initialMemory program.input = some memory ∧
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      FilledRunsAt base program projectionIds members pointers units inits address allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects) memory after

/-- **What holds of a function after the initializers of its once cells, which run.** The claim
`FilledCellRuns` at an initial memory from which the initializers `units` have a source run one
after another, so its hypothesis is met there: there are values, the address of its object at each
static, and a source state to which the initializers run and return these values, they run in C from
the initial memory and fill the cells, and `after` holds at the world that they leave. No premise on
the memory and none on the initializers is left. -/
def EvaluatedCellRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (strings : List (Name × String)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (units : List CellUnit)
    (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  (ownMembers ⊆ members ∧ ownPointers ⊆ pointers ∧ own ⊆ units.map (·.cell)) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (address : Name → SourceAddress)
      (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      allocation.digits = digits ∧
      Global.initialMemory program.input = some memory ∧
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      (∃ (value : Name → SourceValue) (state : CertiLean.Runtime.State),
        (∀ static ∈ pointers, value static.1 = .heap (address static.1)) ∧
          InitializersRun value units
            (GroundStatics.initialSourceOf allocation.sourceNext objects) state) ∧
      FilledRunsAt base program projectionIds members pointers units inits address allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects) memory after

/-- **A counted function runs after the initializers of its once cells**: `FilledCellRuns` for a
  module `P` that builds no closure, whose function then refines from every memory reached from the
  filled one (`AfterCells.tables`), with no premise on the memory or on the arguments.

At `externs = .tables gives` the source model of `P` has the calls of the tables of standard externs, and at
`smallTags = true` a `cases` of it reads only tags below `2 ^ 32`. Each initializer has its own
switches (`CellUnit.externs`, `CellUnit.smallTags`). At `scalars = true`, for a function whose
module or whose initializers read a scalar field or compare names, the memories reached from the
filled one are those where each constructor object is placed together with all its scalar fields. -/
def CountedFilledCellRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (strings : List (Name × String)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (units : List CellUnit)
    (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (externs : Source.Model.Externs := .none) (smallTags scalars : Bool := false) : Prop :=
  FilledCellRuns base program projectionIds declarations strings members pointers units inits
    ownMembers ownPointers own
    (.tables base program projectionIds ownMembers ownPointers own P function declaration code
      externs smallTags scalars)

/-- **A counted function runs after the initializers of its once cells, which run**:
`EvaluatedCellRuns` for a module that builds no closure (`AfterCells.tables`), with the switches of
`CountedFilledCellRuns`. No premise on the memory or on the arguments is left, and none on the
initializers. -/
def CountedEvaluatedCellRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (strings : List (Name × String)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (units : List CellUnit)
    (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (externs : Source.Model.Externs := .none) (smallTags scalars : Bool := false) : Prop :=
  EvaluatedCellRuns base program projectionIds declarations strings members pointers units inits
    ownMembers ownPointers own
    (.tables base program projectionIds ownMembers ownPointers own P function declaration code
      externs smallTags scalars)

/-- The switches of the tie in the certificates of a module and of the initializers of its once
cells: every part, so one set serves all of them, and the walk of `lean_mark_persistent` can mark
every object but a closure (`RouteNeeds.filled_marksAll`). The part of the scalar areas is there
only when one of these bodies reads a scalar field or compares names (`scalars`): with it no body
may make a constructor object with a `size_t` field or more than 7 scalar bytes, whose scalar area
`lean_alloc_ctor` leaves undefined. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteNeeds.filled (scalars : Bool) :
    RouteNeeds where
  drops := true
  closures := true
  tags := true
  scalars := scalars
  arrays := true
  bytes := true
  writes := true
  handles := true
  cells := true
  tasks := true

/-- At the switches `RouteNeeds.filled` the walk can mark every object but a closure. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteNeeds.filled_marksAll
    (scalars : Bool) : (RouteNeeds.filled scalars).MarksAll := ⟨rfl, rfl, rfl, rfl⟩

/-- **The counted route after the initializers of the once cells, at one start.** At the world
`allocation` with the source state `start` at `memory`, let the state relation, the counts and the
tie of the route at `noCode` hold (`held`), with the blocks of the closed terms and the cells
reserved, let every source address be persistent (`old`), the closed terms be placed at their source
addresses (`placed`), and each cell be cold when its value has its type (`cold`). Let every
initializer be ready after the cells before it (`ready`). Then a statement that holds wherever the
counted route can start, at all values of the cells `own` of their types, which are among these
(`within`), holds after the initializers (`FilledRunsAt`). For every need at which the walk of
`lean_mark_persistent` can mark every object but a closure, statement, base runtime, program,
module, tables and world. -/
theorem AfterCells.FromTie.filledRunsAt {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {declarations : List (Decl .impure)}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {units : List CellUnit} {inits : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {address : Name → SourceAddress} {allocation : BlockAllocation}
    {start : CertiLean.Runtime.State} {memory : Memory.State}
    (runs : after.FromTie need program projectionIds own) (all : need.MarksAll)
    (distinct : ((units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units,
      static.2 ≠ unit.cell.2.2.1 ∧ static.2 ≠ unit.cell.2.2.2)
    (globals : ∀ identifier block,
      (Global.ofProgram program.input).findSymbol identifier = some block →
        memory.validBlock block)
    (old : ∀ source, source < allocation.sourceNext → start.Persistent (.heap source))
    (held : TieHeld projectionIds
      (Closing.groundCellReserved program.input pointers address (units.map (·.cell))) 0
      (RouteTie need noCode (RouteStrings program)
        (MpzGhost.withMalloc allocation start.heap).headed allocation) allocation start memory)
    (valid : ∀ block,
      Closing.groundCellReserved program.input pointers address (units.map (·.cell)) block →
        memory.validBlock block)
    (placed : (GroundStatics.mk pointers address).Placed program.input
      (Closing.groundCellReserved program.input pointers address (units.map (·.cell))) allocation
      memory)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (cold : ∀ (value : Name → SourceValue), ∀ unit ∈ units,
      GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
        (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none)
          (Closing.groundCellReserved program.input pointers address (units.map (·.cell)))
          allocation memory)
    (ready : CellsReady (WithCounts 0 (RouteTie need noCode (RouteStrings program)
        (MpzGhost.withMalloc allocation start.heap).headed allocation)) program
      (base (MpzGhost.withMalloc allocation start.heap).headed)
      projectionIds declarations inits members pointers [] units)
    (within : own ⊆ units.map (·.cell)) :
    FilledRunsAt base program projectionIds members pointers units inits address allocation start
      memory after := by
  intro value state sameStatics execution
  have framed := MpzGhost.withMalloc_framed allocation start.heap
  have valuesPlaced : (StaticValues.mk pointers value).Placed program.input
      (Closing.groundCellReserved program.input pointers address (units.map (·.cell))) allocation
      memory := by
    intro static member
    obtain ⟨block, symbol, inside, allocated, load⟩ := placed static member
    refine ⟨block, _, symbol, inside, ?_, load, ?_⟩ <;> dsimp only <;>
      rw [sameStatics static member]
    · trivial
    · exact EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩
  obtain ⟨later, filled, -, called, held, stillValid, warm, -, typed⟩ :=
    execution.called framed all ready distinct apart globals old held valid
      (fun member inside => valuesPlaced.placedAt
        (Closing.Input.of_tableObjectsCheck objects member inside)) (cold value)
  have held := held.withDigits allocation.digits
  exact ⟨later.withDigits allocation.digits, filled, rfl, called, held.caller all.2.2.1, warm,
    runs (fun cell member => typed cell (within member)) held stillValid⟩

/-- Each checked slot and its once state are cold in the initial memory when its value has
the declared type. No condition on values of other cells is needed. -/
theorem Closing.Input.coldUnit {input : Closing.Input} {memory : Memory.State}
    {units : List CellUnit}
    (initialized : Global.initialMemory input.program.input = some memory)
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((units.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (units.map (·.cell))) = true)
    (distinctNames : ((units.map (·.cell)).map (·.1)).Nodup)
    (allocation : BlockAllocation) (pointers : List (Name × Clight.Ident))
    (address : Name → SourceAddress) (value : Name → SourceValue) :
    ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm input.program.input (fun _ => none)
        (Closing.groundCellReserved input.program.input pointers address (units.map (·.cell)))
        allocation memory := by
  intro unit member typed entry listed
  have inside := List.mem_map_of_mem (f := (·.cell)) member
  have cold := (input.onceInitialWorld initialized).2 (statics := cellTable [unit.cell] value)
    (chunk := OnceStatics.cellChunk (units.map (·.cell))) allocation
    (fun entry listed => by
      obtain rfl := List.mem_singleton.mp listed
      dsimp only [cellTable]
      rw [OnceStatics.cellChunk_of_mem distinctNames inside, typed.slotChunk_eq]
      exact Nat.le_refl _)
    (List.all_eq_true.mpr fun entry listed => by
      obtain rfl := List.mem_singleton.mp listed
      exact List.all_eq_true.mp cellsChecked _ (List.mem_map_of_mem inside))
  obtain ⟨slot, cell, slotSymbol, -, cellSymbol, -, rest⟩ := cold entry listed
  obtain rfl := List.mem_singleton.mp listed
  have reserved := List.mem_map_of_mem (f := fun entry : Name × Expr × Clight.Ident × Clight.Ident
    => (entry.1, entry.2.2)) inside
  exact ⟨slot, cell, slotSymbol, .inr ⟨_, reserved, .inl slotSymbol⟩, cellSymbol,
    .inr ⟨_, reserved, .inr cellSymbol⟩, rest⟩

/-- **The counted route after the initializers of the once cells, from the initial memory.** Let the
table `pointers` of ground statics and the cells of `units` of the program of `input` pass the
checks of the kernel (`read`, `checked`, `objectsChecked`, `cellsChecked`, `apartChecked`), with
distinct names and identifiers of the cells, and let every initializer be ready after the cells
before it, at every entry world (`ready`): it refines its source body while the earlier cells are
warm. Then a statement about the function that holds wherever the counted route can start (`runs`),
at all values of the cells `own` of its module of their types, holds after the initializers
(`FilledCellRuns`). Each form of the claim of the counted route gives such a statement, for a module
whose tables are among these (`within`). For every need at which the walk of `lean_mark_persistent`
can mark every object but a closure (`RouteNeeds.MarksAll`), statement, base runtime, input, module
and tables. -/
theorem AfterCells.FromTie.filledCellRuns {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true) {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit}
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((units.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (units.map (·.cell))) = true)
    (apartChecked : input.cellsApartCheck names (units.map (·.cell)) = true)
    (distinctNames : ((units.map (·.cell)).map (·.1)).Nodup)
    (distinct : ((units.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    (ready : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CellsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers []
        units)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ∧ own ⊆ units.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    FilledCellRuns base input.program projectionIds
      input.recording.internalized.declarations.toList strings members pointers units inits
      ownMembers ownPointers own after := by
  obtain ⟨memory, initialized, address, allocation, objects, world, objectNotCell, cellsValid, -,
    -⟩ := Closing.Input.coldCellWorld table read checked cellsChecked apartChecked
  -- The initial memory meets the tie, with the blocks of the statics and of the cells reserved.
  have started : StaticStart input.program
      (Closing.groundCellReserved input.program.input pointers address (units.map (·.cell)))
      allocation (GroundStatics.initialSourceOf allocation.sourceNext objects) memory :=
    ⟨_, _, _, _, _, initialized, world, fun block inside => inside.imp_right fun cell =>
      ⟨cellsValid block cell, fun source below equal =>
        objectNotCell source below (equal ▸ cell)⟩, rfl⟩
  refine ⟨within, fun digits => ?_⟩
  -- The same start at the table `digits`.
  have world := world.withDigits digits
  have started := started.withDigits digits
  obtain ⟨callerReady, valid⟩ := started.ready (code := noCode) projectionIds
  refine ⟨memory, address, allocation.withDigits digits, objects, rfl, initialized, world,
    runs.filledRunsAt all distinct ?_
      (fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
        input.programCertificate.definitionNamesNodup initialized symbol)
      (fun _ below => world.persistent_below below)
      ⟨callerReady.1, callerReady.2.1,
        ClosureStaticReached.routeTie (.start started) fun _ => started.scalarHeapReady⟩
      valid (world.1.mono fun _ => .inl) objectsChecked ?_ (ready _ _) within.2.2⟩
  · -- The identifiers of the cells are apart from those of the statics.
    intro static member unit inside
    obtain ⟨named, namedMember, rfl⟩ := List.mem_map.mp (table ▸ member)
    have identifiers := (Closing.Input.of_cellsApartCheck apartChecked unit.cell
      (List.mem_map_of_mem inside) named namedMember).2
    exact ⟨fun same => (identifiers _ (.inl rfl)).1 same.symm,
      fun same => (identifiers _ (.inr rfl)).1 same.symm⟩
  · exact Closing.Input.coldUnit initialized cellsChecked distinctNames _ pointers address

/-- **The hypothesis of `FilledCellRuns` is met** when every initializer has its source runs after
the cells before it (`CellsSource`), as one evaluation of its body gives them
(`CellSource.of_initializerRun`): at the initial world there are values, the address of its object
at each static, and a last state with which the initializers run (`InitializersRun`). For every
program, table and list of initializers. -/
theorem GroundValueInitialWorld.exists_initializersRun {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) {units : List CellUnit}
    (sources : ∀ base, CellsSource base pointers [] [] units)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.1 ≠ unit.cell.1)
    (distinct : ((units.map (·.cell)).map (·.1)).Nodup) :
    ∃ value state, (∀ static ∈ pointers, value static.1 = .heap (address static.1)) ∧
      InitializersRun value units (GroundStatics.initialSourceOf allocation.sourceNext objects)
        state := by
  obtain ⟨value, state, statics, -, runs, -⟩ :=
    (sources allocation.sourceNext).exists_run apart distinct (world.rootsReady fun _ => .erased)
      nofun nofun
  exact ⟨value, state, fun static member =>
    (statics static member).trans (Closing.groundCellValue_of_mem member), runs⟩

/-- **The claim from the filled once cells without a hypothesis on the initializers**: the claim
`FilledCellRuns` and the source runs of every initializer after the cells before it (`sources`) give
`EvaluatedCellRuns`, when the names of the cells are distinct from each other and from those of the
statics. For every program, table, module and statement. -/
theorem FilledCellRuns.evaluated {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {declarations : List (Decl .impure)}
    {strings : List (Name × String)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit}
    {inits : List (Name × Clight.Ident)} {ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)} {after : AfterCells}
    (claim : FilledCellRuns base program projectionIds declarations strings members pointers units
      inits ownMembers ownPointers own after)
    (sources : ∀ base, CellsSource base pointers [] [] units)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.1 ≠ unit.cell.1)
    (distinct : ((units.map (·.cell)).map (·.1)).Nodup) :
    EvaluatedCellRuns base program projectionIds declarations strings members pointers units inits
      ownMembers ownPointers own after := by
  obtain ⟨within, claim⟩ := claim
  refine ⟨within, fun digits => ?_⟩
  obtain ⟨memory, address, allocation, objects, same, initialized, world, runs⟩ := claim digits
  exact ⟨memory, address, allocation, objects, same, initialized, world,
    world.exists_initializersRun sources apart distinct, runs⟩

end CertiLean.EndToEnd
