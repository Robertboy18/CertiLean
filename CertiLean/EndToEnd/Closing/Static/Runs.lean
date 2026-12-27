/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameTable
public import CertiLean.EndToEnd.Closing.CompleteReached
public import CertiLean.EndToEnd.Closing.Static.ByteArea
public import CertiLean.EndToEnd.Closing.Static.Tie
public import CertiLean.EndToEnd.Contract.TablesInitial
public import CertiLean.Tactic.Certify.Route.Closures

/-!
# The claims of the counted route from the statics of the program

A body that reads closed terms has its claim from the memories where these are placed
(`Closing.TablesWarm`). In the initial memory of a program they are: this module proves the claims
of the counted route from there, with no premise on the memory, for closed terms of every kind of
static object and at every form of the claim.

* `ReachedFrom.warm`: a premise on the reserved blocks holds at every memory reached without a store
  into them.
* `StaticPlan.statics`, `StaticPlan.readsCheck`: closed terms with their C names as a table of
  statics of a plan, and the check that each pointer global points to a static of the plan.
  `Closing.Input.staticWorld_placed`: they are placed in the initial memory.
* `StaticPlan.Built`: the memories built from the statics: the initial memory of the program at the
  world of its statics, and all that placed closures and complete constructor objects reach from it.
* `StaticRunsAt`: **a function runs from every memory built from the statics**, at one code map; the
  initial memory is one of them. `StaticModuleRunsAt` states it for a function of a module of the
  counted route.
* `RouteWarmModuleCallRefinesAt.staticRuns`: the claim of the counted route at a code map gives
  `StaticModuleRunsAt` there, for bodies that read scalar fields too. Its cases are
  `HeaderRouteTablesModuleCallRefines.staticRuns`,
  `HeaderRouteBuiltModuleCallRefines.staticRuns` and
  `HeaderRouteClosuresModuleCallRefines.staticRuns`, at every code map with the code pointers of the
  program.
* `StaticPlan.ofTables`, `StaticPlan.namedCheck`: a plan from tables, and the check that its
  closures are of functions that the function table names.

All results hold for every program, plan of its statics, module, function and body. They are claims
about the calls of a function, not about the startup of the program: a function whose module reads a
once cell has its claim after the initializers (`CountedFilledCellRuns`).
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
open CertiLean.EmitC.ToClight
open CertiLean.ListPositions (allAt allAt_sound)

/-! ## Memories reached without a store into the reserved blocks -/

section Reached

variable {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- A memory reached with stores into the blocks of `smaller` is reached with stores into those of a
larger set. -/
theorem ReachedFrom.mono {smaller larger : Block → Prop}
    (within : ∀ block, smaller block → larger block)
    (reached : ReachedFrom initial code smaller allocation state memory) :
    ReachedFrom initial code larger allocation state memory := by
  induction reached with
  | start started => exact .start started
  | place _ arityFit numFixedFit codePointer lengths related objects allocated set ih =>
      exact .place ih arityFit numFixedFit codePointer lengths related objects allocated set
  | construct _ readiness arity lengths related objects allocated ih =>
      exact .construct ih readiness arity lengths related objects allocated
  | setScalar _ step ih => exact .setScalar ih step
  | store _ frontier agrees ih =>
      exact .store ih frontier fun block outside => agrees block fun inside =>
        outside (within block inside)

/-- **A premise on the reserved blocks holds at every memory reached without a store into them.**
Let `warm` pass to later worlds and to memories that keep the reserved blocks (`WarmTransport`), and
let every start meet the caller conditions and `warm` at `reserved`. Then `warm` holds at everything
reached from there by placed closures, constructor objects and stores into their scalar areas: each
step keeps the reserved blocks. For every start, code map and set of reserved blocks. -/
theorem ReachedFrom.warm {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) {reserved : Block → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (warmed : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory → warm reserved allocation memory)
    (reached : ReachedFrom initial code (fun _ => False) allocation state memory) :
    warm reserved allocation memory := by
  have ready := fun {allocation state memory}
      (reached : ReachedFrom initial code (fun _ => False) allocation state memory) =>
    (reached.mono (larger := reserved) fun _ => False.elim).ready started
  induction reached with
  | start start => exact warmed start
  | place reached _ _ codePointer lengths related objects allocated set holds =>
      obtain ⟨_, preservation, _⟩ := ClosureRuntimeLayer.closureInitialization_memory codePointer
        lengths related objects allocated set
      exact transport _ _ _ _ _ holds (BlockAllocation.extend_extends _)
        (preservation.preservesReservedBlocks (ready reached).2)
  | @construct _ _ memory allocatedMemory _ _ targets reached _ _ _ _ _ allocated holds =>
      have preservation : memory.PreservesExistingBlocks
          (storeObjectFields memory.nextBlock 0 targets allocatedMemory) :=
        preservesExistingBlocks_storeObjectFields (by simp [Memory.State.validBlock]) 0 targets
          allocatedMemory allocated.preservesExistingBlocks
      exact transport _ _ _ _ _ holds (BlockAllocation.extend_extends _)
        (preservation.preservesReservedBlocks (ready reached).2)
  | setScalar reached step holds =>
      have relation := (ready reached).1.1
      refine transport _ _ _ _ _ holds (.refl _)
        ⟨Nat.le_of_eq (congrArg _ step.nextBlock_eq.symm), fun block inside => ?_⟩
      cases step with
      | intro found _ _ _ _ _ stored =>
          refine Memory.State.store_agreesAt_of_ne ?_ stored
          rintro rfl
          exact relation.avoidsReserved _ (relation.heapAddressBelow found) inside
  | store _ frontier agrees holds =>
      exact transport _ _ _ _ _ holds (.refl _)
        ⟨Nat.le_of_eq (congrArg _ frontier.symm), fun block _ => agrees block id⟩

end Reached

/-! ## The closed terms at the statics of a plan -/

attribute [local instance high] Utf8.Name.bytesDecEq Utf8.Name.bytesBEq in
/-- The closed terms `names`, each with its C name, as a table of statics: the identifiers of their
pointer globals, and for each the source address of the static of `plan` to which its pointer global
points (`pointerPosition?`). -/
def StaticPlan.statics (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) : GroundStatics where
  pointers := names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2)
  address := fun name => ((names.lookup name).bind (pointerPosition? items)).elim 0 plan.address

/-- The source value of each closed term of `names`: the heap address of its static. -/
def StaticPlan.value (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (name : Name) : SourceValue :=
  .heap ((plan.statics items names).address name)

attribute [local instance high] KeyTrie.decideMember in
/-- The check that each closed term of `names`, which has one C name, has a pointer global that
points to a static of the plan. The closed terms, the globals and the positions of the plan are looked
up in one index each. -/
noncomputable def StaticPlan.readsCheck (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) : Bool :=
  let table := NameTable.ofList (NameTable.depthFor names.length) names
  names.all fun entry =>
    (table.find entry.1).any (fun cName => Utf8.nameNumber cName == Utf8.nameNumber entry.2) &&
      match pointerPosition? items entry.2 with
      | some position => decide (position ∈ plan.positions)
      | none => false

/-- `readsCheck` is sound: the address of each closed term is that of a static of the plan to which
its pointer global points. -/
theorem StaticPlan.of_readsCheck {plan : StaticPlan} {items : List Surface.ExternalItem}
    {names : List (Name × String)} (checked : plan.readsCheck items names = true)
    {entry : Name × String} (member : entry ∈ names) :
    ∃ position ∈ plan.positions, pointerPosition? items entry.2 = some position ∧
      (plan.statics items names).address entry.1 = plan.address position := by
  have here := List.all_eq_true.mp checked entry member
  simp only [Bool.and_eq_true, NameTable.find_ofList, Option.any_eq_true, beq_iff_eq,
    Utf8.nameNumber_inj] at here
  obtain ⟨⟨_, named, rfl⟩, points⟩ := here
  split at points
  · rename_i position found
    exact ⟨position, of_decide_eq_true (inst := _) points, found, by
      unfold StaticPlan.statics
      rw [Utf8.Name.bytesBEq_eq]
      simp only [named, Option.bind_some, found, Option.elim_some]⟩
  · cases points

/-- **The closed terms are placed in the initial memory.** In a world of the statics at the initial
memory of the program of `input`, the closed terms `names` whose pointer globals point to statics of
the plan are placed (`GroundStatics.Placed`), with the blocks of these pointer globals as the
reserved set; each of these is a valid block that no static has. -/
theorem Closing.Input.staticWorld_placed (input : Closing.Input) {memory : Memory.State}
    (initialized : Global.initialMemory input.program.input = some memory) {plan : StaticPlan}
    {codes : Name → Value} {allocation : BlockAllocation}
    (world : StaticWorld input.program.input input.programCertificate.surfaceUnit.items codes plan
      allocation memory) {names : List (Name × String)}
    (checked : plan.readsCheck input.programCertificate.surfaceUnit.items names = true) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    statics.Placed input.program.input (statics.PointerBlock input.program.input) allocation
        memory ∧
      ∀ block, statics.PointerBlock input.program.input block →
        memory.validBlock block ∧
          ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block := by
  constructor
  · intro entry member
    obtain ⟨named, namedIn, rfl⟩ := List.mem_map.mp member
    obtain ⟨position, inPlan, found, address_eq⟩ := StaticPlan.of_readsCheck checked namedIn
    obtain ⟨block, symbol, -, below, load, -⟩ :=
      input.programCertificate.staticWorld_pointer initialized world found inPlan
    refine ⟨block, symbol, ⟨_, member, symbol⟩, ?_⟩
    rw [address_eq]
    exact ⟨below, load⟩
  · rintro block ⟨entry, member, symbol⟩
    obtain ⟨named, namedIn, rfl⟩ := List.mem_map.mp member
    obtain ⟨position, inPlan, found, -⟩ := StaticPlan.of_readsCheck checked namedIn
    obtain ⟨other, otherSymbol, valid, -, -, outside⟩ :=
      input.programCertificate.staticWorld_pointer initialized world found inPlan
    cases symbol.symm.trans otherSymbol
    exact ⟨valid, outside⟩

/-! ## The memories built from the statics -/

/-- **The memories built from the statics of a program**, at the code map `codes`: the initial
memory of `program` at a world of the statics of `plan` (`StaticPlan.Start`), and every memory
reached from there by emitted closure placements and constructor objects that are placed with all
their scalar fields (`CompleteFrom`), without a store into the blocks `reserved`. -/
def StaticPlan.Built (plan : StaticPlan) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (codes : Name → Value) (reserved : Block → Prop) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  CompleteFrom program.composites (plan.Start program.input items codes reserved) codes
    fun _ => False

/-- **A function runs from every memory built from the statics**, at the code map `codes`. The
initial memory of `program`, at the source state `plan.state` of its statics, is such a memory. And
every terminating run of `code` in the model of `primitives`, entered with arguments of the
parameter types of `declaration` in any source state `state`, to `result` in `bodyState` gives the
Clight call of `function` in the model of the runtime `runtime allocation state.heap` from every
built memory with the source state `state`, with argument values related to `entries arguments` and
cast to the parameter types, at every caller frame: it steps back to the caller with the result in
the temporary, in a world extending the caller's whose final memory keeps the `reserved` blocks and
is related to `Source.Model.leave state bodyState`, with the result value related to `result`, which
has the generated type of the result type of `declaration`. Nothing is assumed of the memory or of
the arguments. -/
def StaticRunsAt (codes : Name → Value) (plan : StaticPlan) (program : CheckedProgram)
    (items : List Surface.ExternalItem) (reserved : Block → Prop)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  (∃ allocation memory, plan.Built program items codes reserved allocation plan.state memory) ∧
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model primitives) .empty entryState code
          (.returned result bodyState) →
      ∀ (allocation : BlockAllocation) (memory : Memory.State) (argumentValues : List Value),
        plan.Built program items codes reserved allocation state memory →
        allocation.ArgumentsRelation (entries arguments) argumentValues →
        ArgumentsCasted program (runtime allocation state.heap) memory
          (function.parameters.map Prod.snd) argumentValues →
        ∀ (caller : Clight.Function)
          (callerLocals : ClightSemantics.LocalEnvironment
            (clightModel program (runtime allocation state.heap)))
          (callerTemps : ClightSemantics.TempEnvironment
            (clightModel program (runtime allocation state.heap)))
          (continuation : ClightSemantics.Continuation
            (clightModel program (runtime allocation state.heap)))
          (temporary : Clight.Ident),
          ClightCallReturns program (runtime allocation state.heap) projectionIds reserved reserved
            function argumentValues caller callerLocals callerTemps continuation temporary memory
            allocation (GeneratedValueType · declaration.type)
            (Source.Model.leave state bodyState) result

/-- `StaticRunsAt` for a function of the module `P` of the program of `input` that reads the closed
terms `names`, at the code map `codes`: the blocks of the pointer globals of these terms are
reserved, the runtime is that of the counted route over `base`, and the calls of the source
primitives `primitives` are closed over `P`, with the arities `globals` of the partial
applications. -/
def StaticModuleRunsAt (codes : Name → Value) (globals : GlobalInfo)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  StaticRunsAt codes plan input.program input.programCertificate.surfaceUnit.items
    ((plan.statics input.programCertificate.surfaceUnit.items names).PointerBlock
      input.program.input)
    (fun entry entryHeap =>
      base (MpzGhost.withMalloc entry entryHeap).headed)
    projectionIds (primitives.closeCallsAt globals P) (nonvoidEntries declaration.params.toList)
    function declaration code

/-- **The claim of the counted route from the statics, at one code map.** Let `plan` be a sound plan
of the statics of the program of `input`, let `codes` give the functions of its closures their code
(`coded`), and let the pointer globals of the closed terms `names` point to statics of the plan
(`reads`), at object types in the direct context of every member (`objects`). Then the claim of the
counted route at `codes`, whose body reads the closed terms `names` and no once cell, at the
addresses of their statics, gives `StaticModuleRunsAt`: from the initial memory, and from every
memory built from it, with no premise on the memory or on the arguments. For every need, table of
arities, base runtime, source primitives, projection identifiers, module, function and body. -/
theorem RouteWarmModuleCallRefinesAt.staticRuns {codes : Name → Value} {globals : GlobalInfo}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {plan : StaticPlan} {names : List (Name × String)} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck members
      (plan.statics input.programCertificate.surfaceUnit.items names).pointers = true)
    (refines : RouteWarmModuleCallRefinesAt codes globals need base primitives
      (Closing.TablesWarm members input.program.input
        (plan.statics input.programCertificate.surfaceUnit.items names).pointers []
        (plan.value input.programCertificate.surfaceUnit.items names))
      input.program projectionIds P function declaration code) :
    StaticModuleRunsAt codes globals base primitives input plan names projectionIds P function
      declaration code := by
  unfold StaticModuleRunsAt
  generalize items_eq : input.programCertificate.surfaceUnit.items = items at *
  -- A start meets the caller conditions, at every set of reserved blocks.
  have ready : ∀ {reserved : Block → Prop} {allocation : BlockAllocation}
      {state : CertiLean.Runtime.State} {memory : Memory.State},
      plan.Start input.program.input items codes reserved allocation state memory →
        ClosureCallerReady projectionIds codes allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block := by
    rintro reserved allocation _ memory ⟨-, world, outside, rfl⟩
    exact ⟨world.closureCallerReady fun source below inside =>
        (outside _ inside).2 source below rfl,
      fun block inside => (outside block inside).1⟩
  have unreserved : ∀ {reserved : Block → Prop} {allocation : BlockAllocation}
      {state : CertiLean.Runtime.State} {memory : Memory.State},
      plan.Start input.program.input items codes reserved allocation state memory →
        ClosureCallerReady projectionIds codes allocation state memory (fun _ => False) ∧
          ∀ block, False → memory.validBlock block := fun start =>
    ⟨(ready start).1.mono fun _ => False.elim, fun _ => False.elim⟩
  -- The closed terms are placed at a start.
  have warmed : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State},
      plan.Start input.program.input items codes
          ((plan.statics items names).PointerBlock input.program.input) allocation state memory →
        Closing.TablesWarm members input.program.input (plan.statics items names).pointers []
          (plan.value items names) ((plan.statics items names).PointerBlock input.program.input)
          allocation memory := by
    rintro allocation state memory ⟨initialized, world, -, -⟩
    subst items_eq
    have placed : (StaticValues.mk
        (plan.statics input.programCertificate.surfaceUnit.items names).pointers
        (plan.value input.programCertificate.surfaceUnit.items names)).Placed input.program.input
        ((plan.statics input.programCertificate.surfaceUnit.items names).PointerBlock
          input.program.input) allocation memory := by
      intro entry member
      obtain ⟨block, symbol, pointerBlock, allocated, load⟩ :=
        (input.staticWorld_placed initialized world reads).1 entry member
      exact ⟨block, _, symbol, pointerBlock, trivial, load,
        EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩⟩
    exact ⟨fun member inside => placed.placedAt
      (Closing.Input.of_tableObjectsCheck objects member inside), nofun⟩
  constructor
  · -- The initial memory is a start.
    subst items_eq
    obtain ⟨memory, initialized, allocation, world⟩ := input.staticWorld sound
    have world := world codes coded
    exact ⟨allocation, memory, .start
      ⟨initialized, world, (input.staticWorld_placed initialized world reads).2, rfl⟩
      ((world.routeTie ⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ True
        (MpzGhost.withMalloc allocation plan.state.heap)).scalarHeap rfl)⟩
  · intro arguments state entryState result bodyState typed bound execution allocation memory
      argumentValues built related casted caller callerLocals callerTemps continuation temporary
    refine refines.runFrom
      (start := fun reserved => plan.Start input.program.input items codes reserved)
      (held := fun state reserved allocation memory =>
        reserved = (plan.statics items names).PointerBlock input.program.input ∧
          plan.Built input.program items codes reserved allocation state memory)
      ready ?_ ⟨?_, ?_⟩ typed bound execution _ allocation memory argumentValues
      ((built.reachedFrom unreserved).mono fun _ => False.elim) ⟨rfl, built⟩ related casted caller
      callerLocals callerTemps continuation temporary
    · rintro reserved allocation _ memory ⟨initialized, world, -, rfl⟩
      subst items_eq
      exact ⟨allocation, world.writerTie (input := input) initialized _ _ _⟩
    · rintro state _ allocation memory ⟨rfl, built⟩
      exact (built.reachedFrom unreserved).warm
        (Closing.tablesWarm_transport members input.program.input _ [] _) ready warmed
    · rintro - state _ allocation memory ⟨rfl, built⟩
      exact built.scalarHeapReady unreserved

/-! ## The forms of the claim at the inline-closure header

The premises are those of `RouteWarmModuleCallRefinesAt.staticRuns`, for the table `pointers` of the
closed terms `names` and their addresses `value`, with the function table `context` naming the
functions of the closures of the plan (`StaticPlan.Named`). The closed terms may be static
closures. The runtime is any one of the claims, with the contracts `asked` (`RouteRuntime`). At
`externs = .tables gives` the source model has the calls of the tables of standard externs, and the
runtime their contracts, and at `smallTags = true` a `cases` reads only tags below `2 ^ 32`, as in the
claims. -/

section Forms

variable {need : RouteConfig} {input : Closing.Input} {context : Direct.Context}
  {members : List Closing.Input} {plan : StaticPlan} {names : List (Name × String)}
  {pointers : List (Name × Clight.Ident)} {value : Name → SourceValue} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {code : Code .impure} {externs : Source.Model.Externs} {smallTags : Bool}
  {asked : List Contract.Entry} {base : MpzGhost → Concrete.Runtime.Interface}
  (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
  (values : value = plan.value input.programCertificate.surfaceUnit.items names)
  (sound : plan.Sound input.programCertificate.surfaceUnit.items) (named : plan.Named context)
  (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
  (objects : Closing.Input.tableObjectsCheck members pointers = true)

include table values sound named reads objects

/-- **The claim of a module that builds closures and applies none, from the statics**: at every code
map with the code pointers of the program, from the initial memory and every memory built from it
(`StaticModuleRunsAt`), with no premise on the memory or on the arguments. -/
theorem HeaderRouteBuiltModuleCallRefines.staticRuns
    (refines : HeaderRouteBuiltModuleCallRefines need input.program context members pointers []
      value globals P function declaration code externs smallTags asked)
    (runtime : RouteRuntime input.program base externs asked) :
    ∀ codes : Name → Value, CodePointers input.program context codes →
      StaticModuleRunsAt codes globals base
        ((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers [] value))
        input plan names
        Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code := by
  subst table values
  exact fun codes codePointers =>
    (refines base runtime codes codePointers).staticRuns sound (named.codesAt codePointers) reads objects

/-- **The claim of a module that builds no closure, from the statics**: that of
`HeaderRouteBuiltModuleCallRefines.staticRuns` at the arities of the declarations of the module. -/
theorem HeaderRouteTablesModuleCallRefines.staticRuns
    (refines : HeaderRouteTablesModuleCallRefines need input.program members pointers [] value P
      function declaration code externs smallTags asked)
    (runtime : RouteRuntime input.program base externs asked) :
    ∀ codes : Name → Value, CodePointers input.program context codes →
      StaticModuleRunsAt codes (GlobalInfo.ofDecls P) base
        ((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers [] value))
        input plan names
        Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code :=
  HeaderRouteBuiltModuleCallRefines.staticRuns table values sound named reads objects
    (fun base runtime codes _ => refines base runtime codes) runtime

/-- **The claim of a module that builds and applies closures, from the statics**
(`StaticModuleRunsAt`), at every code map with the code pointers of the program and every nesting
depth of the applications, for the calls of the closures of other functions than `built`, one
relation for each depth, that meet `RouteForeignClosuresAt` at each depth up to that one: the
premise of `HeaderRouteClosuresModuleCallRefines.reachedRuns`, at the placed statics. -/
theorem HeaderRouteClosuresModuleCallRefines.staticRuns {built : List Name}
    (refines : HeaderRouteClosuresModuleCallRefines need input.program context members pointers []
      value globals built P function declaration code externs smallTags asked)
    (runtime : RouteRuntime input.program base externs asked) :
    ∀ codes : Name → Value, CodePointers input.program context codes →
      ∀ (calls : Nat → SourceCalls) (depth : Nat),
        (∀ below ≤ depth,
          RouteForeignClosuresAt need base input.program
            Program.GeneratedMainInlineHeader.identifiers.projection codes built
            (Closing.TablesWarm members input.program.input pointers [] value) (calls below)
            below) →
          StaticModuleRunsAt codes globals
            (nestedRouteBase input.program base (depth + 1))
            (((Source.Model.routePrims externs smallTags).withWarmCells
              (Closing.tablesStored pointers [] value)).withApplyClosure
                (MatchedApplyClosure
                  (gradedCalls
                    ((Source.Model.routePrims externs smallTags).withWarmCells
                      (Closing.tablesStored pointers [] value))
                    globals P built calls depth)))
            input plan names Program.GeneratedMainInlineHeader.identifiers.projection P function
            declaration code := by
  subst table values
  exact fun codes codePointers calls depth foreign =>
    (refines base runtime codes codePointers _ (Closing.tablesWarm_transport _ _ _ _ _)
      (Closing.tablesWarm_mono _ _ _ _ _) (fun _ _ _ held => held) calls depth foreign).staticRuns
        sound (named.codesAt codePointers) reads objects

end Forms

/-! ## A plan from tables -/

/-- The plan of the statics at the positions `positions` of `items`, with the numbers of `size_t`
fields and scalar bytes of its constructors from the table `splits` (none for a position that it
does not have) and the Lean names of the C functions from the table `functions`. -/
def StaticPlan.ofTables (items : List Surface.ExternalItem) (positions : List Nat)
    (splits : List (Nat × Nat × Nat)) (functions : List (String × Name)) : StaticPlan where
  positions
  table := shapeTable items
  split := fun position => (splits.lookup position).getD (0, 0)
  function := fun cName => (functions.lookup cName).getD .anonymous

/-- The check of `StaticPlan.Named`: the table of `context` gives the function of each closure of
the plan its C function, whose C types translate (`papSourceCheck`). -/
def StaticPlan.namedCheck (plan : StaticPlan) (context : Direct.Context) : Bool :=
  allAt (fun _ shape =>
    match shape with
    | some (.closure cName _ _) =>
        match Direct.requireFunction context (plan.function cName) with
        | .ok info => papSourceCheck info && info.cName == cName
        | .error _ => false
    | _ => true) 0 plan.table plan.positions

/-- `namedCheck` is sound. -/
theorem StaticPlan.named_of_check {plan : StaticPlan} {context : Direct.Context}
    (checked : plan.namedCheck context = true) : plan.Named context := by
  intro position member cName arity fixed shape_eq
  obtain ⟨shape, found, here⟩ := (allAt_sound checked).2 position member
  rw [StaticPlan.shape?, found] at shape_eq
  cases (shape_eq : shape = _)
  dsimp only at here
  split at here
  · rename_i info require
    simp only [Bool.and_eq_true, beq_iff_eq] at here
    obtain ⟨source, rfl⟩ := here
    unfold papSourceCheck at source
    split at source
    · rename_i resultType argumentTypes resultEmission argumentEmission
      obtain ⟨-, translated⟩ := Bool.and_eq_true _ _ ▸ source
      split at translated
      · rename_i functionType translation
        exact ⟨info,
          { requireFunctionEmission := require
            surfaceResultType := resultType
            surfaceArgumentTypes := argumentTypes
            resultTypeEmission := resultEmission
            argumentTypesEmission := argumentEmission
            identifier := LP64ClightContext.sourceIdentifier info.cName
            clightFunctionType := functionType
            identifierResolution := rfl
            functionTypeTranslation := translation }, rfl⟩
      · cases translated
    · cases source
  · cases here

end CertiLean.EndToEnd
