/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Cached.StorageCalls
public import CertiLean.Tactic.Certify.Cached.Claim

/-! # The actual ordered Clight calls and stores retain a readable graph -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- An initializer can run at any world holding the preceding tables. Its
entire execution retains the strings, including those never read in C. -/
theorem readyWithBytes {need : RouteConfig} {projectionIds : ProjectionHeaderClight.Identifiers}
    {base : MpzGhost → Runtime.Interface} {first : Closing.Input}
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
        ReadableTables need base first.program projectionIds ownMembers
          unit.pointers unit.cells value unit.calls function declaration unit.code unit.externs
          unit.smallTags)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CellReady (WithCounts 0 (RouteTie need noCode True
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
  have run := refines value typed entry entryHeap [] state (Source.Model.enter state) result
    last (by rw [parameters.2]; exact .nil) (by rw [parameters.2]; rfl) execution
  rw [parameters.2, same.2.1] at run
  exact run

/-- The tables use reserved global blocks and the graph supplies every view read. -/
def retained : AfterCells := fun _ reserved a s memory =>
  (∀ b, reserved b → memory.validBlock b) ∧ Placed a s memory

/-- Only the fields needed by the decoder have to survive projection from
the full initializer invariant. -/
private theorem observed {need : RouteConfig} {a entry : BlockAllocation}
    {s : CertiLean.Runtime.State} {memory : Memory.State} {ghost : MpzGhost}
    (scalars : need.scalars = true) (arrays : need.arrays = true)
    (held : RouteTie need noCode True ghost entry a s memory) :
    RouteTie layout noCode True ghost entry a s memory where
  mpz := held.mpz
  scalarHeap := fun _ => held.scalarHeap scalars
  reads := fun _ => held.reads arrays
  released := nofun
  scalarHeaders := nofun
  closureHeap := nofun
  others := nofun
  byteSpace := nofun
  byteOwner := nofun
  byteArrays := nofun
  floatArrays := nofun
  stringCaps := nofun
  stringAreas := nofun
  arrayWrites := nofun
  externals := nofun
  cellWrites := nofun
  tasks := nofun

/-- Check the initial world against the static objects, run the assignments
and once initializers at one runtime, and keep all observable bytes through
each call and store. The order is the source replay order. -/
theorem withBytes {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (free : plan.closureFree = true)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (checked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    (scalars : need.scalars = true) (arrays : need.arrays = true)
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      InitializerOrder.Ready (WithCounts 0 (RouteTie need noCode True
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers [] order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell)) :
    OrderedRuns base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members units order inits ownMembers ownPointers own retained := by
  subst pointers units
  refine ⟨rfl, within, fun digits => ?_⟩
  obtain ⟨memory, first, table, start, old, held, valid, placed⟩ :=
    input.constantStart digits need projectionIds (constants := order.assignments)
      (cells := order.cells) sound free reads disjoint
  subst table
  refine ⟨memory, first, rfl, start, ?_⟩
  dsimp only
  intro value final same source
  obtain ⟨types, slots⟩ := of_constantCheck start.1 checked
  obtain ⟨unique, distinct, separate⟩ := List.nodup_append.mp apart
  have values := GroundStatics.placedValues placed same
  have globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      b.toNat < first.targetNext.toNat := by
    rw [← held.relation.targetNext_eq]
    exact fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup start.1 symbol
  rw [List.map_append, List.map_append, List.nodup_append] at distinctNames
  have bytes := start.2.1.writerTie (input := input) start.1 need True
    (MpzGhost.withMalloc first plan.state.heap).headed
  obtain ⟨world, last, called, tied, good, tables, _⟩ :=
    InitializerOrder.run (MpzGhost.withMalloc_framed first plan.state.heap) all source
      (ready first plan.state.heap) globals unique types distinct
      (fun static listed cell member =>
        let h := separate _ (List.mem_map_of_mem listed)
        ⟨h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_self⟩),
          h _ (List.mem_flatMap.mpr ⟨cell, member, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩)
      nofun (.refl _) old ⟨held.relation, held.counts, bytes⟩ valid
      (fun member h => values.placedAt (Closing.Input.of_tableObjectsCheck objectsChecked member h))
      (.nil rfl) (slots _ _ _ _)
      (fun u h t => (Closing.Input.coldUnit start.1 defined distinctNames.2.1 first _ _ value
        u h t).mono fun _ => .inl)
  have view : TieHeld projectionIds _ 0
      (RouteTie layout noCode True first.digits.ghost first) world final last :=
    ⟨tied.relation, tied.counts, observed scalars arrays tied.tied⟩
  have tied := tied.withDigits first.digits
  exact ⟨world.withDigits first.digits, last, rfl, called, tied.caller all.2.2.1, tables,
    good, (view.heapHeld good).objects⟩

end CertiLean.EndToEnd.Cached
