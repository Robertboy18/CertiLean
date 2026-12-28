/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Use
public import CertiLean.EndToEnd.Closing.Route.StartupFrame

/-!
# Ordered initialization with one supplied root

The source replay and the Clight calls use the reader's original file.
The reserved slot is untouched throughout. A definition has its own
writable word. An external uses the separate checked link.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Replay the ordered direct and once initializers at the code map used
by the reader. Both the original and linked initial memories are explicit.
The reader runs at every supplied root with the actual startup results. -/
def Origin.Ordered (origin : Origin) (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (arities : CellUnit → GlobalInfo) (own : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (ids : ProjectionHeaderClight.Identifiers) (base : MpzGhost → Runtime.Interface)
    (need : RouteNeeds) (access : Bool) (after : AfterCells) : Prop :=
  let p := input.program.input
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  let available := statics.pointers ++ order.assignments.map CellUnit.pointer
  let filled := order.cells.map (·.cell)
  units = order.units ∧ own ⊆ members ∧ cells ⊆ filled ∧
  origin.check input key = true ∧ untouched key order = true ∧
  coversWarm key pointers available cells = true ∧
  directAccess (own.map Closing.Input.declaration) = access ∧
  ∀ digits : DigitTable, ∃ orig slot linked first value final world last fuel,
    let ghost := (MpzGhost.withMalloc first plan.state.heap).headed
    let state := CellReplay.Stored.view (σ := CellReplay.Cached) final
    let reserve := kept p statics order slot
    first.digits = digits ∧ world.digits = digits ∧
    plan.Start p items codes (constantReserved p statics.pointers statics.address
      order.assignments order.cells) first plan.state orig ∧
    origin.Storage input key slot orig linked ∧
    (∀ x ∈ statics.pointers, value x.1 = .heap (statics.address x.1)) ∧
    CellReplay.Replayed (CellBuilder.replay first.sourceNext fuel arities) value units
      (CellReplay.Cached.ofState plan.state) final ∧
    order.Called input.program (base ghost) inits value orig last ∧
    TieHeld ids reserve 0 (RouteTie need codes (RouteStrings input.program) ghost first)
      world state last ∧
    Closing.TablesWarm members p available filled value reserve world last ∧
    (∀ c ∈ filled, GeneratedValueType (value c.1) c.2.1) ∧
    orig.AgreesAt last slot ∧
    linked.AgreesAt (supply last linked slot) slot ∧
    (∀ b, b ≠ slot → last.AgreesAt (supply last linked slot) b) ∧
    use need codes input.program key slot after value reserve world state (supply last linked slot)

/-- An imported reference uses a linked slot and the original ordered startup. -/
def Ordered := Origin.imported.Ordered

/-- Check the same source execution as `CellBuilder.check` and the state
in which the reader will place its caller-supplied graph. -/
noncomputable def Placement.replay {need : RouteNeeds} (place : Placement need)
    (plan : StaticPlan) (items : List Surface.ExternalItem) (names : List (Name × String))
    (fuel : Nat) (units : List CellUnit) (arities : CellUnit → GlobalInfo) : Bool :=
  (CellReplay.runWith
    (CellBuilder.cachedUsing (CellReplay.smallSteps CellReplay.primitiveAt)
      plan.positions.length fuel arities)
    fuel (names.map Prod.fst)
    (plan.replayValue items names) (CellReplay.Cached.ofState plan.replayState) units).any
      fun result => place.check (CellReplay.Stored.view result.2)

/-- Without extra state checks this is precisely the original replay. -/
theorem Placement.basicReplay {need : RouteNeeds} {plan : StaticPlan}
    {items : List Surface.ExternalItem} {names : List (Name × String)} {fuel : Nat}
    {units : List CellUnit} {arities : CellUnit → GlobalInfo}
    (replay : CellBuilder.check plan items names fuel units arities = true) :
    (basic (need := need)).replay plan items names fuel units arities = true := by
  unfold CellBuilder.check at replay
  obtain ⟨_, ran⟩ := Option.isSome_iff_exists.mp replay
  rw [Placement.replay, ran]
  rfl

/-- Replay the original initializer calls and stores. The reader receives
the additional invariant only after checking the resulting source heap. -/
theorem Origin.checkedWith (origin : Origin) {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {projectionIds : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    {context : Direct.Context} (named : plan.Named context)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (slotsChecked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun e => (e.1, e.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    {decimal : Bool}
    (ready : ∀ other, if decimal then
        CellBuilder.DecimalOrdered need (codePointerMap input.program context other)
          arities base input.program projectionIds decls inits members pointers order
      else CellBuilder.Ordered need (codePointerMap input.program context other)
        arities base input.program projectionIds decls inits members pointers [] order)
    (meets : if decimal then
        ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost
      else True)
    {fuel : Nat} {own : List Closing.Input} {required : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (included : own ⊆ members)
    (seen : cells ⊆ order.cells.map (·.cell))
    (noWrites : need.byteWrites = false)
    {key : Name × String}
    (declaration : origin.check input key = true)
    (free : untouched key order = true)
    (covers : coversWarm key required (pointers ++ order.assignments.map CellUnit.pointer)
      cells = true)
    (objects : Closing.Input.tableObjectsCheck own [entry key] = true)
    {access : Bool} (direct : directAccess (own.map Closing.Input.declaration) = access)
    (place : Placement need.toRouteNeeds) {after : (Name → Value) → AfterCells}
    (reader : ∀ other, (place.atCodes need.toRouteNeeds
      (codePointerMap input.program context other) input.program own required cells).Implies
        (after other))
    (replay : place.replay plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    ∀ other, origin.Ordered (codePointerMap input.program context other) input plan names key members
      units order inits arities own required cells projectionIds base need.toRouteNeeds access
      (after other) := by
  subst pointers units
  cases need with
  | mk layout writes =>
  change writes = false at noWrites
  subst writes
  intro other
  let codes := codePointerMap input.program context other
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  have atCodes := codePointers_codePointerMap input.program context other
  refine ⟨rfl, included, seen, declaration, free, covers, direct, fun digits => ?_⟩
  obtain ⟨orig, first, same, start, _, _, _, placed⟩ :=
    input.constantStartAt digits layout projectionIds (constants := order.assignments)
      (cells := order.cells) sound (named.codesAt atCodes) reads disjoint
  subst digits
  obtain ⟨slot, linked, link, reserved⟩ := Origin.reserve declaration start
  let reserve := kept input.program.input statics order slot
  rw [Placement.replay, CellReplay.smallSteps_eq, CellBuilder.cachedUsing_eq,
    StaticPlan.replayValue_eq, StaticPlan.replayState_eq] at replay
  obtain ⟨⟨value, final⟩, ran, safe⟩ := (Option.any_eq_true _ _).mp replay
  obtain ⟨stable, runs⟩ := CellReplay.runWith_sound ran
  rw [← start.2.1.sourceNext_eq] at runs
  have original : ∀ x ∈ statics.pointers, value x.1 = .heap (statics.address x.1) := by
    intro x h
    obtain ⟨_, member, rfl⟩ := List.mem_map.mp h
    exact stable _ (List.mem_map_of_mem member)
  have globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      b.toNat < first.targetNext.toNat := by
    rw [start.2.1.frontier]
    exact fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup start.1 symbol
  let ghost := MpzGhost.withMalloc first plan.state.heap
  have stages : order.Launch layout codes (RouteStrings input.program) ghost first first
      input.program (base ghost.headed) projectionIds inits members value statics.pointers []
      plan.state (CellReplay.Stored.view final) reserve first orig := by
    cases decimal
    · exact (CellBuilder.orderedStages (heap := plan.state.heap) all globals runs (ready other)).launch
    · exact CellBuilder.DecimalOrdered.launch all (ready other) start.1 globals runs meets
  obtain ⟨world, last, digits, called, tied, good, tables, typed, preserved⟩ :=
    reserved.runFramed (input := input) (order := order) (names := names)
      (boot := base _) (runtime := base _) objectsChecked slotsChecked defined
      distinctNames apart (fun _ h => .inl h) (placed.mono (fun _ h => .inl h)) original stages
  simp only [untouched, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at free
  have agree := preserved _ _ link.symbol (.inr rfl) free.1 free.2
  have heap := TieHeld.heapHeld (digits := world.digits) (by rw [digits]; exact tied) good
  refine ⟨orig, slot, linked, first, value, final, world, last, fuel,
    rfl, digits, start, link, original, runs, called.uniform, tied, tables, typed, agree,
    supply_here _ _ _, (fun _ => supply_away _ _), ?_⟩
  exact runWarmWith place safe (reader other) link.symbol (.inr rfl) link.writable covers objects included seen tables
    (fun c h => typed c (seen h)) heap

/-- The same checked cell order and dependency tables as for an ordinary
closure-building startup. The frame proof additionally keeps the caller
slot unchanged through all direct stores and once calls. -/
theorem Origin.checkedOrder (origin : Origin) {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {projectionIds : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    {context : Direct.Context} (named : plan.Named context)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (slotsChecked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun e => (e.1, e.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    {decimal : Bool}
    (ready : ∀ other, if decimal then
        CellBuilder.DecimalOrdered need (codePointerMap input.program context other)
          arities base input.program projectionIds decls inits members pointers order
      else CellBuilder.Ordered need (codePointerMap input.program context other)
        arities base input.program projectionIds decls inits members pointers [] order)
    (meets : if decimal then
        ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost
      else True)
    {fuel : Nat} {own : List Closing.Input} {required : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (included : own ⊆ members)
    (seen : cells ⊆ order.cells.map (·.cell))
    (noWrites : need.byteWrites = false)
    {key : Name × String}
    (declaration : origin.check input key = true)
    (free : untouched key order = true)
    (covers : coversWarm key required (pointers ++ order.assignments.map CellUnit.pointer)
      cells = true)
    (objects : Closing.Input.tableObjectsCheck own [entry key] = true)
    {access : Bool} (direct : directAccess (own.map Closing.Input.declaration) = access)
    {after : (Name → Value) → AfterCells}
    (reader : ∀ other, (AfterCells.atCodes need.toRouteNeeds
      (codePointerMap input.program context other) input.program own required cells).Implies
        (after other))
    (replay : CellBuilder.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    ∀ other, origin.Ordered (codePointerMap input.program context other) input plan names key members
      units order inits arities own required cells projectionIds base need.toRouteNeeds access
      (after other) :=
  @Origin.checkedWith origin need base input projectionIds plan names sound context named reads
    pointers table members objectsChecked units order sequence slotsChecked disjoint defined
    distinctNames apart all inits decls arities decimal ready meets fuel own required cells
    included seen noWrites key declaration free covers objects access direct .basic after
    (fun other => Placement.basicReader (reader other)) (Placement.basicReplay replay)

/-- The same checked cell order and dependency tables as for an ordinary
closure-building startup. The frame proof additionally keeps the caller
slot unchanged through all direct stores and once calls. -/
theorem checked {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {projectionIds : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    {context : Direct.Context} (named : plan.Named context)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)
    (slotsChecked : constantCheck input members order.assignments = true)
    (disjoint : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((order.assignments ++ order.cells).map (·.cell)) = true)
    (defined : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((order.cells.map (·.cell)).map fun e => (e.1, e.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    {decimal : Bool}
    (ready : ∀ other, if decimal then
        CellBuilder.DecimalOrdered need (codePointerMap input.program context other)
          arities base input.program projectionIds decls inits members pointers order
      else CellBuilder.Ordered need (codePointerMap input.program context other)
        arities base input.program projectionIds decls inits members pointers [] order)
    (meets : if decimal then
        ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost
      else True)
    {fuel : Nat} {own : List Closing.Input} {required : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (included : own ⊆ members)
    (seen : cells ⊆ order.cells.map (·.cell))
    (noWrites : need.byteWrites = false)
    {key : Name × String}
    (declaration : declarationCheck input.program.input (entry key).2 = true)
    (free : untouched key order = true)
    (covers : coversWarm key required (pointers ++ order.assignments.map CellUnit.pointer)
      cells = true)
    (objects : Closing.Input.tableObjectsCheck own [entry key] = true)
    {access : Bool} (direct : directAccess (own.map Closing.Input.declaration) = access)
    {after : (Name → Value) → AfterCells}
    (reader : ∀ other, (AfterCells.atCodes need.toRouteNeeds
      (codePointerMap input.program context other) input.program own required cells).Implies
        (after other))
    (replay : CellBuilder.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true) :
    ∀ other, Ordered (codePointerMap input.program context other) input plan names key members
      units order inits arities own required cells projectionIds base need.toRouteNeeds access
      (after other) :=
  @Origin.checkedOrder .imported need base input projectionIds plan names sound context named reads
    pointers table members objectsChecked units order sequence slotsChecked disjoint defined
    distinctNames apart all inits decls arities decimal ready meets fuel own required cells
    included seen noWrites key declaration free covers objects access direct after reader replay

end CertiLean.EndToEnd.LiveRoot
