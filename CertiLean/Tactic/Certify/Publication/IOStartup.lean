/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.IOSlot
public import CertiLean.Tactic.Certify.LiveRoot.Begin
public import CertiLean.Tactic.Certify.Held.Reader

/-! # Bringing up the registered supplier

The ordered initializer calls run at the actual initial memory. They leave
the supplier's global writable. Every typed table and every heap component
needed by the supplier are read from the resulting world.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The supplying file has initialized its dependencies and can now
invoke the registered function at the resulting memory. No execution
of the supplier and no reply from an external operation is assumed. -/
def Startup (input : Closing.Input) (key : Name × String) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (plan : StaticPlan) (names : List (Name × String))
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) : Prop :=
  let p := input.program.input
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  Registered input key.1 key.2 ∧ units = order.units ∧
  ∀ digits : DigitTable, ∃ memory first slot,
    let reserve := LiveRoot.kept p statics order slot
    first.digits = digits ∧ plan.Start p items noCode reserve first plan.state memory ∧
    (Global.ofProgram p).findSymbol (LiveRoot.entry key).2 = some slot ∧
    memory.validAccess .int64 slot 0 .writable = true ∧
    ∀ value final,
      (∀ x ∈ statics.pointers, value x.1 = .heap (statics.address x.1)) →
      InitializersRun value units plan.state final →
      ∃ world last, world.digits = digits ∧ first.Extends world ∧
        order.Called input.program (base (MpzGhost.withMalloc first plan.state.heap).headed)
          inits value memory last ∧
        memory.AgreesAt last slot ∧ Slot p key.2 reserve world last ∧
        (∀ c ∈ own, GeneratedValueType (value c.1) c.2.1) ∧
        ∀ (smaller : RouteNeeds), need.toRouteNeeds.Extends smaller →
          ∀ codes, BuiltMemory smaller codes input.program
            (Closing.TablesWarm ownMembers p ownPointers own value) reserve world final last

/-- Reuse the same dependency order and cell certificates as the
ordered call proof. Only the registered pointer is reserved in addition
to the existing statics, direct slots and once cells. -/
theorem startup {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : Closing.Input} {projectionIds : ProjectionHeaderClight.Identifiers}
    {plan : StaticPlan} {names : List (Name × String)}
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
      ((order.cells.map (·.cell)).map fun c => (c.1, c.2.2))
      (OnceStatics.cellChunk (order.cells.map (·.cell))) = true)
    (distinctNames : (((order.assignments ++ order.cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd) ++
      ((order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    (ready : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      InitializerOrder.Ready (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry heap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry heap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers [] order)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {key : Name × String} (known : Registered input key.1 key.2)
    (pointer : pointerCheck input key.2 = true)
    (other : LiveRoot.untouched key order = true) :
    Startup input key need base plan names units order inits ownMembers ownPointers own := by
  subst pointers units
  refine ⟨known, rfl, fun digits => ?_⟩
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  obtain ⟨memory, first, table, start, _, _, _, placed⟩ :=
    input.constantStart digits need projectionIds (constants := order.assignments)
      (cells := order.cells) sound free reads disjoint
  subst digits
  obtain ⟨slot, symbol, writable, enlarged⟩ := protect pointer start
  let reserve := LiveRoot.kept input.program.input statics order slot
  refine ⟨memory, first, slot, rfl, enlarged, symbol, writable, ?_⟩
  intro value final same source
  have globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      b.toNat < first.targetNext.toNat := by
    rw [start.2.1.frontier]
    exact fun _ _ h => Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup start.1 h
  let ghost := MpzGhost.withMalloc first plan.state.heap
  have stages : order.Launch need noCode (RouteStrings input.program) ghost first first
      input.program (base ghost.headed) projectionIds inits members value statics.pointers []
      plan.state final reserve first memory :=
    ((ready first plan.state.heap).stages all globals source).launch
  obtain ⟨world, last, digits, called, tied, good, tables, typed, preserved⟩ :=
    enlarged.runFramed (input := input) (order := order) (names := names)
      (boot := base _) (runtime := base _) objectsChecked checked defined
      distinctNames apart (fun _ h => .inl h) (placed.mono (fun _ h => .inl h)) same stages
  simp only [LiveRoot.untouched, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at other
  have agree := preserved _ _ symbol (.inr rfl) other.1 other.2
  have grows := tied.tied.mpz.1
  refine ⟨world, last, digits, grows, called.uniform, agree, ?_,
    fun c h => typed c (within.2.2 h), ?_⟩
  · exact ⟨fun i b h => Nat.lt_of_lt_of_le (globals i b h) grows.targetBound,
      slot, symbol, .inr rfl, (agree.validAccess _ _ _).symm.trans writable⟩
  · intro smaller le codes
    rw [← digits] at tied
    exact ⟨TieHeld.heapHeld (projectionIds := projectionIds) (entry := first)
      ⟨tied.relation, tied.counts, (tied.tied.changeCode codes).restrictTo le nofun⟩ good,
      tables.subset within.1 within.2.1 within.2.2⟩

end CertiLean.EndToEnd.IOPublication
