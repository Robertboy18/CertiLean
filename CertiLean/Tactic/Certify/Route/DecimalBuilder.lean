/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.OrderedBuilder
public import CertiLean.Tactic.Certify.Route.Decimal

/-! # Closures that initializers build after a decimal constant

The initializer of a decimal constant reads the bytes of a string global, so it runs first, in the
initial memory. It allocates one number and no closure (`DecimalStart` holds at every code map), so
the later initializers can build closures at the code pointers of the program.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- `StartupBuilderRun` where the first cell holds a decimal constant (`DecimalCalls`). -/
def DecimalBuilderRun := StartupBuilderRun DecimalCalls

/-- `StartupBuilderRuns` where the first cell holds a decimal constant (`DecimalCalls`). -/
def DecimalBuilderRuns := StartupBuilderRuns DecimalCalls

namespace CellBuilder

open CellReplay.Stored

/-- A first decimal cell followed by certified initializers that can build closures. The decimal
initializer makes no partial application, so its arities are those of its module. -/
def DecimalOrderedOver (b : CellReplay.Basis) (need : RouteConfig) (codes : Name → Value) (arities : CellUnit → GlobalInfo)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) : InitializerOrder → Prop
  | .fill u rest => DecimalStart program inits u ∧ arities u = GlobalInfo.ofDecls u.calls ∧
      OrderedOver b need codes arities base program ids decls inits members pointers [u.cell] rest
  | _ => False

/-- Decimal startup with the ordinary primitives. -/
def DecimalOrdered := DecimalOrderedOver CellReplay.portable

/-- A literal body cannot observe the primitive call table. Remove an extension
of the table before using the ordinary correctness proof for decimal parsing. -/
theorem decimalPortable {b : CellReplay.Basis} {u : CellUnit} {g : GlobalInfo}
    {stored : Name → Option SourceValue} {s t : CertiLean.Runtime.State} {v : SourceValue}
    (decimal : decimalBody u.code = true)
    (ran : Exec (b.machine u g stored) .empty s u.code (.returned v t)) :
    Exec (CellReplay.machineAt u g stored) .empty s u.code (.returned v t) := by
  obtain ⟨d, n, body, literal, _⟩ := decimalBody_sound decimal
  rw [body] at ran ⊢
  obtain ⟨middle, value, step, ret⟩ := (Exec.let_iff _ _ _ _ _ _).mp ran
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨middle, value, ?_, ?_⟩
  · rw [literal] at step ⊢
    exact .literal step.literal_inv
  · obtain ⟨result, read, same⟩ := (Exec.return_iff _ _ _ _ _).mp ret
    cases same
    exact .return read

/-- A successful replay from the initial memory launches the calls in a runtime that meets the contract
of `lean_cstr_to_nat`: the decimal certificate serves the first one, and the uniform certificates the
later ones. This is the premise `launch` of `StartupBuilderRuns.of_launch`. -/
theorem DecimalOrderedOver.launch (leaf : Leaf CellReplay.Cached) {need : RouteConfig} {codes : Name → Value}
    {arities : CellUnit → GlobalInfo} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {decls : List (Decl .impure)} {inits pointers : List (Name × Clight.Ident)}
    {members : List Closing.Input} {order : InitializerOrder} (all : need.MarksAll)
    (ready : DecimalOrderedOver leaf.basis need codes arities base program ids decls inits members pointers order)
    {start : BlockAllocation} {reserved : Block → Prop} {memory : Memory.State}
    {value : Name → SourceValue} {state : CertiLean.Runtime.State} {final : CellReplay.Cached}
    {fuel : Nat}
    (initialized : Global.initialMemory program.input = some memory)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : CellReplay.Replayed (replayUsing leaf.eval start.sourceNext fuel arities) value order.units
      (CellReplay.Cached.ofState state) final)
    (meets : ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost) :
    let ghost := MpzGhost.withMalloc start state.heap
    order.Launch need codes (RouteStrings program) ghost start start program (base ghost.headed) ids
      inits members value pointers [] state (view final) reserved start memory := by
  cases order with
  | done | assign => exact ready.elim
  | fill u rest =>
    obtain ⟨first, plain, later⟩ := ready
    simp only [InitializerOrder.units] at runs
    cases runs with
    | cons ran mark tail =>
      have executed := decimalPortable first.1 (replayOver leaf.basis (leaf.sound _ _ _) ran).1
      rw [plain, view_enter] at executed
      rw [view_leave] at mark
      exact (first.2 need codes _ _ start _ ids members pointers value reserved state memory
        (MpzGhost.withMalloc_framed _ _) (MpzGhost.mallocHeaded_route _ _) (meets _) initialized
        globals).launch executed mark (leaf.orderedStages all globals tail later)

/-- Launch the decimal initializer and its ordinary successors. -/
theorem DecimalOrdered.launch {need : RouteConfig} {codes : Name → Value}
    {arities : CellUnit → GlobalInfo} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {decls : List (Decl .impure)} {inits pointers : List (Name × Clight.Ident)}
    {members : List Closing.Input} {order : InitializerOrder} (all : need.MarksAll)
    (ready : DecimalOrdered need codes arities base program ids decls inits members pointers order)
    {start : BlockAllocation} {reserved : Block → Prop} {memory : Memory.State}
    {value : Name → SourceValue} {state : CertiLean.Runtime.State} {final : CellReplay.Cached}
    {fuel : Nat}
    (initialized : Global.initialMemory program.input = some memory)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : CellReplay.Replayed (replay start.sourceNext fuel arities) value order.units
      (CellReplay.Cached.ofState state) final)
    (meets : ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost) :
    let ghost := MpzGhost.withMalloc start state.heap
    order.Launch need codes (RouteStrings program) ghost start start program (base ghost.headed) ids
      inits members value pointers [] state (view final) reserved start memory :=
  DecimalOrderedOver.launch ordinary all ready initialized globals runs meets

end CellBuilder

section

variable (leaf : CellBuilder.Leaf CellReplay.Cached) {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    {context : Direct.Context} (named : plan.Named context)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {units : List CellUnit} {order : InitializerOrder} (sequence : units = order.units)

include sound named reads table objectsChecked sequence

/-- `OrderedBuilderRuns.checked` for a first decimal cell: its initializer runs in the initial memory,
and every later initializer is certified at the same code map as the reader. -/
theorem DecimalBuilderRuns.checkedOver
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
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    (ready : ∀ other, CellBuilder.DecimalOrderedOver leaf.basis need (codePointerMap input.program context other)
      arities base input.program projectionIds decls inits members pointers order)
    {fuel : Nat}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context projectionIds own)
    (replay : leaf.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true)
    (meets : ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost) :
    StartupBuilderRunsOver leaf DecimalCalls base input.program input.programCertificate.surfaceUnit.items projectionIds
      plan names members units inits context arities order ownMembers ownPointers own scalars need
      after := by
  cases order with
  | done | assign => exact (ready noCode).elim
  | fill u rest =>
    exact StartupBuilderRunsOver.of_launch sound named reads table objectsChecked sequence checked disjoint
      defined distinctNames apart all leaf (fun _ _ _ _ called => ⟨(ready noCode).1.1, called⟩)
      (fun other _ _ _ _ _ initialized globals runs =>
        CellBuilder.DecimalOrderedOver.launch leaf all (ready other) initialized globals runs meets)
      within layout reader replay

/-- The ordinary checked replay keeps its small-step evaluator and the
original decimal call relation. -/
theorem DecimalBuilderRuns.checked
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
    {decls : List (Decl .impure)} {arities : CellUnit → GlobalInfo}
    (ready : ∀ other, CellBuilder.DecimalOrdered need (codePointerMap input.program context other)
      arities base input.program projectionIds decls inits members pointers order)
    {fuel : Nat}
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ order.assignments.map CellUnit.pointer ∧
      own ⊆ order.cells.map (·.cell))
    {scalars : Bool} (layout : need.scalars = scalars)
    {after : ReaderAtCodes}
    (reader : after.Ready need input.program context projectionIds own)
    (replay : CellBuilder.check plan input.programCertificate.surfaceUnit.items names fuel units
      arities = true)
    (meets : ∀ ghost, ContractLayer.IncludesOf [Contract.cstrToNatEntry] (base ghost) ghost) :
    DecimalBuilderRuns base input.program input.programCertificate.surfaceUnit.items projectionIds
      plan names members units inits context arities order ownMembers ownPointers own scalars need
      after := by
  rw [CellBuilder.check, CellReplay.smallSteps_eq] at replay
  exact DecimalBuilderRuns.checkedOver CellBuilder.ordinary sound named reads table objectsChecked
    sequence checked disjoint defined distinctNames apart all ready within layout reader replay meets

end

end CertiLean.EndToEnd
