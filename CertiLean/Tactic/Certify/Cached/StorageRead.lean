/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Cached.StorageStart

/-! # The linked getter runs immediately after Clight initialization -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

/-- Initialization and a call of the actual linked getter. The program starts
at its global image and runs each initializer and store in order, without
acquiring the once locks. The getter runs at that very last memory. -/
structure Initialized {input : Closing.Input} (p : Replay) (r : input.ObjectColdRead)
    (base : MpzGhost → Runtime.Interface) (order : InitializerOrder)
    (inits : List (Name × Clight.Ident)) {A : Type} (d : Decoder A) (x : A) : Prop where
  order_eq : p.units = order.units
  cell : (r.name, r.declaration.type, r.slot, r.cell) ∈ order.cells.map CellUnit.cell
  calls : ∀ digits : DigitTable, ∃ value final, ∃ first : BlockAllocation, ∃ initial last,
    p.run = some (value, final) ∧ InitializersRun value p.units p.plan.state final.view ∧
    d.run (source final.view (value r.name)) = some x ∧
    first.digits = digits ∧ Global.initialMemory input.program.input = some initial ∧
    order.Called input.program (base (MpzGhost.withMalloc first p.plan.state.heap).headed)
      inits value initial last ∧ Warm p r last ∧
    ∀ rt, TotalCorrect (clightMemorySystem input.program rt input.function)
      (callsFrom input.program rt last)
      ((d.result dispatcherIds).outputs input.program rt) (fun _ => x)

variable {input : Closing.Input} {r : input.ObjectColdRead}
  {p : Replay} {A : Type} {d : Decoder A} {x : A}

/-- The filled slot contains exactly the embedded root from the same source
run. The retained storage and the warm table refer to one world. -/
private theorem readSlot {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {reserved : Block → Prop} {a : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} {i : Nat}
    (hit : value r.name = .heap i)
    (mem : (r.name, r.declaration.type, r.slot, r.cell) ∈ cells)
    (tables : Closing.TablesWarm members input.program.input pointers cells value reserved a m)
    (held : retained value reserved a s m) : Ready r s i m := by
  obtain ⟨slot, cell, target, hs, vs, hc, vc, flag, load, rel⟩ :=
    tables.2 (r.name, r.slot, r.cell) (List.mem_map_of_mem mem)
  change m.load (OnceStatics.slotChunk (value r.name)) slot 0 = some target at load
  change a.ValueRelation (value r.name) target at rel
  rw [hit] at load rel
  obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp rel
  exact ⟨a, slot, cell, held.2, below, hs, hc, held.1 _ vs, held.1 _ vc, flag, load⟩

/-- The checked replay fixes the exact source graph. The linked program
runs the corresponding initializers and publishes their values before the
getter call. All complete and partial executions from this call are covered. -/
theorem Initialized.of_runs {main : Closing.Input} {read : main.ObjectColdRead}
    {base : MpzGhost → Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {members ownMembers : List Closing.Input}
    {ownPointers : List (Name × Clight.Ident)} {order : InitializerOrder}
    {inits : List (Name × Clight.Ident)} {label dest tmp : Clight.Ident} {skip : Bool}
    (ok : Readback p read d x) (same : read.name = r.name)
    (getter : Getter r label dest tmp skip)
    (runs : OrderedRuns base input.program ids p.items p.plan p.names members p.units order inits
      ownMembers ownPointers [(r.name, r.declaration.type, r.slot, r.cell)] retained) :
    Initialized p r base order inits d x := by
  have cell := runs.2.1.2.2 List.mem_cons_self
  refine ⟨runs.1, cell, fun digits => ?_⟩
  obtain ⟨_, value, final, i, replay, hit, kept, sourceRun, decoded, _⟩ := ok
  obtain ⟨initial, first, table, start, boot⟩ := runs.2.2 digits
  obtain ⟨world, last, _, called, _, warm, held⟩ := boot value final.view kept sourceRun
  rw [same] at hit
  have ready := readSlot hit cell warm held
  refine ⟨value, final, first, initial, last, replay, sourceRun, ?_, table, start.1, called,
    ⟨value, final, i, replay, hit, ready⟩, ready.total getter decoded⟩
  rw [hit]
  exact decoded

end CertiLean.EndToEnd.Cached
