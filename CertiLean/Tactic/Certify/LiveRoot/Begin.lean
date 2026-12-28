/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Warm

/-!
# Reserving an import through an ordered startup

Run even the first decimal initializer at the original initial memory.
The caller then supplies the untouched slot from the checked link. Every
other block retains its exact contents and permissions after startup.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The import has its own block, outside the direct slots and once flags. -/
def untouched (key : Name × String) (order : InitializerOrder) : Bool :=
  (order.assignments.all fun u => (entry key).2 != u.pointer.2) &&
    order.cells.all fun u => (entry key).2 != u.cell.2.2.1 && (entry key).2 != u.cell.2.2.2

/-- Reserve the supplied pointer along with all the reader's initialized globals. -/
def kept (p : Clight.ProgramInput) (statics : GroundStatics)
    (order : InitializerOrder) (slot : Block) (b : Block) : Prop :=
  constantReserved p statics.pointers statics.address order.assignments order.cells b ∨ b = slot

variable {input : Closing.Input} {key : Name × String} {order : InitializerOrder}
  {slot : Block} {orig linked : Memory.State} {first : BlockAllocation}
  {codes : Name → Value} {plan : StaticPlan} {names : List (Name × String)}

/-- All initialized objects remain outside the enlarged reserved area.
An empty external slot could not have stored any of their count words. -/
theorem beginHeap {need : RouteNeeds}
    (start : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      plan.Start input.program.input input.programCertificate.surfaceUnit.items codes
        (constantReserved input.program.input statics.pointers statics.address
          order.assignments order.cells) first plan.state orig)
    (link : Backed input.program.input (entry key).2 slot orig linked) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    HeapHeld need codes (RouteStrings input.program) (kept input.program.input statics order slot)
      first plan.state orig := by
  have world := start.2.1
  have outside := start.2.2.1
  apply HeapHeld.of_all
  refine TieHeld.heapHeld (projectionIds := dispatcherIds)
    ⟨world.relation ?_, world.countsReady 0, world.routeTie .all True first.digits.ghost⟩ ?_
  · rintro a below (inside | same)
    · exact (outside _ inside).2 a below rfl
    · have load := world.counts a below
      rw [same, link.noCount] at load
      contradiction
  · rintro b (inside | rfl)
    · exact (outside _ inside).1
    · exact link.valid

/-- Populate precisely the previously empty, reserved import block with
the contents and permissions supplied by the in-place link. -/
def supply (last linked : Memory.State) (slot : Block) : Memory.State :=
  { last with
    contents := Memory.updateBlock last.contents slot (linked.contents slot)
    currentPermission := Memory.updateBlock last.currentPermission slot (linked.currentPermission slot)
    maximumPermission := Memory.updateBlock last.maximumPermission slot (linked.maximumPermission slot) }

/-- The caller's slot has the exact linked contents and permissions. -/
theorem supply_here (last linked : Memory.State) (slot : Block) :
    linked.AgreesAt (supply last linked slot) slot := by
  constructor <;> simp only [supply, Memory.updateBlock, ↓reduceIte]

/-- Every other block retains the result of the initializer calls. -/
theorem supply_away (last linked : Memory.State) {b slot : Block} (away : b ≠ slot) :
    last.AgreesAt (supply last linked slot) b := by
  constructor <;> simp only [supply, Memory.updateBlock, away, ↓reduceIte]

end CertiLean.EndToEnd.LiveRoot
