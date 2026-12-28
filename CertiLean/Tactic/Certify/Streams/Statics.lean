/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Graphs

/-!
# Graphs over the file's checked statics

Newline wrappers can retain their conversion closure in a ground
static. The initial state is obtained from the checked global data.
Additional argument and stream objects are then constructed over it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean CertiLean.EndToEnd CertiLean.EmitC.ToClight

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {value : Name → SourceValue} {codes : Name → Value}
  {reserved : Block → Prop} {start : CertiLean.Runtime.State}
  {first : BlockAllocation} {initial : Memory.State}

/-- The program's initial pointer globals are placed before any graph
is constructed. Every read uses precisely the value of that static. -/
def StaticGraphRuns (file : CheckedTable.File input) (member : Closing.Input)
    (plan : StaticPlan) (names : List (Name × String)) (codes : Name → Value) : Prop :=
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  let reserved := statics.PointerBlock input.program.input
  (∃ initial first, Global.initialMemory input.program.input = some initial ∧
    StaticWorld input.program.input items codes plan first initial ∧
    GroundStatics.Placed input.program.input statics reserved first initial) ∧
  ∀ digits : DigitTable,
    GraphCalls file member (plan.value items names) codes reserved digits plan.state

/-- A single checked plan gives the values and code addresses of all
statics and the memory facts needed to construct every caller graph. -/
theorem Runs.staticGraphs (runs : Runs file member)
    (plan : StaticPlan) (names : List (Name × String))
    (table : file.module.statics =
      names.map fun e => (e.1, LP64ClightContext.sourceIdentifier e.2))
    (cells : file.module.cells = [])
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (named : plan.Named (input.resolved.context input.runtime))
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck file.members file.module.statics = true)
    (other : Name → Value) :
    StaticGraphRuns file member plan names
      (codePointerMap input.program (input.resolved.context input.runtime) other) := by
  have pointers := codePointers_codePointerMap input.program
    (input.resolved.context input.runtime) other
  obtain ⟨memory, init, allocation, worlds⟩ := input.staticWorld sound
  have world := worlds _ (named.codesAt pointers)
  obtain ⟨placed, outside⟩ := input.staticWorld_placed init world reads
  have tie := world.writerTie (input := input) init ⟨.all, true⟩ True allocation.digits.ghost
  refine ⟨⟨memory, allocation, init, world, placed⟩, fun digits =>
    runs.onGraphs (first := allocation.withDigits digits) (initial := memory) pointers
      ?_ ?_ (fun _ => ⟨tie.byteSpace rfl, tie.byteOwner rfl⟩) ?_⟩
  · rw [cells]
    exact nofun
  · exact TieHeld.heapHeld (projectionIds := dispatcherIds)
      ⟨world.relation fun source below inside => (outside _ inside).2 source below rfl,
        world.countsReady 0, world.routeTie .all True digits.ghost⟩
      fun block inside => (outside block inside).1
  · intro a m ext kept
    unfold CheckedTable.File.warm
    rw [cells, table]
    rw [table] at objects
    have placed' := GroundStatics.placed_iff.mp placed
    refine Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ ?_ ext kept
    exact ⟨fun m h => placed'.placedAt (Closing.Input.of_tableObjectsCheck objects m h), nofun⟩

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
