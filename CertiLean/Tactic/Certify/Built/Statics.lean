/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Static.Runs
public import CertiLean.Tactic.Certify.Built.Graph

/-!
# Caller graphs over the program's statics

The checked plan realizes the objects reached from the program's pointer globals.
The caller can then allocate a graph over those objects, including arrays sharing
elements with other arrays. The reserved pointer blocks survive the construction.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.ToClight

/-- The pointer globals are placed at startup. For every caller graph over the static
objects, a target layout exists in which every terminating, typed call returns its result. -/
def StaticGraphRuns (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String))
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (prims : CertiLean.Runtime.Primitives) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) : Prop :=
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  let reserved := statics.PointerBlock input.program.input
  (∃ initial first, Global.initialMemory input.program.input = some initial ∧
    StaticWorld input.program.input items codes plan first initial ∧
    GroundStatics.Placed input.program.input statics reserved first initial) ∧
  ∀ digits : DigitTable,
    GraphCalls .all True codes reserved digits plan.state input.program runtime prims fn decl body

/-- At the verified code map, each static object is held and its pointer global is outside
the heap. Use the same placement through the construction of every caller graph. -/
theorem BuiltRuns.staticGraphs {input : Closing.Input} {plan : StaticPlan}
    {names : List (Name × String)} {pointers : List (Name × Clight.Ident)}
    {value : Name → SourceValue} {members : List Closing.Input} {codes : Name → Value}
    {need : RouteNeeds}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {prims : CertiLean.Runtime.Primitives} {fn : Clight.Function} {decl : Decl .impure}
    {body : Code .impure}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (values : value = plan.value input.programCertificate.surfaceUnit.items names)
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (runs : BuiltRuns need codes (Closing.TablesWarm members input.program.input pointers [] value)
      input.program runtime prims fn decl body) :
    StaticGraphRuns codes input plan names runtime prims fn decl body := by
  subst pointers value
  obtain ⟨memory, init, allocation, worlds⟩ := input.staticWorld sound
  have world := worlds codes coded
  obtain ⟨placed, outside⟩ := input.staticWorld_placed init world reads
  refine ⟨⟨memory, allocation, init, world, placed⟩, fun digits => runs.onGraphs
    (w := allocation.withDigits digits) (m := memory) ?_ HeapHeld.of_all ?_⟩
  · exact TieHeld.heapHeld (projectionIds := dispatcherIds)
      ⟨world.relation fun source below inside => (outside _ inside).2 source below rfl,
        world.countsReady 0, world.routeTie .all True digits.ghost⟩
      fun block inside => (outside block inside).1
  · intro a m ext kept
    have placed' := GroundStatics.placed_iff.mp placed
    refine Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ ?_ ext kept
    exact ⟨fun member h => placed'.placedAt (Closing.Input.of_tableObjectsCheck objects member h),
      nofun⟩

end CertiLean.EndToEnd
