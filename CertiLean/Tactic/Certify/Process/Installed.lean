/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Published
public import CertiLean.Tactic.Certify.Process.Graphs
public import CertiLean.EndToEnd.Closing.Route.OrderedRuns
public import CertiLean.Tactic.Certify.CheckedTable.Startup

/-! # Process calls at the actual final world of the initializers -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model Process
open CertiLean.EndToEnd

variable {input : Closing.Input} {file : CheckedTable.File input}
  {member : Closing.Input} {ordinary : List Contract.Entry}

/-- The final lazy store supplies the task, its result and the address
registered in every graph subsequently passed to this reader. -/
def PublishedGraphs (file : CheckedTable.File input) (order : InitializerOrder)
    (read : ReaderAt) : AfterCells :=
  fun value reserve w s m =>
    ∃ n a result, order.finalCell? = some n ∧
      n ∈ file.module.cells.map Prod.fst ∧ value n = .heap a ∧
      let slots := FixedTask.one a result
      FixedTask.Physical slots w s m ∧
      ∀ other : Name → Value,
        let codes := codePointerMap input.program (input.resolved.context input.runtime) other
        ∀ state, HeapGraph.Extended codes s state →
          ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
            Memory.State.PreservesReservedBlocks reserve m memory ∧
            FixedTask.Physical slots later state memory ∧
            read slots value codes reserve later state memory

/-- Retain the final slot's physical task block through initialization
and graph construction. The reader receives every concrete heap premise,
including the program's own code map and the filled byte storage. -/
theorem publishedGraphs (scheduled : file.need.survives = true)
    {more : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}
    (le : more.Extends file.need) (order : InitializerOrder)
    {read : ReaderAt}
    (run : ∀ {value slots codes reserved initial s snapshot},
      file.TypedCells value →
      HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved initial s snapshot →
      (file.need.byteWrites = true → ByteStorage initial s snapshot) →
      file.warm value reserved initial snapshot →
      FixedTask.Physical slots initial s snapshot →
      CodePointers input.program (input.resolved.context input.runtime) codes →
      read slots value codes reserved initial s snapshot) :
    (PublishedGraphs file order read).FromPublication more input.program ids
      file.members file.module.statics file.module.cells order
      FixedTask.inspect (FixedTask.accept file.module.cells order) := by
  intro value reserve w s m typed valid warm accepted entry tied published
  obtain ⟨n, a, result, last, named, root, task⟩ := FixedTask.accept_sound accepted
  have saved := published n last
  rw [root] at saved
  have tasks := le.tasks (RouteNeeds.survives_iff.mp scheduled).2.1
  have physical := FixedTask.published tasks task saved
  refine ⟨n, a, result, last, named, root, physical, ?_⟩
  intro other codes state graph
  have held : HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserve w s m :=
    TieHeld.heapHeld (projectionIds := ids) (entry := entry)
      ⟨tied.relation, tied.counts, (tied.tied.changeCode codes).restrictTo le.toExtends nofun⟩ valid
  obtain ⟨later, memory, ext, same, kept, final, stable, carried⟩ := graph.realizeKeeping held
  have placed := physical.laterOn held ext stable
  have bytes : file.need.byteWrites = true → ByteStorage later state memory := fun on =>
    ⟨carried byteSpace_fact (tied.tied.byteSpace (le.byteWrites on)),
      carried byteOwner_fact (tied.tied.byteOwner (le.byteWrites on))⟩
  exact ⟨later, memory, ext, same, kept, placed,
    run typed final bytes (Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm ext kept)
      placed (codePointers_codePointerMap _ _ other)⟩

/-- The final lazy slot is a real immutable task in the initialized
memory. All caller graphs retain it. Code addresses outside this program
remain free, and every terminating call uses the actual stored values. -/
def Installed (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (order : InitializerOrder) : AfterCells :=
  PublishedGraphs file order fun slots value _ reserve later state memory =>
    ∀ cls gives (base : MpzGhost → Runtime.Interface),
      RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives) →
      CheckedTable.File.AtGraph member input.program
        (base (MpzGhost.withMalloc later state.heap).headed)
        ((source file cls slots value gives).closeCallsAt file.globals file.declarations)
        reserve later state memory

/-- Supply every warm caller premise from the initializer trace and the
graph construction. In particular, take the pointers from the program
and the task from the exact pre-mark state of the final lazy read. -/
theorem Reader.installed (v : Reader file member ordinary (RouteStrings input.program))
    {more : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}
    (le : more.Extends file.need) (order : InitializerOrder) :
    (Installed file member ordinary order).FromPublication more input.program ids
      file.members file.module.statics file.module.cells order
      FixedTask.inspect (FixedTask.accept file.module.cells order) := by
  apply publishedGraphs v.scheduled le order
  intro value slots codes reserved initial s snapshot typed held bytes warm physical pointers
  exact fun cls gives base runtime => v.callsOn typed held bytes warm physical cls gives base runtime pointers

/-- The complete file can use the same publication proof. -/
theorem Verified.installed (v : Verified file member ordinary)
    {more : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}
    (le : more.Extends file.need) (order : InitializerOrder) :
    (Installed file member ordinary order).FromPublication more input.program ids
      file.members file.module.statics file.module.cells order
      FixedTask.inspect (FixedTask.accept file.module.cells order) :=
  v.reader.installed le order

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
