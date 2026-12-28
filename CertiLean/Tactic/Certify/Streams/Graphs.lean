/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.File
public import CertiLean.Tactic.Certify.CheckedTable.AtGraph

/-!
# Caller graphs with thread-local stream roots

Choose a layout before choosing any bindings. A thread can bind each slot
to any live source address. Each slot's runtime pointer is then fixed by
the embedding, including when slots alias. The callback condition covers
the code of methods stored in the streams as well as the incoming and
static closures. No memory, target pointer or heap invariant is a premise
of the graph claim.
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

/-- The three actual target blocks of the selected thread's source roots. -/
def blocks (allocation : BlockAllocation) (roots : StreamChannel → SourceAddress) :
    StreamChannel → Block :=
  fun ch => allocation.embedding (roots ch)

/-- The ordinary graph construction and call conclusion, with an arbitrary
set of live stream bindings in each constructed caller graph. The runtime
and the callback proofs use these same bindings for the entire call. -/
def GraphCalls (file : CheckedTable.File input) (member : Closing.Input)
    (value : Name → SourceValue) (codes : Name → Value) (reserved : Block → Prop)
    (digits : DigitTable) (start : CertiLean.Runtime.State) : Prop :=
  ∀ state, HeapGraph.Extended codes start state →
    ∃ allocation memory, allocation.digits = digits ∧
      HeapHeld .all codes True reserved allocation state memory ∧
      ∀ roots : StreamChannel → SourceAddress, (∀ ch, (state.heap (roots ch)).isSome) →
      ∀ (gives : Source.Model.ForeignAnswers) (calls : SourceCalls) (depth : Nat),
        let base := CheckedTable.canonical input.program gives (entries (blocks allocation roots))
        file.Callbacks value base codes calls depth →
        CheckedTable.File.AtGraph member input.program
          (nestedRouteBase input.program base (depth + 1) (MpzGhost.withMalloc allocation state.heap).headed)
          ((file.source (StreamChannel.table roots) value (MatchedApplyClosure calls) gives).closeCallsAt
            file.globals file.declarations) reserved allocation state memory

/-- Realize the graph and derive the TLS pointer equalities, including
liveness at the current frontier, from the held heap. -/
theorem Runs.onGraphs (runs : Runs file member)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (typed : ∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1)
    (held : HeapHeld .all codes True reserved first start initial)
    (bytes : file.need.byteWrites = true → ByteStorage first start initial)
    (later : ∀ a mem, first.Extends a → Memory.State.PreservesReservedBlocks reserved initial mem →
      file.warm value reserved a mem) :
    GraphCalls file member value codes reserved first.digits start := by
  intro state graph
  obtain ⟨a, m, ext, same, kept, h, carried⟩ := graph.realize held
  refine ⟨a, m, same, h, ?_⟩
  intro roots live gives calls depth base callbacks
  have locations : Placed roots (blocks a roots) a := by
    refine placed fun ch => ?_
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (live ch)
    exact (h.relation dispatcherIds).heapAddressBelow found
  exact CheckedTable.File.atGraph (file := file) (member := member)
    (T := StreamChannel.table roots) (gives := gives) (apply := MatchedApplyClosure calls)
    (base := nestedRouteBase input.program base (depth + 1))
    h (fun on => ⟨carried byteSpace_fact (bytes on).1, carried byteOwner_fact (bytes on).2⟩)
    (later a m ext kept) (fun args entry result final =>
      runs roots _ value typed gives base (CheckedTable.canonical_ready _ _ _) codes
        pointers calls depth callbacks a locations state.heap args state entry result final)

/-- The bare file starts in its actual empty static world. Every caller
graph, with every digit reader, gets its own layout and all its calls. -/
def GraphRuns (file : CheckedTable.File input) (member : Closing.Input)
    (value : Name → SourceValue) (codes : Name → Value) : Prop :=
  ∃ initial address first objects,
    Global.initialMemory input.program.input = some initial ∧
    GroundValueInitialWorld input.program [] [] [] initial address first objects ∧
    ∀ digits : DigitTable, GraphCalls file member value codes (fun _ => False) digits
      (GroundStatics.initialSourceOf first.sourceNext objects)

/-- A file without stored terms needs no premise on its initial memory. -/
theorem Runs.graphRuns (runs : Runs file member)
    (statics : file.module.statics = []) (cells : file.module.cells = [])
    (value : Name → SourceValue) (other : Name → Value) :
    GraphRuns file member value
      (codePointerMap input.program (input.resolved.context input.runtime) other) := by
  obtain ⟨initial, init, address, first, objects, world⟩ := input.emptyInitialWorld
  have started : StaticStart input.program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  refine ⟨initial, address, first, objects, init, world, fun digits =>
    runs.onGraphs (codePointers_codePointerMap _ _ _) ?_ (started.withDigits digits).heapHeld
      ?_ ?_⟩
  · rw [cells]
    exact nofun
  · have absent : ∀ source obj,
        (GroundStatics.initialSourceOf first.sourceNext objects).heap source = some obj → False := by
      intro source obj lookup
      simp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · next below =>
        obtain ⟨_, mem, _⟩ := world.2.2.2.2.2.2 source below
        cases mem
      · cases lookup
    exact fun _ => ⟨fun _ _ h => (absent _ _ h).elim, fun _ _ h => (absent _ _ h).elim⟩
  · intro a m _ _
    unfold CheckedTable.File.warm
    rw [statics, cells]
    exact Closing.emptyTables _ _ _ a m

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
