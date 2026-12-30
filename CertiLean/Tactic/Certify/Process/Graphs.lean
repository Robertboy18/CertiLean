/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Verified
public import CertiLean.Tactic.Certify.Process.Publish
public import CertiLean.Tactic.Certify.CheckedTable.AtGraph

/-!
# Warm process calls from constructed argument graphs
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)
open CertiLean.EndToEnd
open CertiLean.Source.Model (CallFamily RuntimeTable WaitOp)
open Lean.Compiler.LCNF

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {apply : CheckedTable.Application}
  {cls : Classes} {slots : Slots} {gives : ForeignAnswers}
  {initial : BlockAllocation} {snapshot : Memory.State} {codes : Name → Value}
  {ghost : MpzGhost} {runtime : Runtime.Interface} {baseRuntime : MpzGhost → Runtime.Interface}
  {heap : CertiLean.Runtime.Heap} {inline : input.inlineClosure = true}

variable {member : Closing.Input} {ordinary : List Contract.Entry} {reserved : Block → Prop}
  {s : CertiLean.Runtime.State} {strings : Prop}

/-- At the actual warm entry, every typed terminating call runs against
the registered slots of this same allocation and memory. -/
def Calls (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (slots : Slots) (value : Name → SourceValue)
    (codes : Name → Value) (reserved : Block → Prop) (a : BlockAllocation)
    (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  ∀ cls gives (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives) →
    CodePointers input.program (input.resolved.context input.runtime) codes →
    CheckedTable.File.AtGraph member input.program (base (MpzGhost.withMalloc a s.heap).headed)
      ((source file cls slots value gives).closeCallsAt file.globals file.declarations)
      reserved a s m

/-- Read and register the physical slots using the heap relation itself. -/
theorem Reader.callsOn (v : Reader file member ordinary strings)
    (typed : file.TypedCells value)
    (held : HeapHeld file.need.toRouteNeeds codes strings
      reserved initial s snapshot)
    (bytes : file.need.byteWrites = true → ByteStorage initial s snapshot)
    (warm : file.warm value reserved initial snapshot)
    (physical : FixedTask.Physical slots initial s snapshot) :
    Calls file member ordinary slots value codes reserved initial s snapshot := by
  intro cls gives base runtime pointers
  have ready := held.tieHeld Program.GeneratedMainInlineHeader.identifiers.projection
  have registered := FixedTask.register ready.relation physical
  intro args entry result final types bound exec targets related casted caller locals temps k tmp
  obtain ⟨v, m, w, traces, steps, extension, frame, after, _, word, type⟩ :=
    v.run typed registered runtime pointers s.heap args s entry result final types bound exec
      reserved initial snapshot targets caller locals temps k tmp ready.relation
      ⟨ready.counts, { ready.tied with
        byteSpace := fun on => (bytes on).1
        byteOwner := fun on => (bytes on).2 }, physical.holds ready.relation⟩
      held.reservedValid warm related casted
  exact ⟨v, m, w, traces, steps, extension, frame, after.withIds _, word, type⟩

/-- A complete collector supplies the same pointwise call rule. -/
theorem Verified.callsOn (v : Verified file member ordinary strings)
    (typed : file.TypedCells value)
    (held : HeapHeld file.need.toRouteNeeds codes strings
      reserved initial s snapshot)
    (bytes : file.need.byteWrites = true → ByteStorage initial s snapshot)
    (warm : file.warm value reserved initial snapshot)
    (physical : FixedTask.Physical slots initial s snapshot) :
    Calls file member ordinary slots value codes reserved initial s snapshot :=
  v.reader.callsOn typed held bytes warm physical

/-- A caller with the full heap profile can restrict to the checked file. -/
theorem Verified.calls (v : Verified file member ordinary strings)
    (typed : file.TypedCells value)
    (held : HeapHeld .all codes True reserved initial s snapshot)
    (bytes : file.need.byteWrites = true → ByteStorage initial s snapshot)
    (warm : file.warm value reserved initial snapshot)
    (physical : FixedTask.Physical slots initial s snapshot) :
    Calls file member ordinary slots value codes reserved initial s snapshot :=
  v.callsOn typed held.of_all bytes warm physical

/-- A reader's conclusion at one concrete caller state. -/
abbrev ReaderAt := Slots → (Name → SourceValue) → (Name → Value) → (Block → Prop) →
  BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop

/-- Realize every caller graph and keep the physical task blocks and
warm cells available to the reader chosen by the file proof. -/
def GraphsFor (file : CheckedTable.File input) (read : ReaderAt) : Prop :=
  ∀ value, file.TypedCells value → ∀ codes reserved a s m slots,
    HeapHeld .all codes True reserved a s m →
    (file.need.byteWrites = true → ByteStorage a s m) →
    file.warm value reserved a m →
    FixedTask.Physical slots a s m →
    ∀ state, HeapGraph.Extended codes s state →
      ∃ later memory, a.Extends later ∧ later.digits = a.digits ∧
        Memory.State.PreservesReservedBlocks reserved m memory ∧
        HeapHeld .all codes True reserved later state memory ∧
        FixedTask.Physical slots later state memory ∧
        read slots value codes reserved later state memory

/-- Graph realization and transport are independent of the reader's
closure semantics. All readers use the same actual task registration. -/
theorem graphsFor {read : ReaderAt}
    (run : ∀ {value slots codes reserved initial s snapshot},
      file.TypedCells value →
      HeapHeld .all codes True reserved initial s snapshot →
      (file.need.byteWrites = true → ByteStorage initial s snapshot) →
      file.warm value reserved initial snapshot →
      FixedTask.Physical slots initial s snapshot →
      read slots value codes reserved initial s snapshot) : GraphsFor file read := by
  intro value typed codes reserved initial s snapshot slots held bytes warm physical state graph
  obtain ⟨later, memory, ext, same, kept, final, stable, carried⟩ := graph.realizeKeeping held
  have placed := physical.later held ext stable
  refine ⟨later, memory, ext, same, kept, final, placed, run typed final ?_ ?_ placed⟩
  · intro on
    exact ⟨carried byteSpace_fact (bytes on).1, carried byteOwner_fact (bytes on).2⟩
  · exact Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm ext kept

/-- A warm module may register any collection of persistent task results.
Construct all caller graphs over it, preserving both the warm cells and
the physical blocks that govern subsequent source and target gets. -/
def GraphRuns (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  GraphsFor file (Calls file member ordinary)

/-- Graph construction never requires guessing an answer from the host
or choosing a schedule. Both remain universally quantified in Calls. -/
theorem Reader.graphRuns (v : Reader file member ordinary strings) : GraphRuns file member ordinary := by
  apply graphsFor
  exact fun {_ _ _ _ _ _ _} typed held => v.callsOn typed held.of_all

/-- The same graph construction for the complete declaration list. -/
theorem Verified.graphRuns (v : Verified file member ordinary strings) : GraphRuns file member ordinary :=
  v.reader.graphRuns

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
