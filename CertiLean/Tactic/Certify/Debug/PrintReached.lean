/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.PrintMerge

/-!
# Debug traces after global initialization

A trace reader can load a string or thunk from a static object, or read
a populated once cell. Keep its source table and memory placement in the
statement. The writer remains the checked stderr export in the same link.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Print

open CertiLean.Source.Model (StreamChannel)
open CertiLean.EmitC.ToClight

section Reader

variable {input member : Closing.Input} {file : CheckedTable.File input}

/-- For the chosen code addresses and stored values, run the reader on
any represented heap carrying the same warm tables. -/
def ReachedAt {io : Closing.Input} (file : CheckedTable.File input) (member : Closing.Input)
    (stderr : CheckedTable.File io) (link : Link input io) : Prop :=
  let i := input.within link.whole link.reader link.starts
  let f := file.inProgram link.reader link.starts
  let stream := stderr.inProgram link.stream link.starts
  ∀ (value : Name → SourceValue), (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ reserved allocation state memory,
      HeapHeld .all link.codes True reserved allocation state memory →
      f.warm value reserved allocation memory →
      ∀ roots : StreamChannel → SourceAddress, (∀ ch, (state.heap (roots ch)).isSome) →
      ∀ (gives : Source.Model.ForeignAnswers) (calls methods : SourceCalls) (depth : Nat),
        let slots := StdStream.blocks allocation roots
        let base := link.base gives slots
        let writer := write stream gives roots methods
        Callbacks f base link.codes calls →
        stream.Callbacks emptyValue base link.codes methods depth →
        CheckedTable.File.AtGraph member i.program
          (model i.program gives base (link.output gives slots depth)
            (MpzGhost.withMalloc allocation state.heap).headed)
          ((f.source (table writer (MatchedApplyClosure calls)) value
            (MatchedApplyClosure calls) gives).closeCallsAt f.globals f.declarations)
          reserved allocation state memory

/-- With a checked writer, a reader may use the statics and once cells
of its own recording. The two files share a program and a heap invariant. -/
def ReachedRuns (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  declaration ∈ input.program.input.definitions ∧
  ∀ {io : Closing.Input} (stderr : CheckedTable.File io), Stderr stderr →
    stderr.need = file.need → ∀ link : Link input io,
      ReachedAt file member stderr link

/-- Check all linked bodies with the actual tables, without assuming
either table to be empty. -/
theorem certifyReached (inline : input.inlineClosure = true)
    (layout : ∀ writer apply value,
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
        file.Layout (table writer apply) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (closures : file.need.closures = true)
    (drops : file.need.drops = true)
    (bytes : file.need.byteWrites = false)
    (defined : TablesDefined file.need input.program file.excluded)
    (ordinary : Closing.Input.declaresTable (input :: file.members) = false)
    (declares : input.externsCheck = true)
    (present : functionAt input.program.input.definitions declaration.1 = some fundef)
    (bodies : ∀ {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
        (starts : ∃ memory, Global.initialMemory whole = some memory)
        writer apply value {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers (input.within whole contains starts).program target ghost true),
      (file.inProgram contains starts).Bodies (table writer apply)
        bindings value apply inline layers)
    (found : member ∈ file.members) :
    ReachedRuns file member := by
  refine ⟨mem_of_functionAt present, ?_⟩
  intro io stderr checked compatible link
  unfold ReachedAt
  intro i f stream value typed reserved a state m held placedTables
  intro roots live gives calls methods depth slots base writer callbacks streamMethods
  have placed : StdStream.Placed roots slots a := by
    refine StdStream.placed fun ch => ?_
    obtain ⟨_, hit⟩ := Option.isSome_iff_exists.mp (live ch)
    exact (held.relation dispatcherIds).heapAddressBelow hit
  let via := link.output gives slots depth
  let apply := MatchedApplyClosure calls
  have files : Closing.Input.TablesFile file.need input file.members file.excluded :=
    ⟨defined, Closing.Input.of_externsCheck declares input.contains, ordinary⟩
  let act := fun ghost => action i.program (via ghost)
  have available := files.unit (.refl _) link.reader link.starts
    (Host.tables act i.program gives base) (Host.arrays act i.program gives base)
  have accepted := (layout writer apply value typed).inProgram link.reader link.starts
  refine CheckedTable.File.atGraph (file := f) (member := member) (T := table writer apply)
    (gives := gives) (apply := apply) (base := model i.program gives base via)
    held (fun on => Bool.noConfusion (bytes.symm.trans on)) placedTables ?_
  intro args entry result final
  exact warmAt (input := i) (file := f) (writer := writer) (output := via) (inline := inline)
    accepted internal closures drops
    (fun layers => bodies link.reader link.starts writer apply value layers)
    available link.request callbacks link.callerCode (write_keeps streamMethods) a state.heap
    (link.writes inline checked compatible streamMethods placed state.heap)
    found args state entry result final

end Reader

variable {input io : Closing.Input} {file : CheckedTable.File input}
  {stderr : CheckedTable.File io}

/-- The actual merged program is available even when the reader needs
an initialized table. The caller still supplies the corresponding heap. -/
structure MergedReached (file : CheckedTable.File input) (stderr : CheckedTable.File io) : Prop where
  reader : ReachedRuns file input
  output : Stderr stderr
  compatible : stderr.need = file.need
  merged : ∃ link : Link input io, link.whole = input.file.merge io.file ∧
    ReachedAt file input stderr link

/-- Reuse the same linker and stream lookup checks as the empty-file theorem. -/
theorem mergedReached (reader : ReachedRuns file input) (writer : Stderr stderr)
    (pair : Pair input io) (same : stderr.need = file.need)
    (request : functionAt (input.file.merge io.file).definitions declaration.1 = some fundef)
    (getters : StdStream.channels.map (CheckedTable.definition pair.program StreamChannel.symbol) =
      StdStream.channels.map (StdStream.bindings (fun _ => .one)
        (StdStream.enabled io.program)).fundef) :
    MergedReached file stderr := by
  obtain ⟨link, eq⟩ := pair.exists_link (mem_of_functionAt request) (pair.linked getters)
  exact ⟨reader, writer, same, link, eq, reader.2 stderr writer same link⟩

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
