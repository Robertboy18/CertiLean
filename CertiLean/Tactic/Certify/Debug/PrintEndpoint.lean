/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.PrintLink

/-!
# Debug traces in every suitable linked program

The graph theorem constructs a memory for every caller heap. The selected
stream slots are determined by that memory. The caller supplies the
ordinary counted executions of the value conversion and continuation,
and the stream implementation supplies its own counted methods.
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

variable {input member : Closing.Input} {file : CheckedTable.File input}

/-- Checked execution at a fixed linked program. The callbacks, graph
and stream slots may vary independently on every use. -/
def LinkedAt {io : Closing.Input} (file : CheckedTable.File input) (member : Closing.Input)
    (stderr : CheckedTable.File io) (link : Link input io) : Prop :=
  let i := input.within link.whole link.reader link.starts
  let f := file.inProgram link.reader link.starts
  let stream := stderr.inProgram link.stream link.starts
  ∃ initial address first objects,
    Global.initialMemory i.program.input = some initial ∧
    GroundValueInitialWorld i.program [] [] [] initial address first objects ∧
    ∀ (digits : DigitTable) state, HeapGraph.Extended link.codes
        (GroundStatics.initialSourceOf first.sourceNext objects) state →
      ∃ allocation memory, allocation.digits = digits ∧
        HeapHeld .all link.codes True (fun _ => False) allocation state memory ∧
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
            ((f.source (table writer (MatchedApplyClosure calls)) emptyValue
              (MatchedApplyClosure calls) gives).closeCallsAt f.globals f.declarations)
            (fun _ => False) allocation state memory

/-- The checked file uses a declared debug operation. In any containing
program with the checked stderr helper and a common code map, every
terminating source run on the constructed graph has a related Clight run. -/
def ProgramRuns (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  declaration ∈ input.program.input.definitions ∧
  ∀ {io : Closing.Input} (stderr : CheckedTable.File io), Stderr stderr →
    stderr.need = file.need → ∀ link : Link input io,
      LinkedAt file member stderr link

/-- The caller layouts, prototypes, body checks and linked writer suffice
to execute the checked member on every such graph. -/
theorem certify (inline : input.inlineClosure = true)
    (layout : ∀ writer apply value,
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
        file.Layout (table writer apply) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (closures : file.need.closures = true)
    (drops : file.need.drops = true)
    (bytes : file.need.byteWrites = false)
    (statics : file.module.statics = [])
    (cells : file.module.cells = [])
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
    ProgramRuns file member := by
  refine ⟨mem_of_functionAt present, ?_⟩
  intro io stderr checked compatible link
  unfold LinkedAt
  intro i f stream
  obtain ⟨initial, init, address, first, objects, world⟩ := i.emptyInitialWorld
  have started : StaticStart i.program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  refine ⟨initial, address, first, objects, init, world, ?_⟩
  intro digits state graph
  obtain ⟨a, m, _, same, _, held, _⟩ := graph.realize (started.withDigits digits).heapHeld
  refine ⟨a, m, same, held, ?_⟩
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
  have accepted := (layout writer apply emptyValue (by rw [cells]; exact nofun)).inProgram
    link.reader link.starts
  have noReads : f.warm emptyValue (fun _ => False) a m := by
    unfold CheckedTable.File.warm
    have noCells : f.module.cells = [] := (file.cells link.reader link.starts).trans cells
    have noStatics : f.module.statics = [] := statics
    rw [noCells, noStatics]
    exact Closing.emptyTables _ _ _ a m
  refine CheckedTable.File.atGraph (file := f) (member := member) (T := table writer apply)
    (gives := gives) (apply := apply) (base := model i.program gives base via)
    held (fun on => Bool.noConfusion (bytes.symm.trans on)) noReads ?_
  intro args entry result final
  exact warm (input := i) (file := f) (writer := writer) (output := via) (inline := inline)
    accepted internal closures drops
    (fun layers => bodies link.reader link.starts writer apply emptyValue layers)
    available link.request callbacks link.callerCode (write_keeps streamMethods) a state.heap
    (link.writes inline checked compatible streamMethods placed state.heap)
    found args state entry result final

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
