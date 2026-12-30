/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Check
public import CertiLean.Tactic.Certify.Streams.Endpoint
public import CertiLean.Tactic.Certify.Streams.Statics

/-!
# Stream calls in a program with callback implementations

The getter declarations are external and must keep their precise prototypes.
The linker may replace other declarations by definitions, including the
conversion of a static string and methods of redirected streams. Each body
check works with the complete program as a variable. Both the file itself
and every such larger program have the counted and graph conclusions.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean CertiLean.EndToEnd CertiLean.EmitC.ToClight

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {whole : Clight.ProgramInput} {contains : whole.Contains input.whole}
  {starts : ∃ memory, Global.initialMemory whole = some memory}

local notation "wholeInput" => input.within whole contains starts
local notation "wholeFile" => file.inProgram contains starts

/-- The property of the actual file and all its extensions with the same
getter declarations. The original program is an explicit conjunct. -/
def InPrograms (file : CheckedTable.File input)
    (property : ∀ {i : Closing.Input}, CheckedTable.File i → Prop) : Prop :=
  property file ∧
  ∀ {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory),
    (∀ slots, Linked (input.within whole contains starts).program slots (enabled input.program)) →
    property (file.inProgram contains starts)

/-- The ordinary placement claim for a file and its extensions. -/
def ProgramRuns (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  InPrograms file fun f => Runs f member

/-- The code used for every graph is that of the actual containing
program. The initial state has no static readers. -/
def ProgramGraphs (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  InPrograms file fun {i} f => ∀ value other,
    GraphRuns f member value (codePointerMap i.program (i.resolved.context i.runtime) other)

/-- The file's checked static objects are placed in the larger program's
initial world with their code pointers resolved there. -/
def StaticProgramGraphs (file : CheckedTable.File input) (member : Closing.Input)
    (plan : StaticPlan) (names : List (Name × String)) : Prop :=
  InPrograms file fun {i} f => ∀ other,
    StaticGraphRuns f member plan names
      (codePointerMap i.program (i.resolved.context i.runtime) other)

/-- An empty table accepts every assignment by reduction. The generated
certificate then has exactly the unrestricted type used by stream clients. -/
def assignments (file : CheckedTable.File input) : (Name → SourceValue) → Prop :=
  match file.module.cells with
  | [] => fun _ => True
  | _ :: _ => file.TypedCells

/-- Only cached values constrain an assignment. -/
theorem assignments_iff {value} : assignments file value ↔ file.TypedCells value := by
  cases h : file.module.cells <;> simp [assignments, CheckedTable.File.TypedCells, h]

/-- Gather the checks of a file at every well-typed cell assignment. The caller supplies
no proof of an operation or an execution of the emitted function. -/
theorem certify (inline : input.inlineClosure = true)
    (layout : ∀ roots value,
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
        file.Layout (StreamChannel.table roots) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (defined : TablesDefined file.need input.program file.excluded)
    (ordinary : Closing.Input.declaresTable (input :: file.members) = false)
    (declares : input.externsCheck = true)
    (linked : ∀ slots, Linked input.program slots (enabled input.program))
    (bodies : ∀ {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
        (starts : ∃ memory, Global.initialMemory whole = some memory)
        roots slots value apply {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers (input.within whole contains starts).program target ghost true),
      (file.inProgram contains starts).Bodies (StreamChannel.table roots)
        (bindings slots (enabled input.program)) value apply inline layers) :
    Certified file (enabled input.program) (assignments file) where
  inline := inline
  internal := internal
  layout roots value ok := layout roots value (assignments_iff.mp ok)
  tables := ⟨defined, Closing.Input.of_externsCheck declares input.contains, ordinary⟩
  linked := linked
  bodies := bodies

/-- Run the checked member in a larger program that keeps the selected
getter declarations. All callbacks use that program's code and runtime. -/
theorem Certified.inProgram (checked : Certified file (enabled input.program) (assignments file))
    (found : member ∈ file.members)
    (kept : ∀ slots, Linked (wholeInput).program slots (enabled input.program)) :
    Runs (wholeFile) member := by
  intro roots slots value typed gives base runtime codes pointers calls depth callbacks initial placed heap
  have valid : file.TypedCells value := by
    unfold CheckedTable.File.TypedCells
    rwa [file.cells contains starts] at typed
  exact checked.runAt found (assignments_iff.mpr valid) runtime (kept slots) pointers callbacks roots initial placed heap

/-- The self-link is checked to preserve the file's target list. It has
the precise getter declarations by the certificate itself. -/
theorem Certified.programRuns (checked : Certified file (enabled input.program) (assignments file))
    (found : member ∈ file.members)
    (same : file.inProgram (.refl input.contains.nodup) input.starts = file) :
    ProgramRuns file member := by
  refine ⟨?_, fun {_} _ _ kept => checked.inProgram found kept⟩
  have own := checked.inProgram (contains := .refl input.contains.nodup)
    (starts := input.starts) found checked.linked
  rw [same] at own
  exact own

/-- Construct every extended heap over each of the programs, including
all possible placements of the thread's streams. -/
theorem ProgramRuns.graphRuns (runs : ProgramRuns file member)
    (statics : file.module.statics = []) (cells : file.module.cells = []) :
    ProgramGraphs file member := by
  refine ⟨runs.1.graphRuns statics cells, ?_⟩
  intro whole contains starts kept
  exact (runs.2 contains starts kept).graphRuns statics
    ((file.cells contains starts).trans cells)

/-- The static checks refer to the original translation unit, whose
definitions and pointer globals the containing program preserves. -/
theorem ProgramRuns.staticGraphs (runs : ProgramRuns file member)
    (plan : StaticPlan) (names : List (Name × String))
    (table : file.module.statics =
      names.map fun e => (e.1, LP64ClightContext.sourceIdentifier e.2))
    (cells : file.module.cells = [])
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (named : plan.Named (input.resolved.context input.runtime))
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck file.members file.module.statics = true) :
    StaticProgramGraphs file member plan names := by
  refine ⟨runs.1.staticGraphs plan names table cells sound named reads objects, ?_⟩
  intro whole contains starts kept
  exact (runs.2 contains starts kept).staticGraphs plan names table
    ((file.cells contains starts).trans cells) sound named reads objects

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
