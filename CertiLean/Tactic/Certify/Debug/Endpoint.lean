/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.File
public import CertiLean.Tactic.Certify.CheckedTable.InProgram

/-!
# Checked debug wrappers in arbitrary containing programs

The file has no stored terms. The graph theorem therefore constructs each
caller's world and memory. The callback may be code in a larger program,
provided the extension preserves the enabled C prototypes. Its application
must terminate by the counted callback rules. The generated runtime has
visible host actions and the wrapper conclusion is existential in traces.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {whole : Clight.ProgramInput} {inline : input.inlineClosure = true}

/-- Construct a counted memory for every caller graph. All closure calls
must be runs of actual functions in this program, including calls made
directly by a runtime helper. -/
def Runs (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface)
    (other : Name → Value) (calls : SourceCalls),
    let codes := codePointerMap input.program (input.resolved.context input.runtime) other
    Callbacks file base codes calls →
      GraphRuns codes input.program
        (fun entry heap => model input.program gives base (MpzGhost.withMalloc entry heap).headed)
        ((file.source (table (MatchedApplyClosure calls)) (fun _ => .tagged 0)
          (MatchedApplyClosure calls) gives).closeCallsAt file.globals file.declarations)
        member.function member.declaration member.code

/-- Cover both the emitted file and each larger program that retains its
external declarations. Callback proofs refer to that actual larger program. -/
def ProgramRuns (file : CheckedTable.File input) (member : Closing.Input) : Prop :=
  Runs file member ∧
  ∀ {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory),
    Linked (input.within whole contains starts).program (enabled input.program) →
      Runs (file.inProgram contains starts) member

/-- Verify the bodies in the linked program itself. In particular, any
callback code reached there is looked up in its own program. -/
theorem certify (inline : input.inlineClosure = true)
    (layout : ∀ apply value,
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
        file.Layout (table apply) value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (closures : file.need.closures = true)
    (statics : file.module.statics = [])
    (cells : file.module.cells = [])
    (defined : TablesDefined file.need input.program file.excluded)
    (ordinary : Closing.Input.declaresTable (input :: file.members) = false)
    (declares : input.externsCheck = true)
    (linked : Linked input.program (enabled input.program))
    (bodies : ∀ {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
        (starts : ∃ memory, Global.initialMemory whole = some memory)
        apply value {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers (input.within whole contains starts).program target ghost true),
      (file.inProgram contains starts).Bodies (table apply)
        (bindings (enabled input.program)) value apply inline layers)
    (found : member ∈ file.members)
    (same : file.inProgram (.refl input.contains.nodup) input.starts = file) :
    ProgramRuns file member := by
  have checked : Closing.Input.TablesFile file.need input file.members file.excluded :=
    ⟨defined, Closing.Input.of_externsCheck declares input.contains, ordinary⟩
  have within : ∀ {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
      (starts : ∃ memory, Global.initialMemory whole = some memory),
      Linked (input.within whole contains starts).program (enabled input.program) →
        Runs (file.inProgram contains starts) member := by
    intro whole contains starts kept gives base other calls codes callbacks
    have accepted := (layout (MatchedApplyClosure calls) (fun _ => .tagged 0)
      (by rw [cells]; exact nofun)).inProgram contains starts
    have available := checked.unit (.refl _) contains starts
      (tables (input.within whole contains starts).program gives base)
      (arrays (input.within whole contains starts).program gives base)
    exact CheckedTable.File.graphRuns (warm (inline := inline) accepted internal closures
      (fun layers => bodies contains starts _ _ layers) available kept
      (codePointers_codePointerMap _ _ other) callbacks found) statics
      ((file.cells contains starts).trans cells)
  have own := within (.refl input.contains.nodup) input.starts linked
  rw [same] at own
  exact ⟨own, within⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
