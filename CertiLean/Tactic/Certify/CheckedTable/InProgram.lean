/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Layout
public import CertiLean.EndToEnd.Closing.Closure.Everywhere

/-!
# A checked file linked with callback code

The inputs and their declarations are those of the original C file.
The containing program may define the callbacks used by the file. The
body witnesses are checked against that containing program, where
`BodyModule.within` installs the individual call targets.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {Op : Type} {T : Source.Model.CallTable Op}
  {whole : Clight.ProgramInput}

/-- Check a file in a program containing it. Only the checked program and
the proofs locating the call targets in that program change. -/
noncomputable def inProgram (file : File input) (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) :
    File (input.within whole contains starts) where
  members := file.members
  globals := file.globals
  functions := file.functions
  module := file.module.within contains
  need := file.need
  smallTags := file.smallTags
  fieldReads := file.fieldReads
  excluded := file.excluded
  checked := file.checked
  tag := file.tag

/-- A containing program has exactly the same list of closed terms for
this file. -/
theorem cells (file : File input) (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) :
    (file.inProgram contains starts).module.cells = file.module.cells := by
  simp only [inProgram, BodyModule.cells, BodyModule.within, List.map_map]
  rfl

/-- The layout checks inspect only the original file. -/
theorem Layout.inProgram (layout : file.Layout T value)
    (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) :
    (file.inProgram contains starts).Layout T value := by
  have same : (file.inProgram contains starts).stored value = file.stored value := by
    unfold stored
    rw [file.cells]
    rfl
  exact ⟨layout.names, layout.ordinary, layout.recorded, layout.entries, layout.inPlace,
    layout.extra, layout.outside, by rw [same]; exact layout.fresh,
    by rw [same]; exact layout.unstored, by rw [same]; exact layout.unmapped,
    by rw [file.cells]; exact layout.typed, by rw [same]; exact layout.tagged⟩

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
