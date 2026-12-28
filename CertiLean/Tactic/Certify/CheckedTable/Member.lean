/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.InProgram
public import CertiLean.EndToEnd.EntryCheck.Callees

/-!
# Actual bodies of checked files

The declarations in the file determine both the source code and the
emitted Clight functions. A user of these checks need only select a member.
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
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {runtime : Runtime.Interface} {ghost : MpzGhost}
  {inline : input.inlineClosure = true}
  {layers : RouteLayers input.program runtime ghost true}
  {member : Closing.Input}

/-- A checked body comes from a declaration with that body, never an
external declaration which could default to `unreach`. -/
theorem Bodies.code (bodies : file.Bodies T bindings value apply inline layers)
    (found : member ∈ file.members) :
    member.declaration.value = .code member.code := by
  obtain ⟨callee, same, _⟩ := bodies member found
  unfold Closing.Input.code
  rw [← same, callee.value]

/-- The internal map puts exactly the Clight definition of the member at
the selected source name. -/
theorem Layout.lookup (layout : file.Layout T value)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (found : member ∈ file.members) :
    file.functions member.declaration.name = some member.function := by
  rw [internal]
  have names := layout.names
  rw [declarations, List.map_map] at names
  exact Closing.moduleFunctions_of_mem names found

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
