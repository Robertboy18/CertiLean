/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped.Module
public import CertiLean.EndToEnd.Evaluation.ObjectIndexLink
public import CertiLean.EndToEnd.Evaluation.ObjectIndexSource

/-! # Object-index callers selected from an evaluated recording

`requestedRow?` selects the unique function row with a given name. `Prepared` bundles a recording
whose first requested name is the root, its evaluation and link with `ObjectIndexTarget.config`,
and the selected row; `Prepared.runtime` is the `DataRuntime` over the linked program.
`Prepared.Closure` adds the caller layout with one ignored argument, the lookups, the
`ObjectIndexBody` shape and an object return type. From these, `Prepared.callRun` proves
`ClightCallRun` of the two-argument caller, which returns the tag of a readable object and leaves
the source state unchanged, and `Prepared.refines` proves `ShapedModuleCallRefines` for the
selected function at the default primitives and the empty module, for every shape context.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ObjectIndex

open Lean CertiLean.EmitC

/-- The requested implementation has exactly one function row in the evaluation. -/
structure RequestedRow (evaluation : Evaluation) (root : Name) where
  row : FunctionEvaluation
  selected : evaluation.definitions.filter (·.declaration.name == root) = [row]

/-- Select by declaration name and reject absent or ambiguous rows. -/
def requestedRow? (evaluation : Evaluation) (root : Name) : Option (RequestedRow evaluation root) :=
  match selected : evaluation.definitions.filter (·.declaration.name == root) with
  | [row] => some ⟨row, selected⟩
  | _ => none

/-- The selected row is in the recording and is the result of emission and lowering. -/
theorem RequestedRow.emitted {cfg : Config} {recording : Recording} {evaluation : Evaluation} {root}
    (chosen : RequestedRow evaluation root) (evaluated : evaluate cfg recording = .ok evaluation) :
    chosen.row.declaration.name = root ∧ chosen.row.declaration ∈ recording.internalized.declarations.toList ∧
    Direct.emitFunctionDefinition ((evaluate_valid evaluated).section.context recording.runtime) chosen.row.declaration =
      .ok (some chosen.row.definition) ∧ ToClight.lowerFunction cfg.context chosen.row.definition chosen.row.stringTable =
      .ok chosen.row.lowered := by
  have member : chosen.row ∈ evaluation.definitions.filter (·.declaration.name == root) := by
    rw [chosen.selected]; exact List.mem_cons_self
  obtain ⟨member, name⟩ := List.mem_filter.mp member
  exact ⟨eq_of_beq name, (evaluate_valid evaluated).stages.definitions_emitted _ member⟩

/-- One requested implementation, its successful evaluation and the assembly of its own file. -/
structure Prepared (recording : Recording) (root : Name) where
  requested : recording.declarationNames[0]? = some root
  initializers : List String
  initializers_eq : recording.importedInitializers? = some initializers
  evaluation : Evaluation
  evaluated : evaluate (ObjectIndexTarget.config initializers) recording = .ok evaluation
  linked : (ObjectIndexTarget.config initializers).Linked evaluation.lowered
  chosen : RequestedRow evaluation root

/-- Recover the program and its unique row from the successful executable checks. -/
def Prepared.ofChecks {recording : Recording} (root : Name) {initializers : List String}
    (initializers_eq : recording.importedInitializers? = some initializers) {evaluation : Evaluation}
    (evaluated : evaluate (ObjectIndexTarget.config initializers) recording = .ok evaluation)
    (requested : recording.declarationNames[0]? = some root) (selected : (requestedRow? evaluation root).isSome)
    (assembled : ((ObjectIndexTarget.config initializers).link evaluation.lowered).toOption.isSome) : Prepared recording root :=
  ⟨requested, initializers, initializers_eq, evaluation, evaluated,
    ((ObjectIndexTarget.config initializers).link evaluation.lowered).toOption.get assembled,
    (requestedRow? evaluation root).get selected⟩

variable {recording : Recording} {root : Name} (prepared : Prepared recording root)

/-- The global identifier of the selected definition in the lowered file. -/
def Prepared.symbol := LP64ClightContext.sourceIdentifier prepared.chosen.row.definition.name

open Compiler.LCNF CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap Source.Model

/-- The assembled program, shared by the checked run and the exported claim. -/
def Prepared.entryProgram := prepared.linked.program

/-- The lowered function in the uniquely selected row. -/
def Prepared.entryFunction := prepared.chosen.row.lowered.function

/-- The source declaration in the same row as the lowered function. -/
def Prepared.entryDeclaration := prepared.chosen.row.declaration

/-- The data runtime over the actual linked program and its inline-closure header. -/
def Prepared.runtime := DataRuntime EndToEnd.dispatcherBase prepared.entryProgram ObjectIndexTarget.headerIds.projection

/-- The impure body, both internal target definitions, their caller layout and return ABI. -/
structure Prepared.Closure : Type where
  layout : ObjectIndexTarget.Layout
  matched : layout.Matches prepared.chosen.row.lowered.function
  arity : layout.ignored.length = 1
  checks : ObjectIndexTarget.Lookups prepared.evaluation.lowered prepared.symbol prepared.chosen.row.lowered.function
  body : ObjectIndexBody prepared.chosen.row.declaration
  returnType : Direct.ofImpureType prepared.chosen.row.declaration.type = .ok Surface.CType.leanObjectPointer

variable (closure : prepared.Closure)

/-- The complete impure code returned by the checked declaration. -/
def Prepared.sourceCode : Code .impure := .let closure.body.result (.return closure.body.result.fvarId)

include closure

/-- The actual two-argument caller returns a readable source tag without changing the state. -/
theorem Prepared.callRun (ignored : Runtime.Value) {state value tag} (read : objectTag? state value = some tag) :
    ClightCallRun prepared.entryProgram prepared.runtime ObjectIndexTarget.headerIds.projection
      prepared.entryFunction (GeneratedValueType · prepared.entryDeclaration.type)
      [ignored, value] state state (.tagged tag) :=
  (ObjectIndexTarget.linkedRun prepared.linked (evaluate_valid prepared.evaluated) closure.checks closure.matched
    (DataRuntimeIncludes.dataRuntime _ _ _).isScalar [ignored] closure.arity read
    (GeneratedValueType.tagged _ _ closure.returnType)).2

/-- Every execution of the selected body refines the caller, independently of parameter shapes. -/
theorem Prepared.refines (shapes : ShapeContext) :
    ShapedModuleCallRefines prepared.entryProgram prepared.runtime ObjectIndexTarget.headerIds.projection
      prims shapes [] prepared.entryFunction prepared.entryDeclaration (prepared.sourceCode closure) := by
  intro arguments state entry last result _ _ bound run
  have len := bindParams_length_eq_of_some bound
  change prepared.chosen.row.declaration.params.toList.length = arguments.length at len
  rw [closure.body.params_eq] at len
  obtain ⟨ignored, value, rfl⟩ : ∃ ignored value, arguments = [ignored, value] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two _ len.symm⟩
  obtain rfl := Option.some.inj (bound.symm.trans (closure.body.bind_eq state ignored value (prims.closeCalls [])))
  obtain ⟨tag, read, rfl, rfl⟩ := (closure.body.closed_exec_iff closure.body.value_eq ..).mp run
  rw [closure.body.leave_eq]
  exact prepared.callRun closure ignored read

end CertiLean.EndToEnd.ObjectIndex
