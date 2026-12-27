/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.ByteTagReturns
public import CertiLean.EndToEnd.Evaluation.Assembly
public import CertiLean.Program.Certificate.FunctionMember

/-! # Byte-index callers selected from an evaluated recording

For a root name, `select?` picks the function row of an `Evaluation` with that name when it is
the only row with that name and its lowered function has a byte-tag caller layout
(`ByteTagCaller.lp64Layout?`). `Candidate.Checked` requires that the lowered body equals
`ByteTagCaller.function` of that layout and that the lowered definitions contain this caller and
the immediate-header tag wrapper. Under these checks,
`Candidate.framedSteps` runs the call on any byte in 71 steps with empty traces that preserve
existing blocks, and `Candidate.returnsValue` proves `Returns` in the linked program for the byte
encoding of any value. `Prepared` bundles a recording whose first requested name is the root, its
evaluation and link with the `lp64OriginalImmediate` configuration, and the candidate;
`Prepared.entryReturns` restates the return claim for it.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ByteIndex

open Lean CertiLean.EmitC CertiLean.CompCert.V318

/-- The row for the requested implementation, with the local names recovered from its lowering. -/
structure Candidate (evaluation : Evaluation) (root : Name) where
  row : FunctionEvaluation
  selected : evaluation.definitions.filter (·.declaration.name == root) = [row]
  layout : ByteTagCaller.Layout
  recovered : ByteTagCaller.lp64Layout? row.lowered.function = some layout

/-- Selection tests names and layout, not the semantics or even the body of the caller. -/
def select? (evaluation : Evaluation) (root : Name) : Option (Candidate evaluation root) :=
  match selected : evaluation.definitions.filter (·.declaration.name == root) with
  | [row] =>
    match recovered : ByteTagCaller.lp64Layout? row.lowered.function with
    | none => none
    | some layout => some ⟨row, selected, layout, recovered⟩
  | _ => none

variable {evaluation : Evaluation} {root : Name} (candidate : Candidate evaluation root)

/-- The global identifier of the selected definition in the lowered file. -/
def Candidate.symbol : Clight.Ident := LP64ClightContext.sourceIdentifier candidate.row.definition.name

/-- Check the entire internal caller and wrapper, not just their symbols or their signatures. -/
structure Candidate.Checked : Prop where
  body : candidate.row.lowered.function = ByteTagCaller.function candidate.layout
  caller : evaluation.lowered.definitions.find? (·.1 == candidate.symbol) =
    some (candidate.symbol, .function (.internal candidate.row.lowered.function))
  wrapper : evaluation.lowered.definitions.find? (·.1 == ByteTagCaller.lp64Ids.wrapper) =
    some (ByteTagCaller.lp64Ids.wrapper, .function (.internal
      (OriginalImmediateHeader.wrapperFunction ByteTagCaller.lp64Ids)))

/-- The selected row really emits and lowers the declaration of this name in the recording. -/
theorem Candidate.emitted {cfg : Config} {recording : Recording} (valid : evaluation.Valid cfg recording) :
    candidate.row.declaration.name = root ∧ candidate.row.declaration ∈ recording.internalized.declarations.toList ∧
    Direct.emitFunctionDefinition (valid.section.context recording.runtime) candidate.row.declaration =
      .ok (some candidate.row.definition) ∧
    ToClight.lowerFunction cfg.context candidate.row.definition candidate.row.stringTable = .ok candidate.row.lowered := by
  have member : candidate.row ∈ evaluation.definitions.filter (·.declaration.name == root) := by
    rw [candidate.selected]; exact List.mem_cons_self
  obtain ⟨found, name_eq⟩ := List.mem_filter.mp member
  exact ⟨eq_of_beq name_eq, valid.stages.definitions_emitted _ found⟩

variable {initializers : List String}
  (linked : (Config.lp64OriginalImmediate initializers).Linked evaluation.lowered)

/-- Looking up the caller in this very program returns the selected internal body. -/
theorem Candidate.resolves (checks : candidate.Checked) :
    ∃ block,
      (Concrete.Global.ofProgram linked.program.input).findSymbol candidate.symbol = some block ∧
      (Concrete.Global.ofProgram linked.program.input).findFunction (.pointer block Concrete.Offset.zero) =
        some (.internal candidate.row.lowered.function) :=
  Program.assemble_internalFunction_resolution (List.mem_of_find?_eq_some checks.caller) linked.assemble_eq

/-- The unrestricted byte run preserves existing blocks, including when the byte is not the
encoding of a constructor. The final memory does not depend on the continuation. -/
theorem Candidate.framedSteps (checks : candidate.Checked) (byte : UInt8)
    (runtime : Concrete.Runtime.Interface) (memory : Concrete.Memory.State) :
    ∃ final, memory.PreservesExistingBlocks final ∧ ∀ continuation,
      ClightSemantics.Steps (Concrete.clightModel linked.program runtime)
        (Concrete.Laws.Clight1FunctionEntry linked.program runtime)
        (.calling (.internal candidate.row.lowered.function) [.int byte.toUInt32] continuation memory)
        (List.replicate 71 runtime.emptyTrace)
        (.returning (.long (Concrete.Runtime.taggedWord byte.toNat)) continuation.callContinuation final) :=
  ByteTagCaller.lp64_steps candidate.recovered checks.body
    (Program.assemble_definitionNamesNodup _ _ _ _ _ _ linked.assemble_eq)
    (OriginalImmediateHeader.required_mem_of_build linked.header_eq ByteTagCaller.lp64Ids_eq
      (List.mem_of_find?_eq_some checks.wrapper) linked.assemble_eq) byte memory

/-- In the same program, the caller returns the represented source result for each input. -/
theorem Candidate.returnsValue (checks : candidate.Checked) {α : Type} {encode : α → UInt8} {index : α → Nat}
    (encoded : ∀ value, (encode value).toNat = index value) (value : α) :
    Returns linked.program candidate.row.lowered.function [.uint8 (encode value)]
      (.uint64 (Concrete.Runtime.taggedWord (index value))) := by
  intro runtime memory continuation
  obtain ⟨final, _, runs⟩ := candidate.framedSteps linked checks (encode value) runtime memory
  rw [← encoded value]
  exact ⟨_, final, runs continuation⟩

/-- All artifacts used by the check, tied to the first requested root and the actual initializer
list of the same recording. Public visibility is not needed for an internal function's return. -/
structure Prepared (recording : Recording) (root : Name) where
  requested : recording.declarationNames[0]? = some root
  initializers : List String
  initializers_eq : recording.importedInitializers? = some initializers
  evaluation : Evaluation
  evaluated : evaluate (.lp64OriginalImmediate initializers) recording = .ok evaluation
  linked : (Config.lp64OriginalImmediate initializers).Linked evaluation.lowered
  candidate : Candidate evaluation root

/-- Assemble an already evaluated recording. Keeping selection and linking as separate
projections lets proofs about the caller reduce without also normalizing the entire header. -/
def Prepared.ofChecks {recording : Recording} (root : Name) {initializers : List String}
    (initializers_eq : recording.importedInitializers? = some initializers) {evaluation : Evaluation}
    (evaluated : evaluate (.lp64OriginalImmediate initializers) recording = .ok evaluation)
    (requested : recording.declarationNames[0]? = some root) (selected : (select? evaluation root).isSome)
    (assembled : ((Config.lp64OriginalImmediate initializers).link evaluation.lowered).toOption.isSome) :
    Prepared recording root :=
  ⟨requested, initializers, initializers_eq, evaluation, evaluated,
    ((Config.lp64OriginalImmediate initializers).link evaluation.lowered).toOption.get assembled,
    (select? evaluation root).get selected⟩

/-- Complete-program certificate for the same checked input as the selected function. -/
def Prepared.certificate {recording : Recording} (prepared : Prepared recording root) :=
  prepared.linked.certificate (evaluate_valid prepared.evaluated)

/-- The program assembled from this recording, kept named during specialization. -/
def Prepared.entryProgram {recording : Recording} (prepared : Prepared recording root) :=
  prepared.linked.program

/-- The lowered implementation of the selected root in the prepared recording. -/
def Prepared.entryFunction {recording : Recording} (prepared : Prepared recording root) :=
  prepared.candidate.row.lowered.function

/-- Specialize the checked return without reducing the assembled program. -/
theorem Prepared.entryReturns {recording : Recording} (prepared : Prepared recording root)
    (checks : prepared.candidate.Checked) {α : Type} {encode : α → UInt8} {index : α → Nat}
    (encoded : ∀ value, (encode value).toNat = index value) (value : α) :
    Returns prepared.entryProgram prepared.entryFunction [.uint8 (encode value)]
      (.uint64 (Concrete.Runtime.taggedWord (index value))) :=
  prepared.candidate.returnsValue prepared.linked checks encoded value

end CertiLean.EndToEnd.ByteIndex
