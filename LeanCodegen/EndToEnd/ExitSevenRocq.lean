/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExitSeven.Certificate
import LeanCodegen.CompCert.V318.Rocq

/-!
# The Rocq file of the adapted program of `main : IO UInt32 := pure 7`

`ExitSeven.adaptedProgram.input` is the Clight program that
`ExitSeven.main_terminates_seven` is about for this module
(`adapter.program`): the CompCert helpers, the inline-closure LP64 header with
the imported initializers, the lowered C file of `ExitSeven.Source`, and the
zero-parameter wrapper `lean_codegen_process_entry`, which calls the generated
two-parameter `main` with `0, 0` and is the program's `prog_main`. Its Rocq
encoding, `RocqEncoding.renderBackendCertificateFile`, is the input of the Rocq
side of the backend certificate, as for `Examples.identity`
(`EndToEnd.IdentityRocq`).

The kernel cannot compute that text, so `RocqExport.program?` recomputes the
program from the stages the interpreter can run: the imported initializers of
the sections of `recording`, the header of their configuration, the CompCert
helpers, the evaluation of `recording`, the lookup of the lowered `main` in
the assembled program, and `EntryAdapter.adaptProgram` around it.
`program?_eq` proves that the result is `adaptedProgram.input`, the case of
this module of what `lake exe certify --compcert` checks by the kernel for
every module with `main`. Evaluating `rocqFile?` with the interpreter writes
the Rocq file; `rocqFile?_eq` states what the kernel computes for it.
-/

namespace LeanCodegen.EndToEnd.ExitSeven

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- The assembled program under `config` is the program of `executable`, which `adapter` wraps. -/
theorem assembled?_eq :
    RocqExport.assembled? config recording = some executable.assembled.program := by
  rw [RocqExport.assembled?, configHeader_eq,
    show config.context = Config.lp64.context from rfl, lp64Helpers_eq, evaluation_eq]
  exact ite_eq_left checks.resolved

/-- A member of a list with distinct keys is what `List.lookup` finds under its key. -/
theorem lookup_eq_of_mem {definitions : List (Clight.Ident × Clight.GlobDef)}
    {name : Clight.Ident} {definition : Clight.GlobDef}
    (nodup : (definitions.map Prod.fst).Nodup) (member : (name, definition) ∈ definitions) :
    definitions.lookup name = some definition := by
  induction definitions with
  | nil => cases member
  | cons head tail ih =>
      obtain ⟨key, value⟩ := head
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp member with head_eq | tail_mem
      · cases head_eq
        exact List.lookup_cons_self
      · have name_ne : name ≠ key := by
          rintro rfl
          exact nodup.1 (List.mem_map.mpr ⟨_, tail_mem, rfl⟩)
        rw [List.lookup_cons, show (name == key) = false by simpa using name_ne]
        exact ih nodup.2 tail_mem

/-- The lowered `main` that `adapter` wraps is the definition of `config.main`. -/
theorem mainLookup_eq :
    executable.assembled.program.definitions.lookup config.main =
      some (.function (.internal adapter.occurrence.loweredFunction.function)) := by
  have member := adapter.occurrence.definitionMember
  rw [adapter.occurrence.identifier_eq_main] at member
  exact lookup_eq_of_mem executable.assembled.definitionNamesNodup member

/--
The exported program under `config` is the adapted program of
`main_terminates_seven` for this module.
-/
theorem exported?_eq : RocqExport.exported? config recording = some adaptedProgram.input := by
  have adapted_eq : adaptedProgram.input =
      EntryAdapter.adaptProgram executable.assembled.program RocqExport.wrapperIdentifier
        RocqExport.resultIdentifier config.main
        adapter.occurrence.loweredFunction.function := by
    show EntryAdapter.adaptProgram executable.assembled.program RocqExport.wrapperIdentifier
        RocqExport.resultIdentifier adapter.occurrence.identifier
        adapter.occurrence.loweredFunction.function = _
    rw [adapter.occurrence.identifier_eq_main]
  rw [adapted_eq, RocqExport.exported?, assembled?_eq, Option.bind_some, mainLookup_eq] <;> rfl

/-- The imported initializers of the sections of `recording` are `importedInitializers`. -/
theorem importedInitializers?_eq :
    RocqExport.importedInitializers? recording = some importedInitializers := by
  rw [RocqExport.importedInitializers?, sections_eq]
  decide +kernel

/--
The program `lake exe certify --compcert` exports for this module is the
adapted program of `main_terminates_seven`.
-/
theorem program?_eq : RocqExport.program? recording = some adaptedProgram.input := by
  rw [RocqExport.program?, importedInitializers?_eq, Option.bind_some]
  exact exported?_eq

/-- The Rocq backend-certificate file of `RocqExport.program?` of `recording`. -/
def rocqFile? : Option String :=
  (RocqExport.program? recording).map RocqEncoding.renderBackendCertificateFile

/-- `rocqFile?` is the Rocq backend-certificate file of `adaptedProgram.input`. -/
theorem rocqFile?_eq :
    rocqFile? = some (RocqEncoding.renderBackendCertificateFile adaptedProgram.input) := by
  rw [rocqFile?, program?_eq]
  rfl

/-- The C file `output`, from the evaluation of `recording`. -/
def cFile? : Option String :=
  match evaluate config recording with
  | .ok evaluation => some (evaluation.output recording)
  | .error _ => none

/-- `cFile?` is `output`, the C file the certificates of `ExitSeven` are about. -/
theorem cFile?_eq : cFile? = some output := by
  rw [cFile?, evaluation_eq]
  rfl

end LeanCodegen.EndToEnd.ExitSeven
