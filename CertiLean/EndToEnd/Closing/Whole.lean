/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Words

import all CertiLean.EndToEnd.Config

/-!
# The programs of several certificates in one program

The claims of a certificate are about the program of its input (`Closing.Input.whole`). This is the
C file of the input, or the C file together with `lean_uint64_to_nat` of `lean.h` when a natural
literal of the function calls it (`Closing.Input.withWords`). A module has functions of both kinds,
and a program that serves both has to contain both programs.

* `Clight.ProgramInput.ContainsUpToLocals.merge`: a program that contains two files contains their
  merge.
* `Closing.Input.exists_program_beside`: **checked C files and other files are in one program**, up
  to the names of the local variables of the checked files. The other files keep their names.
* `Closing.Input.exists_program_whole`: **the programs of certificates of both kinds are in one
  program** with one code map.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight.ProgramInput

open CertiLean.EndToEnd (IsRuntime)

/-- **A program that contains two files contains their merge**, up to the names of local variables,
when the files have the same definition at every name of both. -/
theorem ContainsUpToLocals.merge {program first second : ProgramInput} (agree : first.Agree second)
    (same : ∀ ⦃name left right⦄, (name, left) ∈ first.definitions →
      (name, right) ∈ second.definitions → left = right)
    (nodup : (second.definitions.map Prod.fst).Nodup)
    (left : program.ContainsUpToLocals first) (right : program.ContainsUpToLocals second) :
    program.ContainsUpToLocals (first.merge second) := by
  obtain ⟨one, fixesOne, inFirst⟩ := left
  obtain ⟨two, fixesTwo, inSecond⟩ := right
  -- The functions of the second file have its local names, all others those of the first.
  let names (name : Ident) : Renaming :=
    if name ∈ second.definitions.map Prod.fst then two name else one name
  have side : ∀ entry ∈ (first.merge second).definitions,
      (entry ∈ second.definitions ∧ names entry.1 = two entry.1) ∨
        (entry ∈ first.definitions ∧ names entry.1 = one entry.1) := by
    rintro ⟨name, definition⟩ member
    by_cases listed : name ∈ second.definitions.map Prod.fst
    · refine .inl ⟨?_, ite_eq_left listed⟩
      rcases mem_of_mem_merge agree nodup member with inFile | inFile
      · obtain ⟨⟨_, other⟩, inOther, rfl⟩ := List.mem_map.mp listed
        exact same inFile inOther ▸ inOther
      · exact inFile
    · refine .inr ⟨?_, ite_eq_right listed⟩
      exact (mem_of_mem_merge agree nodup member).resolve_right fun inFile =>
        listed (List.mem_map_of_mem inFile)
  have moved {renamings : Ident → Renaming} {entry : Ident × GlobDef}
      (present : entry ∈ (program.renameLocals renamings).definitions)
      (chosen : names entry.1 = renamings entry.1) :
      entry ∈ (program.renameLocals names).definitions := by
    obtain ⟨⟨name, definition⟩, member, rfl⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨_, member, congrArg (fun names => (name, definition.renameLocals names))
      chosen⟩
  have sameNames (renamings : Ident → Renaming) :
      (program.renameLocals renamings).definitions.map Prod.fst =
        program.definitions.map Prod.fst := by
    rw [ProgramInput.renameLocals, List.map_map]
    rfl
  refine ⟨names, fun name => ?_, ?_⟩
  · show (if _ then two name else one name).Fixes program
    split
    · exact fixesTwo name
    · exact fixesOne name
  refine {
    definitions := fun entry member => ?_
    nodup := ?_
    compositeTypes := inFirst.compositeTypes.trans (merge_compositeTypes agree.compositeTypes).symm
    main := inFirst.main
    runtime := fun entry member runtime => ?_ }
  · rcases side entry member with ⟨member, chosen⟩ | ⟨member, chosen⟩
    · obtain ⟨other, present, links⟩ := inSecond.definitions entry member
      exact ⟨other, moved present chosen, links⟩
    · obtain ⟨other, present, links⟩ := inFirst.definitions entry member
      exact ⟨other, moved present chosen, links⟩
  · rw [sameNames, ← sameNames one]
    exact inFirst.nodup
  · rcases side entry member with ⟨member, chosen⟩ | ⟨member, chosen⟩
    · exact moved (inSecond.runtime entry member runtime) chosen
    · exact moved (inFirst.runtime entry member runtime) chosen

end CertiLean.CompCert.V318.Clight.ProgramInput

namespace CertiLean.EndToEnd.Closing

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The two entries are functions, so they have no initializer. -/
theorem wordUnit_ready (file : Clight.ProgramInput) : Global.InitialMemoryReady (wordUnit file) :=
  Global.definitionsInitializersReady_of_functions _ _
    (List.forall_mem_cons.mpr ⟨⟨_, rfl⟩, List.forall_mem_singleton.mpr ⟨_, rfl⟩⟩)

/-- No header and no helper of CompCert has the name of `lean_uint64_to_nat`, the entry with a
body. -/
private theorem wordEntries_own :
    (wordEntries.all fun entry => !entry.2.isKept || !sharedName entry.1) = true := by
  decide +kernel

namespace Input

/-- What a C file that passes the check has at the name of one of the entries is this entry. -/
theorem eq_wordEntry {input : Input} (inline : input.inlineClosure = true)
    (checked : wordsCheck input.evaluation = true) {name : Clight.Ident}
    {left right : Clight.GlobDef} (inFile : (name, left) ∈ input.file.definitions)
    (inUnit : (name, right) ∈ wordEntries) : left = right := by
  rcases kept_wordEntries _ inUnit with body | runtime
  · rcases input.shared_or_own inline inFile with ⟨shared, -⟩ | own
    · have unshared := List.all_eq_true.mp wordEntries_own _ inUnit
      rw [body, shared] at unshared
      cases unshared
    · simpa using List.all_eq_true.mp (List.all_eq_true.mp checked _ own) _ inUnit
  · exact (agree_wordUnit inline checked).runtime inFile inUnit (.inr runtime)

/-- All C files with the inline-closure header have the same composite types and the same `main`, so
the entries are the same C file beside each of them. -/
theorem wordUnit_eq {first second : Input} (left : first.inlineClosure = true)
    (right : second.inlineClosure = true) : wordUnit first.file = wordUnit second.file := by
  rw [first.file_eq left, second.file_eq right]
  rfl

/-- **Checked C files and other files are in one program up to the names of local variables**: files
with the inline-closure header, each with other local names for its functions (`LocalNames`), that
agree pairwise with these names (`agreeUpToLocals`), and files `others` that keep their names, agree
with all of them, and have distinct names and ready initializers. The program contains each file up
to local names, has an initial memory and has one code map with the pointers of all checked
files. -/
theorem exists_program_beside (inputs : List (Input × LocalNames))
    (others : List Clight.ProgramInput) (nonempty : inputs ≠ [])
    (inline : ∀ input ∈ inputs, input.1.inlineClosure = true)
    (onlyLocals : ∀ input ∈ inputs, ∀ other ∈ inputs, input.2.check other.1 = true)
    (agree : inputs.Pairwise fun first second => agreeUpToLocals first second = true)
    (nodup : ∀ other ∈ others, (other.definitions.map Prod.fst).Nodup)
    (ready : ∀ other ∈ others, Global.InitialMemoryReady other)
    (apart : others.Pairwise Clight.ProgramInput.Agree)
    (fixes : ∀ input ∈ inputs, ∀ other ∈ others, ∀ name, (input.2.renamings name).Fixes other)
    (beside : ∀ input ∈ inputs, ∀ other ∈ others,
      (input.1.file.renameLocals input.2.renamings).Agree other) :
    ∃ program : CheckedProgram,
      (∀ input ∈ inputs, program.input.ContainsUpToLocals input.1.file) ∧
        (∀ other ∈ others, program.input.ContainsUpToLocals other) ∧
          (∃ memory, Global.initialMemory program.input = some memory) ∧
            ∃ codes, ∀ input ∈ inputs,
              CodePointers program (input.1.resolved.context input.1.runtime) codes := by
  -- The other files with the renaming that changes nothing.
  let files := (inputs.map fun input => (input.1.file, input.2.renamings)) ++
    others.map fun other => (other, fun _ => .refl)
  have each {holds : Clight.ProgramInput × (Clight.Ident → Clight.Renaming) → Prop}
      (first : ∀ input ∈ inputs, holds (input.1.file, input.2.renamings))
      (second : ∀ other ∈ others, holds (other, fun _ => .refl)) : ∀ file ∈ files, holds file :=
    List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr first, List.forall_mem_map.mpr second⟩
  obtain ⟨program, contains, starts⟩ := Clight.ProgramInput.exists_program_upToLocals files
    (by simp [files, nonempty])
    (each (fun input _ => input.1.file_names_nodup) nodup)
    (each (fun input member => input.1.file_initialMemoryReady (inline input member)) ready)
    (each (fun input member => each (fun other inInputs =>
          LocalNames.fixes (onlyLocals input member other inInputs) (inline other inInputs))
        (fixes input member))
      fun _ _ _ _ _ => .refl _)
    (each (fun input member => LocalNames.fixesBuiltin (onlyLocals input member input member))
      fun _ _ _ => rfl)
    (each (fun input member _ _ => LocalNames.runtime_eq (onlyLocals input member input member))
      fun _ _ entry _ _ => entry.2.renameLocals_refl)
    (List.pairwise_append.mpr
      ⟨List.pairwise_map.mpr (agree.imp_of_mem fun {first second} left right checked =>
        agree_renameLocals (inline _ left) (inline _ right)
          (LocalNames.renamings_shared (onlyLocals first left first left))
          (LocalNames.renamings_shared (onlyLocals second right second right))
          fun entry inFirst other inSecond => List.all_eq_true.mp (List.all_eq_true.mp
            (Bool.and_eq_true_iff.mp checked).1 entry inFirst) other inSecond),
        List.pairwise_map.mpr (apart.imp fun agree => by
          simpa only [Clight.ProgramInput.renameLocals_refl] using agree),
        List.forall_mem_map.mpr fun input member => List.forall_mem_map.mpr fun other inOthers => by
          simpa only [Clight.ProgramInput.renameLocals_refl] using
            beside input member other inOthers⟩)
  obtain ⟨contains, containsOthers⟩ := List.forall_mem_append.mp contains
  have contains := List.forall_mem_map.mp contains
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  obtain ⟨_, -, whole⟩ := contains input member
  obtain ⟨checked, rfl, codes, named⟩ :=
    input.1.exists_checkedProgram (program := program) (inline input member) whole.compositeTypes
      (inputs.map fun input => input.1.resolved.context input.1.runtime)
      (List.pairwise_map.mpr (agree.imp fun checked =>
        sameNames_of_check (Bool.and_eq_true_iff.mp checked).2))
  exact ⟨checked, contains, fun _ member => containsOthers _ (List.mem_map_of_mem member), starts,
    codes, List.forall_mem_map.mp named⟩

/-- Whether other local names leave the two entries alone: no row is for one of them, and no pair
has first the name of one. -/
noncomputable def LocalNames.wordsCheck (names : LocalNames) : Bool :=
  names.rows.all fun row => wordEntries.all fun entry =>
    !decide (row.1 = entry.1) && row.2.all fun pair => !decide (pair.1 = entry.1)

/-- **The programs of certificates are in one program, up to the names of local variables**: the
files of `exists_program_upToLocals`, where the program of each input (`Input.whole`) is its C file,
or this file with the two entries when its literals call `lean_uint64_to_nat` (`Input.withWords`). A
certificate has its claims in every program that contains its program, so one program serves
certificates of both kinds. Each file has nothing else at the names of the entries (`wordsCheck`),
and its other local names leave the entries alone (`LocalNames.wordsCheck`). The kernel evaluates
the conditions. -/
theorem exists_program_whole (inputs : List (Input × LocalNames)) (nonempty : inputs ≠ [])
    (inline : ∀ input ∈ inputs, input.1.inlineClosure = true)
    (onlyLocals : ∀ input ∈ inputs, ∀ other ∈ inputs, input.2.check other.1 = true)
    (agree : inputs.Pairwise fun first second => agreeUpToLocals first second = true)
    (checked : ∀ input ∈ inputs, wordsCheck input.1.evaluation = true)
    (kept : ∀ input ∈ inputs, input.2.wordsCheck = true)
    (wholes : ∀ input ∈ inputs, input.1.whole = input.1.file ∨
      input.1.whole = input.1.file.merge (wordUnit input.1.file)) :
    ∃ program : CheckedProgram,
      (∀ input ∈ inputs, program.input.ContainsUpToLocals input.1.whole) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, ∀ input ∈ inputs,
            CodePointers program (input.1.resolved.context input.1.runtime) codes := by
  obtain ⟨some, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have apart {input : Input × LocalNames} (member : input ∈ inputs)
      {entry : Clight.Ident × Clight.GlobDef} (word : entry ∈ wordEntries) :
      ∀ row ∈ input.2.rows, row.1 ≠ entry.1 ∧ ∀ pair ∈ row.2, pair.1 ≠ entry.1 := by
    intro row inRows
    simpa using List.all_eq_true.mp (List.all_eq_true.mp (kept input member) row inRows) entry word
  -- The entries keep their local names, so each file still has them or nothing at their names.
  have beside : ∀ input ∈ inputs,
      (input.1.file.renameLocals input.2.renamings).Agree (wordUnit some.1.file) := by
    intro input inInputs
    rw [← wordUnit_eq (inline input inInputs) (inline some member)]
    have same : ∀ ⦃name left right⦄,
        (name, left) ∈ (input.1.file.renameLocals input.2.renamings).definitions →
          (name, right) ∈ wordEntries → left = right := by
      intro name _ right renamed word
      obtain ⟨⟨_, definition⟩, inFile, equal⟩ := List.mem_map.mp renamed
      cases equal
      rw [LocalNames.renamings_eq_refl fun row inRows => (apart inInputs word row inRows).1,
        Clight.GlobDef.renameLocals_refl]
      exact eq_wordEntry (inline input inInputs) (checked input inInputs) inFile word
    exact ⟨fun _ _ _ left right => .inl (same left right ▸ .same _),
      fun _ _ _ left right _ => same left right, rfl, rfl⟩
  obtain ⟨program, contains, words, starts, codes⟩ :=
    exists_program_beside inputs [wordUnit some.1.file] nonempty inline onlyLocals agree
      (List.forall_mem_singleton.mpr (wordUnit_nodup _))
      (List.forall_mem_singleton.mpr (wordUnit_ready _)) (List.pairwise_singleton _ _)
      (fun input member => List.forall_mem_singleton.mpr fun name entry word =>
        LocalNames.renamings_to (fun row inRows => (apart member word row inRows).2) name)
      (fun input inInputs => List.forall_mem_singleton.mpr (beside input inInputs))
  refine ⟨program, fun input inInputs => ?_, starts, codes⟩
  rcases wholes input inInputs with alone | merged
  · rw [alone]
    exact contains input inInputs
  · rw [merged]
    refine .merge (agree_wordUnit (inline input inInputs) (checked input inInputs))
      (fun _ _ _ => eq_wordEntry (inline input inInputs) (checked input inInputs))
      (wordUnit_nodup _) (contains input inInputs) ?_
    rw [wordUnit_eq (inline input inInputs) (inline some member)]
    exact words _ List.mem_cons_self

end Input

end CertiLean.EndToEnd.Closing
