/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Union
public import CertiLean.Simulation.Concrete.WordProgram

import all CertiLean.EndToEnd.Config

/-!
# A C file together with `lean_uint64_to_nat`

Lean writes a natural literal `n` with `2 ^ 32 ≤ n < 2 ^ 64` as the call
`lean_uint64_to_nat(n##ULL)`. This is a `static inline` function of `lean.h`, so every C file that
includes the header has it. The lowered file has its body only when the file also declares the
function (`ToClight.headerBodies`), which Lean does not do for a literal. `Input.withWords` puts an
input into the program of its C file and this function, and a claim about a body with such a literal
is about this program.

* `wordEntries`: the body of `lean_uint64_to_nat`, and the declaration of `lean_big_uint64_to_nat`,
  which it calls for a number from `2 ^ 63` on.
* `wordsCheck`: a C file has nothing else at these two names. The kernel evaluates it once for an
  evaluation.
* `Input.withWords`: the input in the merge of its C file with these entries.
* `Input.DefinesWords`: the program of an input has the entries. Then every program that contains it
  has them (`Input.DefinesWords.within`), and it is a program in which the literals run
  (`Input.DefinesWords.boundary`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The part of `lean.h` that a natural literal of 64 bits needs: the declaration of
`lean_big_uint64_to_nat` and the body of `lean_uint64_to_nat`. -/
def wordEntries : List (Clight.Ident × Clight.GlobDef) :=
  [WordBoundary.bigEntry LP64ClightContext.context,
    WordBoundary.wrapperEntry LP64ClightContext.context]

/-- Every program that contains a program with these entries has them. -/
theorem kept_wordEntries : ∀ entry ∈ wordEntries, Kept entry :=
  List.forall_mem_cons.mpr ⟨by kept_definition, List.forall_mem_singleton.mpr (by kept_definition)⟩

/-- The two entries as a C file with the composite types and the `main` of `file`. -/
def wordUnit (file : Clight.ProgramInput) : Clight.ProgramInput :=
  { file with definitions := wordEntries, publicNames := [] }

/-- The two names are distinct. -/
theorem wordUnit_nodup (file : Clight.ProgramInput) :
    ((wordUnit file).definitions.map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨fun member => absurd
    (LP64ClightContext.sourceIdentifier_injective (List.mem_singleton.mp member)) (by decide),
    List.pairwise_singleton _ _⟩

/-- Whether the definitions that the evaluation `evaluation` gives its C file have at the two names
of `wordEntries` these entries or nothing. -/
noncomputable def wordsCheck (evaluation : Evaluation) : Bool :=
  (evaluation.lowered.stringGlobals ++ evaluation.lowered.definitions).all fun entry =>
    wordEntries.all fun other =>
      !(entry.1.number == other.1.number) || decide (entry.2 = other.2)

/-- Only a definition at one of the two reserved numbers needs a body comparison.
The parallel list provides the previously checked literal form of each identifier. -/
noncomputable def wordNumbers (numbers : List Nat)
    (entries : List (Clight.Ident × Clight.GlobDef)) : Bool :=
  (numbers.zip entries).all fun (n, e) =>
    wordEntries.all fun other => !(n == other.1.number) || decide (e.2 = other.2)

/-- Projecting the names from the same entries prevents truncation or reordering. -/
private theorem wordNumbers_eq (entries : List (Clight.Ident × Clight.GlobDef)) :
    wordNumbers ((entries.map Prod.fst).map Clight.Positive.number) entries =
      (entries.all fun entry => wordEntries.all fun other =>
        !(entry.1.number == other.1.number) || decide (entry.2 = other.2)) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    unfold wordNumbers at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih]

/-- Use the same proved identifier numbers as the global collision check.
A hit still requires equality of the entire global definition. -/
theorem wordsCheck_of_numbers (e : Evaluation) (strings definitions : List Nat)
    (stringNames : (e.lowered.stringGlobals.map Prod.fst).map Clight.Positive.number = strings)
    (names : (e.lowered.definitions.map Prod.fst).map Clight.Positive.number = definitions)
    (checked : wordNumbers strings e.lowered.stringGlobals &&
      wordNumbers definitions e.lowered.definitions) :
    wordsCheck e = true := by
  subst strings definitions
  rw [wordNumbers_eq, wordNumbers_eq] at checked
  rwa [wordsCheck, List.all_append]

/-- The helpers of CompCert and the inline-closure header have no such name. -/
private theorem prelude_lacks_words :
    ((lp64Helpers ++ lp64InlineClosureHeader.definitions).all fun entry =>
      wordEntries.all fun other => !(entry.1.number == other.1.number)) = true := by
  decide +kernel

namespace Input

variable {input : Input}

/-- A C file that passes the check agrees with the entries. -/
theorem agree_wordUnit (inline : input.inlineClosure = true)
    (checked : wordsCheck input.evaluation = true) : input.file.Agree (wordUnit input.file) := by
  have same : ∀ ⦃name left right⦄, (name, left) ∈ input.file.definitions →
      (name, right) ∈ wordEntries → left = right := by
    intro name left right inFile inUnit
    rw [input.file_eq inline] at inFile
    have own (member : (name, left) ∈ input.ownDefinitions) : left = right := by
      simpa using List.all_eq_true.mp (List.all_eq_true.mp checked _ member) _ inUnit
    have absent (member : (name, left) ∈ lp64Helpers ++ lp64InlineClosureHeader.definitions) :
        left = right := by
      simpa using List.all_eq_true.mp (List.all_eq_true.mp prelude_lacks_words _ member) _ inUnit
    rcases List.mem_append.mp inFile with inPrelude | lowered
    · rcases List.mem_append.mp inPrelude with inHelpers | header
      · rcases List.mem_append.mp inHelpers with helper | string
        · exact absent (List.mem_append_left _ helper)
        · exact own (List.mem_append_left _ string)
      · exact absent (List.mem_append_right _ header)
    · exact own (List.mem_append_right _
        ((Program.withoutRepeatedDeclarations_sublist _ _).subset lowered))
  exact ⟨fun _ _ _ left right => .inl (same left right ▸ .same _),
    fun _ _ _ left right _ => same left right, rfl, rfl⟩

/-- **The input in the program of its C file and `lean_uint64_to_nat`** of `lean.h`
(`wordEntries`). -/
noncomputable def withWords (input : Input) (inline : input.inlineClosure = true)
    (checked : wordsCheck input.evaluation = true) : Input :=
  have agree := agree_wordUnit inline checked
  { input with
    whole := input.file.merge (wordUnit input.file)
    contains := Clight.ProgramInput.merge_contains_left agree input.file_names_nodup
      (wordUnit_nodup _)
    starts := by
      have left := Clight.ProgramInput.merge_contains_left agree input.file_names_nodup
        (wordUnit_nodup _)
      have right := Clight.ProgramInput.merge_contains_right agree input.file_names_nodup
        (wordUnit_nodup _)
      refine Global.initialMemory_exists _ (.of_files left.nodup fun entry member => ?_)
      rcases Clight.ProgramInput.mem_of_mem_merge agree (wordUnit_nodup _) member with own | word
      · exact ⟨_, input.file_initialMemoryReady inline, own, fun _ inFile =>
          left.name_mem (List.mem_map_of_mem inFile)⟩
      · refine ⟨_, Global.definitionsInitializersReady_of_functions _ _ ?_, word, fun _ inUnit =>
          right.name_mem (List.mem_map_of_mem inUnit)⟩
        exact List.forall_mem_cons.mpr ⟨⟨_, rfl⟩, List.forall_mem_singleton.mpr ⟨_, rfl⟩⟩ }

/-- The program of the input has the body of `lean_uint64_to_nat` and the declaration of
`lean_big_uint64_to_nat`. -/
def DefinesWords (input : Input) : Prop :=
  ∀ entry ∈ wordEntries, entry ∈ input.whole.definitions

/-- The program of `Input.withWords` has them. -/
theorem definesWords_withWords (input : Input) (inline : input.inlineClosure = true)
    (checked : wordsCheck input.evaluation = true) :
    (input.withWords inline checked).DefinesWords := fun entry member =>
  (Clight.ProgramInput.merge_contains_right (agree_wordUnit inline checked) input.file_names_nodup
    (wordUnit_nodup _)).mem member (kept_wordEntries entry member)

namespace DefinesWords

/-- Every program that contains the program of the input has them. -/
theorem within (words : input.DefinesWords) {whole : Clight.ProgramInput}
    (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) :
    (input.within whole contains starts).DefinesWords := fun entry member =>
  contains.mem (words entry member) (kept_wordEntries entry member)

/-- **A natural literal of 64 bits runs in the program of the input**: the program has the function
that the literal calls, at distinct names. -/
noncomputable def boundary (words : input.DefinesWords) : WordProgramBoundary input.program where
  moduleName := _
  declarationNames := _
  output := _
  resolved := _
  runtimeBoundary := _
  runtimeHeader := _
  main := _
  certified := input.programCertificate
  checkedInput := rfl
  literalHeader := Classical.choice input.headerCertificates.2
  wrapperMember := words _ (List.mem_cons_of_mem _ List.mem_cons_self)
  allocatorMember := words _ List.mem_cons_self

end DefinesWords

end Input

end CertiLean.EndToEnd.Closing
