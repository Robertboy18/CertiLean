/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CodePointers
public import CertiLean.EndToEnd.EntryCheck

/-!
# Several C files in one program

The claims in every program that contains a C file, and over all worlds of certified functions of its
files, are about programs with several files. This module shows that there are such programs.

* `Clight.ProgramInput.Agree first second`: at every name that two C files have, one definition
  resolves the other (`Clight.GlobDef.LinksTo`): they are the same, one file defines the function or
  the constant that the other declares, or both initialize one module. The composite types, the
  `main` and the entries of the runtime functions are the same.
* `Clight.ProgramInput.exists_program`: **C files that agree pairwise are in one program** that
  contains each of them and has an initial memory. It holds for any files whose names are distinct
  and whose initializers are ready.
* `exists_codePointers`: a program has one code map for the function tables of several files that give
  every function the same C name.
* `Closing.Input.exists_program`: **checked C files are in one program with one code map** when they
  agree (`Closing.Input.agreeCheck`, a Boolean that the kernel evaluates). The definitions of the
  header are the same in all of them, and are not compared.
* `Clight.ProgramInput.exists_program_upToLocals`, `Closing.Input.exists_program_upToLocals`: **C files
  that agree when their functions get other local names are in one program**, which contains each of
  them up to the names of local variables (`Clight.ProgramInput.ContainsUpToLocals`).
  `Closing.Input.LocalNames.toward` computes such names from the two files, and the kernel checks
  them.

The program is the merge of the files (`Clight.ProgramInput.merge`), with one definition at each
name. The C files of Lean have a few names that C keeps private to a file (`static`), and Lean gives
a private function or constant of each module another name. The variable `_G_initialized` of a
module, which only the initializers of the module read, is the exception: a program here has one of
them.

Two files that both define a function agree there only when they have the same definition of it, also
in the names of the local variables. Lean numbers these over all functions of a C file (`emitFns` in
`src/lean/Lean/Compiler/LCNF/EmitC.lean` of Lean 4.37.0), so the files of two certificates that
share a function disagree when other variables stand before it in one of them. No program contains
both files as they are then, but one can contain both up to these names.
-/

@[expose] public section

namespace CertiLean.CompCert.V318

open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC.Program (isModuleInitializer)
open CertiLean.EndToEnd (IsRuntime mem_of_lookup)

namespace Clight

open CertiLean.Source.Claim (typeBeq eq_of_typeBeq)

/-- The link of a definition with itself keeps it, if the two link. -/
theorem GlobDef.link?_self_getD (definition : GlobDef) :
    (definition.link? definition).getD definition = definition := by
  match definition with
  | .function (.internal _) => rfl
  | .function (.external _ _ _ _) =>
      simp only [link?, Fundef.link?]
      split <;> rfl
  | .variable ⟨info, initializers, readonly, volatile⟩ =>
      have kept : (linkInitializers? initializers initializers).getD initializers = initializers := by
        unfold linkInitializers?
        split <;> first | rfl | (split <;> rfl)
      simp only [link?, GlobVar.link?]
      split
      · cases linked : linkInitializers? initializers initializers with
        | none => rfl
        | some initializers' =>
          rw [linked, Option.getD_some] at kept
          subst kept
          rfl
      · rfl

/-- **Where one of two definitions resolves the other (`GlobDef.LinksTo`), their link resolves
both**, and it is one of them. -/
theorem GlobDef.LinksTo.link {own : Function → Bool} {first second : GlobDef}
    (links : first.LinksTo own second ∨ second.LinksTo own first) :
    first.LinksTo own ((first.link? second).getD first) ∧
      second.LinksTo own ((first.link? second).getD first) ∧
        ((first.link? second).getD first = first ∨ (first.link? second).getD first = second) := by
  rcases links with links | links
  · cases links with
    | same =>
      rw [link?_self_getD]
      exact ⟨.same first, .same first, .inl rfl⟩
    | function declares =>
      rw [link?_of_isExternalDeclaration declares.isExternalDeclaration]
      exact ⟨.function declares, .same _, .inr rfl⟩
    | own is kept type => exact ⟨.same _, .own kept is type.symm, .inl rfl⟩
    | @«variable» declaration definition declared info readonly volatile =>
      have linked : ((GlobDef.variable declaration).link? (.variable definition)).getD
          (.variable declaration) = .variable definition := by
        obtain ⟨info', initializers, readonly', volatile'⟩ := declaration
        obtain rfl : initializers = [] := declared
        obtain rfl : _ = info' := info
        obtain rfl : _ = readonly' := readonly
        obtain rfl : _ = volatile' := volatile
        simp [link?, GlobVar.link?, linkInitializers?]
      rw [linked]
      exact ⟨.variable declared info readonly volatile, .same _, .inr rfl⟩
  · cases links with
    | same =>
      rw [link?_self_getD]
      exact ⟨.same _, .same _, .inl rfl⟩
    | function declares =>
      rw [link?_getD_of_isInternal rfl]
      exact ⟨.same _, .function declares, .inl rfl⟩
    | own is kept type => exact ⟨.same _, .own is kept type, .inl rfl⟩
    | «variable» declared info readonly volatile =>
      rw [link?_getD_of_keepCheck (by simp [keepCheck, declared])]
      exact ⟨.same _, .variable declared info readonly volatile, .inl rfl⟩

/-- Whether `definition` resolves the different definition `declaration` (`GlobDef.LinksTo`), with
the types compared by `typeBeq`. -/
def GlobDef.linksCheck (own : Function → Bool) (declaration definition : GlobDef) : Bool :=
  match declaration, definition with
  | .function (.external (.external _ _) arguments result convention),
      .function (.internal target) =>
      arguments.isEqv (target.parameters.map Prod.snd) typeBeq &&
        typeBeq result target.returnType && decide (convention = target.callingConvention)
  | .function (.internal target), .function (.internal other) =>
      own target && own other &&
        ((other.parameters.map Prod.snd).isEqv (target.parameters.map Prod.snd) typeBeq &&
          typeBeq other.returnType target.returnType &&
            decide (other.callingConvention = target.callingConvention))
  | .variable declared, .variable resolved =>
      declared.initializers.isEmpty && typeBeq resolved.info declared.info &&
        resolved.readonly == declared.readonly && resolved.volatile == declared.volatile
  | _, _ => false

/-- A definition that passes `linksCheck` resolves the declaration. -/
theorem GlobDef.linksTo_of_linksCheck {own : Function → Bool} {declaration definition : GlobDef}
    (checked : declaration.linksCheck own definition = true) :
    declaration.LinksTo own definition := by
  unfold linksCheck at checked
  split at checked
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    exact .function ⟨List.eq_of_isEqv eq_of_typeBeq checked.1.1, eq_of_typeBeq checked.1.2,
      checked.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨is, kept⟩, ⟨parameters, result⟩, convention⟩ := checked
    refine .own is kept ?_
    rw [ClightSemantics.functionType, ClightSemantics.functionType,
      List.eq_of_isEqv eq_of_typeBeq parameters, eq_of_typeBeq result, convention]
  · simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
    exact .variable checked.1.1.1 (eq_of_typeBeq checked.1.1.2) checked.1.2 checked.2
  · cases checked

end Clight

namespace Clight.ProgramInput

/-- **Two C files agree**: at a name that both have, one of the two definitions resolves the other
(`GlobDef.LinksTo`), and they are the same if one of them is the entry of a runtime function. The
files have the same composite types and the same `main`. -/
structure Agree (first second : ProgramInput) : Prop where
  definitions : ∀ ⦃name left right⦄, (name, left) ∈ first.definitions →
    (name, right) ∈ second.definitions →
      left.LinksTo isModuleInitializer right ∨ right.LinksTo isModuleInitializer left
  runtime : ∀ ⦃name left right⦄, (name, left) ∈ first.definitions →
    (name, right) ∈ second.definitions → IsRuntime (name, left) ∨ IsRuntime (name, right) →
      left = right
  compositeTypes : second.compositeTypes = first.compositeTypes
  main : second.main = first.main

/-- The definition map of a program with distinct names has each definition of the program. -/
theorem definitionMap_of_mem {program : ProgramInput}
    (nodup : (program.definitions.map Prod.fst).Nodup) {name : Ident} {definition : GlobDef}
    (member : (name, definition) ∈ program.definitions) :
    definitionMap program.definitions name = some definition := by
  cases found : definitionMap program.definitions name with
  | none =>
    exact absurd (List.mem_map_of_mem (f := Prod.fst) member) (definitionMap_eq_none_iff.mp found)
  | some other =>
    rw [definitionMap_eq_lookup nodup] at found
    rw [(Contains.refl nodup).toLinksInto.eq_of_mem (mem_of_lookup found) member]

/-- What the merge has at a name of the first of two programs that agree: a definition of one of the
two that resolves the one of the first program, and the same one for a runtime function. -/
theorem linkEntry_resolves {first second : ProgramInput} (agree : first.Agree second)
    (nodup : (second.definitions.map Prod.fst).Nodup) {name : Ident} {definition : GlobDef}
    (member : (name, definition) ∈ first.definitions) :
    definition.LinksTo isModuleInitializer (linkEntry second.definitions (name, definition)).2 ∧
      (linkEntry second.definitions (name, definition) ∈ first.definitions ∨
        linkEntry second.definitions (name, definition) ∈ second.definitions) ∧
      (IsRuntime (name, definition) →
        linkEntry second.definitions (name, definition) = (name, definition)) := by
  unfold linkEntry
  cases found : definitionMap second.definitions name with
  | none => exact ⟨.same definition, .inl member, fun _ => rfl⟩
  | some other =>
    rw [definitionMap_eq_lookup nodup] at found
    have inSecond := mem_of_lookup found
    obtain ⟨links, -, same⟩ := GlobDef.LinksTo.link (agree.definitions member inSecond)
    refine ⟨links, same.imp (fun same => ?_) (fun same => ?_), fun runtime => ?_⟩
    · show (name, (definition.link? other).getD definition) ∈ first.definitions
      rwa [same]
    · show (name, (definition.link? other).getD definition) ∈ second.definitions
      rwa [same]
    · show (name, (definition.link? other).getD definition) = (name, definition)
      rw [← agree.runtime member inSecond (.inl runtime), GlobDef.link?_self_getD]

/-- Programs that agree have the composite types of the first in their merge. -/
theorem merge_compositeTypes {first second : ProgramInput}
    (same : second.compositeTypes = first.compositeTypes) :
    (first.merge second).compositeTypes = first.compositeTypes := by
  have others : first.compositeTypes.filter (fun composite =>
      composite.name ∉ first.compositeTypes.map CompositeDefinition.name) = [] :=
    List.filter_eq_nil_iff.mpr fun composite member => by
      simpa using ⟨composite, member, rfl⟩
  rw [merge, same, others, List.append_nil]

/-- **The merge of two C files that agree contains the first.** -/
theorem merge_contains_left {first second : ProgramInput} (agree : first.Agree second)
    (left : (first.definitions.map Prod.fst).Nodup)
    (right : (second.definitions.map Prod.fst).Nodup) : (first.merge second).Contains first where
  definitions := fun ⟨name, definition⟩ member =>
    ⟨(linkEntry second.definitions (name, definition)).2,
      List.mem_append_left _ (List.mem_map_of_mem member), (linkEntry_resolves agree right member).1⟩
  nodup := merge_names_nodup left right
  compositeTypes := merge_compositeTypes agree.compositeTypes
  main := rfl
  runtime := fun ⟨name, definition⟩ member runtime =>
    List.mem_append_left _ (List.mem_map.mpr
      ⟨(name, definition), member, (linkEntry_resolves agree right member).2.2 runtime⟩)

/-- **The merge of two C files that agree contains the second.** -/
theorem merge_contains_right {first second : ProgramInput} (agree : first.Agree second)
    (left : (first.definitions.map Prod.fst).Nodup)
    (right : (second.definitions.map Prod.fst).Nodup) : (first.merge second).Contains second := by
  have resolved : ∀ ⦃name definition⦄, (name, definition) ∈ second.definitions →
      ∃ other, (name, other) ∈ (first.merge second).definitions ∧
        definition.LinksTo isModuleInitializer other ∧
          (IsRuntime (name, definition) → other = definition) := by
    intro name definition member
    by_cases named : name ∈ first.definitions.map Prod.fst
    · obtain ⟨⟨_, other⟩, inFirst, rfl⟩ := List.mem_map.mp named
      refine ⟨(other.link? definition).getD other,
        List.mem_append_left _ (List.mem_map.mpr ⟨_, inFirst, ?_⟩),
        (GlobDef.LinksTo.link (agree.definitions inFirst member)).2.1, fun runtime => ?_⟩
      · rw [linkEntry, definitionMap_of_mem right member]
        rfl
      · rw [agree.runtime inFirst member (.inr runtime), GlobDef.link?_self_getD]
    · exact ⟨definition, List.mem_append_right _
        (List.mem_filter.mpr ⟨member, decide_eq_true named⟩), .same definition, fun _ => rfl⟩
  exact {
    definitions := fun _ member =>
      have ⟨other, inMerge, links, _⟩ := resolved member
      ⟨other, inMerge, links⟩
    nodup := merge_names_nodup left right
    compositeTypes := (merge_compositeTypes agree.compositeTypes).trans agree.compositeTypes.symm
    main := agree.main.symm
    runtime := fun _ member runtime => by
      have ⟨_, inMerge, _, same⟩ := resolved member
      rw [same runtime] at inMerge
      exact inMerge }

/-- A definition of the merge of two programs that agree is one of the two programs. -/
theorem mem_of_mem_merge {first second : ProgramInput} (agree : first.Agree second)
    (nodup : (second.definitions.map Prod.fst).Nodup) {entry : Ident × GlobDef}
    (member : entry ∈ (first.merge second).definitions) :
    entry ∈ first.definitions ∨ entry ∈ second.definitions := by
  rcases List.mem_append.mp member with linked | inSecond
  · obtain ⟨_, inFirst, rfl⟩ := List.mem_map.mp linked
    exact (linkEntry_resolves agree nodup inFirst).2.1
  · exact .inr (List.mem_filter.mp inSecond).1

/-- **The initializers of a program are ready when each of its definitions comes from a ready file
all of whose names the program has.** -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Global.InitialMemoryReady.of_files
    {program : ProgramInput} (nodup : (program.definitions.map Prod.fst).Nodup)
    (files : ∀ entry ∈ program.definitions, ∃ file : ProgramInput,
      Global.InitialMemoryReady file ∧ entry ∈ file.definitions ∧
        ∀ other ∈ file.definitions, other.1 ∈ program.definitions.map Prod.fst) :
    Global.InitialMemoryReady program := by
  rintro ⟨name, definition⟩ member
  obtain ⟨file, ready, inFile, subset⟩ := files _ member
  have given := ready _ inFile
  cases definition with
  | function => trivial
  | «variable» =>
    refine ⟨given.1, fun identifier offset addressed => ?_⟩
    obtain ⟨block, found⟩ := given.2 identifier offset addressed
    have named := Global.ofDefinitions_findSymbol_some_implies_name_mem file.publicNames
      file.definitions identifier block (by simpa [Global.ofProgram] using found)
    obtain ⟨other, inFile, rfl⟩ := List.mem_map.mp named
    obtain ⟨⟨name, definition⟩, inProgram, same⟩ := List.mem_map.mp (subset _ inFile)
    obtain ⟨target, resolved, -⟩ := Global.ofDefinitions_member_resolution program.publicNames
      program.definitions nodup _ definition inProgram
    rw [show name = other.1 from same] at resolved
    exact ⟨target, by simpa [Global.ofProgram] using resolved⟩

/-- **The initializers of a file are ready when its local names are renamed.** -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Global.InitialMemoryReady.renameLocals
    (renamings : Ident → Renaming) {file : ProgramInput} (ready : Global.InitialMemoryReady file) :
    Global.InitialMemoryReady (file.renameLocals renamings) := by
  intro entry renamed
  obtain ⟨⟨name, definition⟩, member, rfl⟩ := List.mem_map.mp renamed
  have given := ready _ member
  cases definition with
  | function => trivial
  | «variable» =>
    refine ⟨given.1, fun identifier offset addressed => ?_⟩
    obtain ⟨block, found⟩ := given.2 identifier offset addressed
    exact ⟨block, (Global.findSymbol_renameLocals renamings file identifier).trans found⟩

/-- Files that agree pairwise have a program that contains each of them and has only their
definitions. -/
private theorem exists_merge :
    ∀ files : List ProgramInput, files ≠ [] →
      (∀ file ∈ files, (file.definitions.map Prod.fst).Nodup) → files.Pairwise Agree →
        ∃ program : ProgramInput, (∀ file ∈ files, program.Contains file) ∧
          ∀ entry ∈ program.definitions, ∃ file ∈ files, entry ∈ file.definitions
  | [], nonempty, _, _ => absurd rfl nonempty
  | [file], _, nodup, _ =>
    ⟨file, List.forall_mem_singleton.mpr (.refl (nodup _ List.mem_cons_self)),
      fun _ member => ⟨file, List.mem_cons_self, member⟩⟩
  | file :: next :: rest, _, nodup, agree => by
    obtain ⟨apart, agree⟩ := List.pairwise_cons.mp agree
    obtain ⟨program, contains, covered⟩ := exists_merge (next :: rest)
      (List.cons_ne_nil _ _) (fun file member => nodup file (List.mem_cons_of_mem _ member)) agree
    have second := contains next List.mem_cons_self
    have first := apart next List.mem_cons_self
    have together : file.Agree program :=
      { definitions := fun _ _ _ left right =>
          have ⟨other, member, inOther⟩ := covered _ right
          (apart other member).definitions left inOther
        runtime := fun _ _ _ left right =>
          have ⟨other, member, inOther⟩ := covered _ right
          (apart other member).runtime left inOther
        compositeTypes := second.compositeTypes.trans first.compositeTypes
        main := second.main.trans first.main }
    have left := nodup _ List.mem_cons_self
    refine ⟨file.merge program, List.forall_mem_cons.mpr
      ⟨merge_contains_left together left second.nodup, fun other member =>
        (merge_contains_right together left second.nodup).trans (contains other member)⟩,
      fun entry member => ?_⟩
    rcases mem_of_mem_merge together second.nodup member with inFile | inProgram
    · exact ⟨file, List.mem_cons_self, inFile⟩
    · have ⟨other, member, inOther⟩ := covered _ inProgram
      exact ⟨other, List.mem_cons_of_mem _ member, inOther⟩

/-- **C files that agree pairwise are in one program**, which contains each of them and has an
initial memory, when their names are distinct and their initializers ready. -/
theorem exists_program (files : List ProgramInput) (nonempty : files ≠ [])
    (nodup : ∀ file ∈ files, (file.definitions.map Prod.fst).Nodup)
    (ready : ∀ file ∈ files, Global.InitialMemoryReady file) (agree : files.Pairwise Agree) :
    ∃ program : ProgramInput, (∀ file ∈ files, program.Contains file) ∧
      ∃ memory, Global.initialMemory program = some memory := by
  obtain ⟨program, contains, covered⟩ := exists_merge files nonempty nodup agree
  obtain ⟨some, member⟩ := List.exists_mem_of_ne_nil files nonempty
  refine ⟨program, contains, Global.initialMemory_exists program
    (.of_files (contains some member).nodup fun entry member => ?_)⟩
  have ⟨file, inFiles, inFile⟩ := covered entry member
  exact ⟨file, ready file inFiles, inFile, fun other inOther =>
    (contains file inFiles).name_mem (List.mem_map_of_mem inOther)⟩

/-- **C files that agree up to the names of local variables are in one program**, which contains each
of them up to these names (`ProgramInput.ContainsUpToLocals`) and has an initial memory. Each file
comes with a renaming of the local names of each of its functions, and the renamed files agree
pairwise. A renaming leaves alone the names of the definitions of all files, the name `builtin` of the
parameter of a module initializer, and the definitions of runtime functions. The names of a file are
distinct and its initializers ready. -/
theorem exists_program_upToLocals (files : List (ProgramInput × (Ident → Renaming)))
    (nonempty : files ≠ []) (nodup : ∀ file ∈ files, (file.1.definitions.map Prod.fst).Nodup)
    (ready : ∀ file ∈ files, Global.InitialMemoryReady file.1)
    (fixes : ∀ file ∈ files, ∀ other ∈ files, ∀ name, (file.2 name).Fixes other.1)
    (builtin : ∀ file ∈ files, ∀ name, (file.2 name).FixesBuiltin)
    (runtime : ∀ file ∈ files, ∀ entry ∈ file.1.definitions, IsRuntime entry →
      entry.2.renameLocals (file.2 entry.1) = entry.2)
    (agree : files.Pairwise fun first second =>
      (first.1.renameLocals first.2).Agree (second.1.renameLocals second.2)) :
    ∃ program : ProgramInput, (∀ file ∈ files, program.ContainsUpToLocals file.1) ∧
      ∃ memory, Global.initialMemory program = some memory := by
  have names (file : ProgramInput × (Ident → Renaming)) :
      (file.1.renameLocals file.2).definitions.map Prod.fst = file.1.definitions.map Prod.fst := by
    rw [ProgramInput.renameLocals, List.map_map]
    rfl
  obtain ⟨program, contains, covered⟩ :=
    exists_merge (files.map fun file => file.1.renameLocals file.2) (by simpa using nonempty)
      (List.forall_mem_map.mpr fun file member => (names file).symm ▸ nodup file member)
      (List.pairwise_map.mpr agree)
  replace contains : ∀ file ∈ files, program.Contains (file.1.renameLocals file.2) :=
    fun file member => contains _ (List.mem_map_of_mem member)
  -- Every definition of the program has the name of a definition of a file.
  have named : ∀ entry ∈ program.definitions, ∃ file ∈ files, ∃ other ∈ file.1.definitions,
      other.1 = entry.1 := fun entry member => by
    obtain ⟨_, renamed, inFile⟩ := covered entry member
    obtain ⟨file, inFiles, rfl⟩ := List.mem_map.mp renamed
    obtain ⟨other, inOther, rfl⟩ := List.mem_map.mp inFile
    exact ⟨file, inFiles, other, inOther, rfl⟩
  obtain ⟨some, member⟩ := List.exists_mem_of_ne_nil files nonempty
  refine ⟨program, fun file member => (contains file member).of_renameLocals (fun name entry present => ?_)
    (builtin file member) (runtime file member), Global.initialMemory_exists program
      (.of_files (contains some member).nodup fun entry member => ?_)⟩
  · obtain ⟨other, inFiles, given, inOther, same⟩ := named entry present
    rw [← same]
    exact fixes file member other inFiles name given inOther
  · obtain ⟨_, renamed, inFile⟩ := covered entry member
    obtain ⟨file, inFiles, rfl⟩ := List.mem_map.mp renamed
    exact ⟨_, (ready file inFiles).renameLocals file.2, inFile, fun other inOther =>
      (contains file inFiles).name_mem (List.mem_map_of_mem inOther)⟩

end Clight.ProgramInput

end CertiLean.CompCert.V318

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Two function tables give every function that both have the same C name. -/
def SameNames (first second : Direct.Context) : Prop :=
  ∀ ⦃name information other⦄, Direct.requireFunction first name = .ok information →
    Direct.requireFunction second name = .ok other → information.cName = other.cName

/-- **A program has one code map for the function tables of several files** with the same C names. -/
theorem exists_codePointers (program : CheckedProgram) :
    ∀ contexts : List Direct.Context, contexts.Pairwise SameNames →
      ∃ codes, ∀ context ∈ contexts, CodePointers program context codes
  | [], _ => ⟨fun _ => .undefined, nofun⟩
  | context :: rest, same => by
    obtain ⟨apart, same⟩ := List.pairwise_cons.mp same
    obtain ⟨codes, named⟩ := exists_codePointers program rest same
    refine ⟨codePointerMap program context codes,
      List.forall_mem_cons.mpr ⟨codePointers_codePointerMap .., fun later member => ?_⟩⟩
    intro name _ source block found
    have given := named later member source block found
    cases known : Direct.requireFunction context name with
    | error => simpa only [codePointerMap, known] using given
    | ok =>
      simp only [codePointerMap, known, apart later member known source.requireFunctionEmission,
        source.identifierResolution, Option.bind_some, found]

/-- Whether a runtime function may have the name `name`: it is the name of a definition of a header or
of a function of `runtimeSymbols`. -/
noncomputable def runtimeIdentifier (name : Clight.Ident) : Bool :=
  (lp64InlineClosureHeader.definitions.any fun other => decide (other.1 = name)) ||
    (lp64Header.definitions.any fun other => decide (other.1 = name)) ||
      runtimeSymbols.any fun symbol =>
        decide (LP64ClightContext.context.identifier symbol = some name)

/-- An entry of a runtime function has the name of one, or it declares an external function with the
name of one. -/
theorem IsRuntime.identifier_or_external {entry : Clight.Ident × Clight.GlobDef}
    (runtime : IsRuntime entry) :
    runtimeIdentifier entry.1 = true ∨
      ∃ symbol ∈ runtimeSymbols, ∃ signature arguments result convention,
        entry.2 =
          .function (.external (.external symbol signature) arguments result convention) := by
  simp only [runtimeIdentifier, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  rcases runtime with ⟨inlineClosure, member⟩ | ⟨listed, named⟩ | ⟨listed, declared⟩
  · cases inlineClosure
    · exact .inl (.inl (.inr ⟨_, member, rfl⟩))
    · exact .inl (.inl (.inl ⟨_, member, rfl⟩))
  · exact .inl (.inr ⟨_, listed, named⟩)
  · exact .inr ⟨_, listed, _, _, _, _, declared⟩

/-- Whether an entry may be one of a runtime function (`IsRuntime`): a runtime function may have its
name (`runtimeIdentifier`), or it declares an external function with a name of `runtimeSymbols`. -/
noncomputable def runtimeName (entry : Clight.Ident × Clight.GlobDef) : Bool :=
  runtimeIdentifier entry.1 ||
    match entry.2 with
    | .function (.external (.external name _) _ _ _) =>
        runtimeSymbols.any fun symbol => decide (Utf8.bytes symbol = Utf8.bytes name)
    | _ => false

/-- An entry without such a name is none of a runtime function. -/
theorem not_isRuntime {entry : Clight.Ident × Clight.GlobDef} (checked : runtimeName entry = false) :
    ¬ IsRuntime entry := by
  intro runtime
  rw [runtimeName, Bool.or_eq_false_iff] at checked
  rcases runtime.identifier_or_external with named | ⟨symbol, listed, _, _, _, _, declared⟩
  · exact Bool.false_ne_true (checked.1.symm.trans named)
  · have other := checked.2
    rw [declared] at other
    exact List.any_eq_false.mp other symbol listed (decide_eq_true rfl)

/-- Whether every C file with the inline-closure header may have a definition of its own at the name
`name`: it is the name of a helper of CompCert or of a runtime function. -/
noncomputable def sharedName (name : Clight.Ident) : Bool :=
  (lp64Helpers.any fun other => decide (other.1 = name)) || runtimeIdentifier name

namespace Closing.Input

variable (input : Input)

/-- The definitions of the C file of an input besides those of its header and the helpers of
CompCert, with the declarations that the header repeats. -/
def ownDefinitions : List (Clight.Ident × Clight.GlobDef) :=
  input.evaluation.lowered.stringGlobals ++ input.evaluation.lowered.definitions

section ByteComparisons

attribute [local instance high] Utf8.decEq Utf8.Name.bytesDecEq

/-- Whether two C files agree at the entries `entry` and `other`: they have different names, they are
the same, or one resolves the other (`Clight.GlobDef.linksCheck`) and neither has a name of a
runtime function (`runtimeName`). -/
noncomputable def agreeAt (entry other : Clight.Ident × Clight.GlobDef) : Bool :=
  !decide (entry.1 = other.1) || decide (entry.2 = other.2) ||
    ((entry.2.linksCheck Program.isModuleInitializer other.2 ||
        other.2.linksCheck Program.isModuleInitializer entry.2) &&
      !(runtimeName entry || runtimeName other))

/-- Whether the function tables of two C files give every function that both have the same C name. -/
def sameNamesCheck (first second : Input) : Bool :=
  first.resolved.functions.entries.all fun entry =>
    second.resolved.functions.entries.all fun other =>
      decide (entry.cName = other.cName) || !decide (entry.signature.name = other.signature.name)

/-- Whether two C files agree: their own definitions do at every name that both have (`agreeAt`), and
their function tables give every function that both have the same C name. -/
noncomputable def agreeCheck (first second : Input) : Bool :=
  (first.ownDefinitions.all fun entry => second.ownDefinitions.all (agreeAt entry)) &&
    first.sameNamesCheck second

end ByteComparisons

/-- What the check says at one name. -/
theorem of_agreeAt {name : Clight.Ident} {left right : Clight.GlobDef}
    (checked : agreeAt (name, left) (name, right) = true) :
    left = right ∨
      ((left.LinksTo Program.isModuleInitializer right ∨
          right.LinksTo Program.isModuleInitializer left) ∧
        ¬ IsRuntime (name, left) ∧ ¬ IsRuntime (name, right)) := by
  simp only [agreeAt, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at checked
  exact checked.imp id fun ⟨links, left, right⟩ =>
    ⟨links.imp Clight.GlobDef.linksTo_of_linksCheck Clight.GlobDef.linksTo_of_linksCheck,
      not_isRuntime left, not_isRuntime right⟩

/-- The C file of an input with the inline-closure header. -/
theorem file_eq (inline : input.inlineClosure = true) :
    input.file = Program.assembled (Config.lp64WithFacts true).helpers
      (Config.lp64WithFacts true).header input.evaluation.lowered
      (Evaluation.Valid.strings input.evaluation) Config.lp64.main := by
  unfold file
  rw [inline, input.unfiltered_of_inline inline]
  rfl

/-- The names of the C file of an input are distinct. -/
theorem file_names_nodup : (input.file.definitions.map Prod.fst).Nodup :=
  (file_contains_self input.valid input.checks input.kept).nodup

/-- The initializers of the C file of an input with the inline-closure header are ready. -/
theorem file_initialMemoryReady (inline : input.inlineClosure = true) :
    Global.InitialMemoryReady input.file := by
  have unfiltered := input.unfiltered_of_inline inline
  obtain ⟨_, _, _, valid, checks, _, kept⟩ := input
  subst inline unfiltered
  exact (valid.definedCertificate (Config.lp64WithFacts true) checks
    (kept rfl)).lp64_initialMemoryReady [] (Config.lp64WithFacts true).header_eq

/-- An entry of the C file of an input is one of the header or of the helpers of CompCert, which every
such file has, or one of its own definitions. -/
theorem shared_or_own (inline : input.inlineClosure = true)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ input.file.definitions) :
    (sharedName entry.1 = true ∧
      ∀ other : Input, other.inlineClosure = true → entry ∈ other.file.definitions) ∨
        entry ∈ input.ownDefinitions := by
  rw [input.file_eq inline] at member
  simp only [Program.assembled, List.mem_append] at member
  rcases member with ((helper | string) | header) | own
  · refine .inl ⟨Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr
      ⟨entry, helper, decide_eq_true rfl⟩)), fun other inline => ?_⟩
    rw [other.file_eq inline]
    simp only [Program.assembled, List.mem_append]
    exact .inl (.inl (.inl helper))
  · exact .inr (List.mem_append_left _ string)
  · refine .inl ⟨?_, fun other inline => ?_⟩
    · simp only [sharedName, runtimeIdentifier, Bool.or_eq_true, List.any_eq_true,
        decide_eq_true_eq]
      exact .inr (.inl (.inl ⟨entry, header, rfl⟩))
    · rw [other.file_eq inline]
      simp only [Program.assembled, List.mem_append]
      exact .inl (.inr header)
  · exact .inr (List.mem_append_right _
      ((Program.withoutRepeatedDeclarations_sublist _ _).subset own))

/-- **Two C files with the inline-closure header agree with their local names renamed when their own
definitions do.** The renamings change nothing at the names of the header and of the helpers. -/
theorem agree_renameLocals {first second : Input} (left : first.inlineClosure = true)
    (right : second.inlineClosure = true) {one two : Clight.Ident → Clight.Renaming}
    (keptLeft : ∀ name, sharedName name = true → one name = .refl)
    (keptRight : ∀ name, sharedName name = true → two name = .refl)
    (checked : ∀ entry ∈ first.ownDefinitions, ∀ other ∈ second.ownDefinitions,
      agreeAt (entry.1, entry.2.renameLocals (one entry.1))
        (other.1, other.2.renameLocals (two other.1)) = true) :
    (first.file.renameLocals one).Agree (second.file.renameLocals two) := by
  have at_ : ∀ ⦃name definition other⦄,
      (name, definition) ∈ (first.file.renameLocals one).definitions →
        (name, other) ∈ (second.file.renameLocals two).definitions →
          definition = other ∨
            ((definition.LinksTo Program.isModuleInitializer other ∨
                other.LinksTo Program.isModuleInitializer definition) ∧
              ¬ IsRuntime (name, definition) ∧ ¬ IsRuntime (name, other)) := by
    intro name _ _ renamedFirst renamedSecond
    obtain ⟨⟨_, definition⟩, inFirst, equal⟩ := List.mem_map.mp renamedFirst
    cases equal
    obtain ⟨⟨_, other⟩, inSecond, equal⟩ := List.mem_map.mp renamedSecond
    cases equal
    rcases first.shared_or_own left inFirst with ⟨shared, everywhere⟩ | ownFirst
    · refine .inl ?_
      obtain rfl : definition = other := (Clight.ProgramInput.Contains.refl
        second.file_names_nodup).toLinksInto.eq_of_mem (everywhere second right) inSecond
      exact congrArg (definition.renameLocals ·)
        ((keptLeft _ shared).trans (keptRight _ shared).symm)
    · rcases second.shared_or_own right inSecond with ⟨shared, everywhere⟩ | ownSecond
      · refine .inl ?_
        obtain rfl : definition = other := (Clight.ProgramInput.Contains.refl
          first.file_names_nodup).toLinksInto.eq_of_mem inFirst (everywhere first left)
        exact congrArg (definition.renameLocals ·)
          ((keptLeft _ shared).trans (keptRight _ shared).symm)
      · exact of_agreeAt (checked _ ownFirst _ ownSecond)
  refine ⟨fun name one other inFirst inSecond => ?_, fun name one other inFirst inSecond => ?_,
    ?_, ?_⟩
  · rcases at_ inFirst inSecond with rfl | ⟨links, -⟩
    · exact .inl (.same one)
    · exact links
  · exact (at_ inFirst inSecond).elim (fun same _ => same) fun ⟨_, one, other⟩ runtime =>
      (runtime.elim one other).elim
  · show second.file.compositeTypes = first.file.compositeTypes
    rw [first.file_eq left, second.file_eq right]
    rfl
  · show second.file.main = first.file.main
    rw [first.file_eq left, second.file_eq right]
    rfl

/-- **Two C files with the inline-closure header agree when their own definitions do.** -/
theorem agree_of_agreeCheck {first second : Input} (left : first.inlineClosure = true)
    (right : second.inlineClosure = true) (checked : first.agreeCheck second = true) :
    first.file.Agree second.file := by
  have own := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1
  simpa only [Clight.ProgramInput.renameLocals_refl] using
    agree_renameLocals left right (one := fun _ => .refl) (two := fun _ => .refl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun entry inFirst other inSecond => by
        simpa only [Clight.GlobDef.renameLocals_refl] using
          List.all_eq_true.mp (own entry inFirst) other inSecond

/-- The function tables of two C files that pass the check give the same C names. -/
theorem sameNames_of_check {first second : Input} (checked : first.sameNamesCheck second = true) :
    SameNames (first.resolved.context first.runtime) (second.resolved.context second.runtime) := by
  intro name information other left right
  have entry {input : Input} {information : Direct.FunctionInfo}
      (found : Direct.requireFunction (input.resolved.context input.runtime) name =
        .ok information) :
      information ∈ input.resolved.functions.entries ∧ information.signature.name = name := by
    unfold Direct.requireFunction at found
    rw [Resolve.FunctionSection.context_functionInfo] at found
    cases lookup : input.resolved.functions.lookup name with
    | none => rw [lookup] at found; cases found
    | some given =>
      rw [lookup] at found
      by_cases same : given.signature.name = name
      · simp only [same, ite_true] at found
        cases found
        exact ⟨List.mem_of_find?_eq_some lookup, same⟩
      · simp only [same, ite_false] at found
        cases found
  obtain ⟨inFirst, firstName⟩ := entry left
  obtain ⟨inSecond, secondName⟩ := entry right
  have same := List.all_eq_true.mp (List.all_eq_true.mp checked _ inFirst) _ inSecond
  simpa [firstName, secondName] using same

/-- A program with the composite types of a C file with the inline-closure header is a checked program.
It has one code map for function tables that give every function the same C name. -/
theorem exists_checkedProgram (inline : input.inlineClosure = true) {program : Clight.ProgramInput}
    (same : program.compositeTypes = input.file.compositeTypes) (contexts : List Direct.Context)
    (names : contexts.Pairwise SameNames) :
    ∃ checked : CheckedProgram, checked.input = program ∧
      ∃ codes, ∀ context ∈ contexts, CodePointers checked context codes := by
  have composites : buildCompositeEnvironment program.compositeTypes =
      .ok (Config.lp64WithFacts true).composites := by
    rw [same, input.file_eq inline]
    exact (Config.lp64WithFacts true).composites_eq
  obtain ⟨codes, named⟩ := exists_codePointers ⟨program, _, composites⟩ contexts names
  exact ⟨⟨program, _, composites⟩, rfl, codes, named⟩

/-- **Checked C files are in one program**, which contains each of them, has an initial memory and has
one code map with the pointers of all of them: files with the inline-closure header that agree
pairwise (`agreeCheck`). -/
theorem exists_program (inputs : List Input) (nonempty : inputs ≠ [])
    (inline : ∀ input ∈ inputs, input.inlineClosure = true)
    (agree : inputs.Pairwise fun first second => first.agreeCheck second = true) :
    ∃ program : CheckedProgram, (∀ input ∈ inputs, program.input.Contains input.file) ∧
      (∃ memory, Global.initialMemory program.input = some memory) ∧
        ∃ codes, ∀ input ∈ inputs,
          CodePointers program (input.resolved.context input.runtime) codes := by
  obtain ⟨program, contains, starts⟩ :=
    Clight.ProgramInput.exists_program (inputs.map file) (by simpa using nonempty)
      (List.forall_mem_map.mpr fun input _ => input.file_names_nodup)
      (List.forall_mem_map.mpr fun input member =>
        input.file_initialMemoryReady (inline input member))
      (List.pairwise_map.mpr (agree.imp_of_mem fun left right =>
        agree_of_agreeCheck (inline _ left) (inline _ right)))
  have contains := List.forall_mem_map.mp contains
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  obtain ⟨checked, rfl, codes, named⟩ :=
    input.exists_checkedProgram (inline input member) (contains input member).compositeTypes
      (inputs.map fun input => input.resolved.context input.runtime)
      (List.pairwise_map.mpr (agree.imp fun checked =>
        sameNames_of_check (Bool.and_eq_true_iff.mp checked).2))
  exact ⟨checked, contains, starts, codes, List.forall_mem_map.mp named⟩

/-- **Other local names for functions of a C file**: rows with the name of a function and a list of
pairs. In this function the first name of each pair becomes the second one
(`Clight.Renaming.ofPairs`). A function without a row keeps its names. -/
structure LocalNames where
  rows : List (Clight.Ident × List (Clight.Ident × Clight.Ident))
  permutes : ∀ row ∈ rows, Clight.Renaming.isPermutation row.2 = true

namespace LocalNames

/-- The renaming of the function at the name `name`. -/
def renamings (names : LocalNames) (name : Clight.Ident) : Clight.Renaming :=
  match found : names.rows.find? fun row => decide (row.1 = name) with
  | some row => .ofPairs row.2 (names.permutes row (List.mem_of_find?_eq_some found))
  | none => .refl

/-- A function without a row keeps its names. -/
theorem renamings_eq_refl {names : LocalNames} {name : Clight.Ident}
    (absent : ∀ row ∈ names.rows, row.1 ≠ name) : names.renamings name = .refl := by
  unfold renamings
  split
  · rename_i row found
    have same := List.find?_some found
    exact absurd (of_decide_eq_true same) (absent row (List.mem_of_find?_eq_some found))
  · rfl

/-- Every function keeps a name that no pair has first. -/
theorem renamings_to {names : LocalNames} {query : Clight.Ident}
    (absent : ∀ row ∈ names.rows, ∀ pair ∈ row.2, pair.1 ≠ query) (name : Clight.Ident) :
    (names.renamings name).to query = query := by
  unfold renamings
  split
  · rename_i row found
    exact Clight.Renaming.ofPairs_of_not_mem _ fun listed =>
      have ⟨pair, member, same⟩ := List.mem_map.mp listed
      absent row (List.mem_of_find?_eq_some found) pair member same
  · rfl

/-- Pairs that give the function `function` the local names of `other`, in the order in which both
declare them, and that are completed to a permutation of the names. Nothing is proved about them:
`Renaming.isPermutation`, `check` and `agreeUpToLocals` decide whether they serve. -/
def pairs (function other : Clight.Function) : List (Clight.Ident × Clight.Ident) :=
  let declared (function : Clight.Function) :=
    (function.parameters ++ function.variables ++ function.temporaries).map Prod.fst ++
      function.body.declaredLabels
  let first := declared function
  let second := declared other
  first.zip second ++ (second.filter (· ∉ first)).zip (first.filter (· ∉ second))

/-- The local names for the functions of `input` that `definitions` defines too: the names that they
have there (`pairs`). -/
def toward (definitions : List (Clight.Ident × Clight.GlobDef)) (input : Input) : LocalNames where
  rows := (input.ownDefinitions.filterMap fun entry =>
      match entry.2, definitions.find? fun other => decide (other.1 = entry.1) with
      | .function (.internal function), some (_, .function (.internal other)) =>
          some (entry.1, pairs function other)
      | _, _ => none).filter fun row => Clight.Renaming.isPermutation row.2
  permutes := fun _ member => (List.mem_filter.mp member).2

/-- Whether the rows change local names only, also beside the C file of `other`: no row is for a
helper of CompCert or a runtime function (`sharedName`), and no pair has first such a name, the name
`builtin` of the parameter of a module initializer, or a name that `other` defines. -/
noncomputable def check (names : LocalNames) (other : Input) : Bool :=
  names.rows.all fun row =>
    !sharedName row.1 && row.2.all fun pair =>
      !decide (pair.1 = LP64ClightContext.sourceIdentifier "builtin") && !sharedName pair.1 &&
        other.ownDefinitions.all fun entry => !decide (entry.1 = pair.1)

section Check

variable {names : LocalNames} {other : Input} (checked : names.check other = true)
include checked

/-- The helpers of CompCert and the runtime functions have no row. -/
theorem renamings_shared (name : Clight.Ident) (shared : sharedName name = true) :
    names.renamings name = .refl :=
  renamings_eq_refl fun row member same => by
    have checkedRow := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked row member)).1
    rw [same, shared] at checkedRow
    exact Bool.false_ne_true checkedRow

private theorem of_pair {row : Clight.Ident × List (Clight.Ident × Clight.Ident)}
    (inRows : row ∈ names.rows) {pair : Clight.Ident × Clight.Ident} (inRow : pair ∈ row.2) :
    pair.1 ≠ LP64ClightContext.sourceIdentifier "builtin" ∧ sharedName pair.1 = false ∧
      ∀ entry ∈ other.ownDefinitions, entry.1 ≠ pair.1 := by
  have checkedRow := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked row inRows)).2
  simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    and_assoc] using List.all_eq_true.mp checkedRow pair inRow

/-- No function has another name for `builtin`. -/
theorem fixesBuiltin (name : Clight.Ident) : (names.renamings name).FixesBuiltin :=
  renamings_to (fun _ inRows _ inRow => (of_pair checked inRows inRow).1) name

/-- No function has another name for a definition of `other`. -/
theorem fixes (inline : other.inlineClosure = true) (name : Clight.Ident) :
    (names.renamings name).Fixes other.file := fun entry member =>
  renamings_to (fun _ inRows _ inRow same => by
    obtain ⟨-, unshared, own⟩ := of_pair checked inRows inRow
    rcases other.shared_or_own inline member with ⟨shared, -⟩ | inOwn
    · rw [same, shared] at unshared
      cases unshared
    · exact own entry inOwn same.symm) name

/-- The definitions of runtime functions stay as they are. -/
theorem runtime_eq {entry : Clight.Ident × Clight.GlobDef} (runtime : IsRuntime entry) :
    entry.2.renameLocals (names.renamings entry.1) = entry.2 := by
  rcases runtime.identifier_or_external with named | ⟨_, _, _, _, _, _, declared⟩
  · rw [renamings_shared checked _ (Bool.or_eq_true_iff.mpr (.inr named)),
      Clight.GlobDef.renameLocals_refl]
  · rw [declared]
    rfl

end Check

end LocalNames

/-- Whether two C files agree with the given other local names: their own definitions do with these
names, at every name that both files have (`agreeAt`), and their function tables give every function
that both have the same C name. -/
noncomputable def agreeUpToLocals (first second : Input × LocalNames) : Bool :=
  (first.1.ownDefinitions.all fun entry => second.1.ownDefinitions.all fun other =>
      agreeAt (entry.1, entry.2.renameLocals (first.2.renamings entry.1))
        (other.1, other.2.renameLocals (second.2.renamings other.1))) &&
    first.1.sameNamesCheck second.1

/-- **Checked C files are in one program up to the names of local variables**: files with the
inline-closure header, each with other local names for its functions (`LocalNames`), that agree
pairwise with these names (`agreeUpToLocals`). The program contains each file up to local names, has
an initial memory and has one code map with the pointers of all of them. The kernel evaluates the
conditions. -/
theorem exists_program_upToLocals (inputs : List (Input × LocalNames)) (nonempty : inputs ≠ [])
    (inline : ∀ input ∈ inputs, input.1.inlineClosure = true)
    (onlyLocals : ∀ input ∈ inputs, ∀ other ∈ inputs, input.2.check other.1 = true)
    (agree : inputs.Pairwise fun first second => agreeUpToLocals first second = true) :
    ∃ program : CheckedProgram,
      (∀ input ∈ inputs, program.input.ContainsUpToLocals input.1.file) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, ∀ input ∈ inputs,
            CodePointers program (input.1.resolved.context input.1.runtime) codes := by
  obtain ⟨program, contains, starts⟩ := Clight.ProgramInput.exists_program_upToLocals
    (inputs.map fun input => (input.1.file, input.2.renamings)) (by simpa using nonempty)
    (List.forall_mem_map.mpr fun input _ => input.1.file_names_nodup)
    (List.forall_mem_map.mpr fun input member =>
      input.1.file_initialMemoryReady (inline input member))
    (List.forall_mem_map.mpr fun input member => List.forall_mem_map.mpr fun other inInputs =>
      LocalNames.fixes (onlyLocals input member other inInputs) (inline other inInputs))
    (List.forall_mem_map.mpr fun input member =>
      LocalNames.fixesBuiltin (onlyLocals input member input member))
    (List.forall_mem_map.mpr fun input member _ _ runtime =>
      LocalNames.runtime_eq (onlyLocals input member input member) runtime)
    (List.pairwise_map.mpr (agree.imp_of_mem fun {first second} left right checked =>
      agree_renameLocals (inline _ left) (inline _ right)
        (LocalNames.renamings_shared (onlyLocals first left first left))
        (LocalNames.renamings_shared (onlyLocals second right second right))
        fun entry inFirst other inSecond => List.all_eq_true.mp (List.all_eq_true.mp
          (Bool.and_eq_true_iff.mp checked).1 entry inFirst) other inSecond))
  have contains := List.forall_mem_map.mp contains
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  obtain ⟨_, -, whole⟩ := contains input member
  obtain ⟨checked, rfl, codes, named⟩ :=
    input.1.exists_checkedProgram (program := program) (inline input member) whole.compositeTypes
      (inputs.map fun input => input.1.resolved.context input.1.runtime)
      (List.pairwise_map.mpr (agree.imp fun checked =>
        sameNames_of_check (Bool.and_eq_true_iff.mp checked).2))
  exact ⟨checked, contains, starts, codes, List.forall_mem_map.mp named⟩

end Closing.Input

end CertiLean.EndToEnd
