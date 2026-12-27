/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.LocalNames
public import CertiLean.EndToEnd.Union

import all CertiLean.EndToEnd.Config

/-!
# The C file of a certificate in the C file of its module

A certificate is about the C file that Lean's emitter writes for one function and what it needs. The
C file that Lean writes for the module has the same functions under other local names, because Lean
numbers the local variables over all functions of a file. This module shows that the second file
contains the first one up to these names, and so does every program that contains the second file.

* `Closing.Input.HasEntry whole entry`: the C file of `whole` has the entry `entry` of another C file
  up to local names, or a definition that resolves it.
* `Closing.Input.containsUpToLocals_of_hasEntry`: **a program that contains the C file of `whole`
  contains every C file whose own definitions this file has**, when the program defines no name of the
  form of a local variable (`Clight.Ident.isLocal`).
* `Closing.Input.noLocalNames_of_names`: the C file of an input meets this condition when no source name of
  its own definitions starts with `v_`.
* `Closing.Input.FunctionIn whole name`: a function of the C file of `whole` with its names as
  arguments. It serves every C file with this function (`FunctionIn.hasEntry`). The conditions on names
  (`FunctionIn.check`) are evaluated once for all functions of a module (`FunctionsIn.check`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Clight (GlobDef Ident Renaming)
open CertiLean.EmitC
open CertiLean.EmitC.Program (isModuleInitializer)

/-- The own definitions of an input with the inline-closure header are definitions of its C file. -/
theorem own_mem {input : Input} (inline : input.inlineClosure = true) {entry : Ident × GlobDef}
    (member : entry ∈ input.ownDefinitions) : entry ∈ input.file.definitions := by
  rw [input.file_eq inline]
  simp only [EmitC.Program.assembled, List.mem_append]
  rcases List.mem_append.mp member with string | lowered
  · exact .inl (.inl (.inr string))
  · exact (EmitC.Program.mem_or_mem_withoutRepeatedDeclarations lowered).elim
      (fun header => .inl (.inr header)) .inr

/-- Whether a definition resolves another one does not depend on its local names. -/
theorem linksCheck_renameLocals {names : Renaming} (builtin : names.FixesBuiltin)
    (declaration definition : GlobDef) :
    declaration.linksCheck isModuleInitializer (definition.renameLocals names) =
      declaration.linksCheck isModuleInitializer definition := by
  cases definition with
  | «variable» => rfl
  | function definition =>
    cases definition with
    | external => rfl
    | internal definition =>
      cases declaration with
      | «variable» => rfl
      | function declaration =>
        simp only [GlobDef.renameLocals, Clight.Fundef.renameLocals]
        cases declaration with
        | internal =>
          simp only [GlobDef.linksCheck, Clight.Function.isModuleInitializer_renameLocals builtin]
          simp only [Clight.Function.renameLocals, Clight.renameDeclarations_types]
          rfl
        | external function =>
          cases function <;> first
            | rfl
            | (simp only [GlobDef.linksCheck, Clight.Function.renameLocals,
                Clight.renameDeclarations_types]
               rfl)

/-- **The C file of `whole` has the entry `entry` of another C file up to local names**: at its name it
has a definition that is the entry after a renaming that moves only names of the form of a local
variable, or one that resolves the entry (`Clight.GlobDef.linksCheck`) where no runtime function may
have the name (`runtimeName`). A definition at a name of the header or of a helper of CompCert
(`sharedName`) is the entry as it is. -/
def HasEntry (whole : Input) (entry : Ident × GlobDef) : Prop :=
  ∃ definition, (entry.1, definition) ∈ whole.ownDefinitions ∧
    ((∃ names : Renaming, names.OnlyLocals ∧ (sharedName entry.1 = true → names = .refl) ∧
        definition.renameLocals names = entry.2) ∨
      (entry.2.linksCheck isModuleInitializer definition = true ∧ runtimeName entry = false))

/-- An entry of the C file itself. -/
theorem HasEntry.same {whole : Input} {entry : Ident × GlobDef} (member : entry ∈ whole.ownDefinitions) :
    whole.HasEntry entry :=
  ⟨entry.2, member, .inl ⟨.refl, .refl, fun _ => rfl, entry.2.renameLocals_refl⟩⟩

/-- An entry that a definition of the C file resolves. -/
theorem HasEntry.resolved {whole : Input} {entry : Ident × GlobDef} {definition : GlobDef}
    (member : (entry.1, definition) ∈ whole.ownDefinitions)
    (links : entry.2.linksCheck isModuleInitializer definition = true)
    (unnamed : runtimeName entry = false) : whole.HasEntry entry :=
  ⟨definition, member, .inr ⟨links, unnamed⟩⟩

/-- The C file has every entry of the empty list. -/
theorem hasEntry_nil {whole : Input} : ∀ entry ∈ ([] : List (Ident × GlobDef)), whole.HasEntry entry :=
  List.forall_mem_nil _

/-- The C file has every entry of a list when it has the first one and all later ones. -/
theorem hasEntry_cons {whole : Input} {entry : Ident × GlobDef} {rest : List (Ident × GlobDef)}
    (first : whole.HasEntry entry) (later : ∀ other ∈ rest, whole.HasEntry other) :
    ∀ other ∈ entry :: rest, whole.HasEntry other :=
  List.forall_mem_cons.mpr ⟨first, later⟩

/-- **The program defines no name of the form of a local variable** (`Clight.Ident.isLocal`). Lean
mangles the names of functions and constants with other prefixes, so this can fail only for a name
given by `@[export]` or `@[extern]`. -/
def NoLocalNames (program : Clight.ProgramInput) : Prop :=
  ∀ entry ∈ program.definitions, Ident.isLocal entry.1 = false

/-- **A program that contains the C file of `whole` contains the C file of `part` up to local names**
when the first file has every own definition of the second one (`HasEntry`) and the program defines no
name of the form of a local variable. -/
theorem containsUpToLocals_of_hasEntry {whole part : Input} (left : whole.inlineClosure = true)
    (right : part.inlineClosure = true) (entries : ∀ entry ∈ part.ownDefinitions, whole.HasEntry entry)
    {program : Clight.ProgramInput} (contains : program.Contains whole.file)
    (apart : NoLocalNames program) : program.ContainsUpToLocals part.file := by
  classical
  -- The renaming of a function: one that `HasEntry` gives for its entry, if there is one.
  let serves (name : Ident) (names : Renaming) : Prop :=
    names.OnlyLocals ∧ (sharedName name = true → names = .refl) ∧
      ∃ definition other, (name, definition) ∈ whole.ownDefinitions ∧
        (name, other) ∈ part.file.definitions ∧ definition.renameLocals names = other
  let renamings (name : Ident) : Renaming :=
    if found : ∃ names, serves name names then found.choose else .refl
  have onlyLocals (name : Ident) : (renamings name).OnlyLocals := by
    by_cases found : ∃ names, serves name names
    · simpa only [renamings, found, dite_true] using found.choose_spec.1
    · simpa only [renamings, found, dite_false] using .refl
  have shared (name : Ident) (named : sharedName name = true) : renamings name = .refl := by
    by_cases found : ∃ names, serves name names
    · simpa only [renamings, found, dite_true] using found.choose_spec.2.1 named
    · simp only [renamings, found, dite_false]
  have flag : Ident.isLocal (LP64ClightContext.sourceIdentifier "builtin") = false :=
    (Ident.isLocal_sourceIdentifier "builtin").trans (by decide +kernel)
  have builtin (name : Ident) : (renamings name).FixesBuiltin := onlyLocals name _ flag
  have wholeNames := Clight.ProgramInput.Contains.refl whole.file_names_nodup
  have partNames := Clight.ProgramInput.Contains.refl part.file_names_nodup
  have renamed {name : Ident} {definition : GlobDef} (member : (name, definition) ∈ program.definitions) :
      (name, definition.renameLocals (renamings name)) ∈ (program.renameLocals renamings).definitions :=
    List.mem_map.mpr ⟨_, member, rfl⟩
  have found : ∀ entry ∈ part.file.definitions,
      (∃ other, (entry.1, other) ∈ (program.renameLocals renamings).definitions ∧
        entry.2.LinksTo isModuleInitializer other) ∧
      (IsRuntime entry → entry ∈ (program.renameLocals renamings).definitions) := by
    rintro ⟨name, definition⟩ member
    rcases part.shared_or_own right member with ⟨named, everywhere⟩ | own
    · have same := shared name named
      have inWhole := everywhere whole left
      refine ⟨?_, fun runtime => ?_⟩
      · obtain ⟨other, present, links⟩ := contains.definitions _ inWhole
        have present := renamed present
        rw [same, GlobDef.renameLocals_refl] at present
        exact ⟨other, present, links⟩
      · have present := renamed (contains.runtime _ inWhole runtime)
        rwa [same, GlobDef.renameLocals_refl] at present
    · obtain ⟨other, inOwn, ⟨names, moved, unmoved, equal⟩ | ⟨links, unnamed⟩⟩ := entries _ own
      · -- The chosen renaming gives the entry too, because the names of both files are distinct.
        have exist : ∃ names, serves name names :=
          ⟨names, moved, unmoved, other, definition, inOwn, member, equal⟩
        have given : other.renameLocals (renamings name) = definition := by
          obtain ⟨-, -, first, second, inFirst, inSecond, equal⟩ := exist.choose_spec
          rw [wholeNames.toLinksInto.eq_of_mem (own_mem left inFirst) (own_mem left inOwn),
            partNames.toLinksInto.eq_of_mem inSecond member] at equal
          simpa only [renamings, exist, dite_true] using equal
        obtain ⟨resolving, present, links⟩ := contains.definitions _ (own_mem left inOwn)
        have links := links.renameLocals
          (Clight.Function.isModuleInitializer_renameLocals (builtin name))
        rw [given] at links
        refine ⟨⟨_, renamed present, links⟩, fun runtime => ?_⟩
        have original : other = definition := by
          rcases runtime.identifier_or_external with named | ⟨_, _, _, _, _, _, declared⟩
          · rw [← given, shared name (Bool.or_eq_true_iff.mpr (.inr named)), GlobDef.renameLocals_refl]
          · subst given
            match other, declared with
            | .function (.external ..), _ => rfl
        subst original
        have present := renamed (contains.runtime _ (own_mem left inOwn) runtime)
        rwa [given] at present
      · obtain ⟨resolving, present, later⟩ := contains.definitions _ (own_mem left inOwn)
        refine ⟨⟨_, renamed present, .trans (GlobDef.linksTo_of_linksCheck ?_)
          (later.renameLocals (Clight.Function.isModuleInitializer_renameLocals (builtin name)))⟩,
          fun runtime => absurd runtime (not_isRuntime unnamed)⟩
        rwa [linksCheck_renameLocals (builtin name)]
  refine ⟨renamings, fun name => (onlyLocals name).fixes apart, ?_⟩
  exact {
    definitions := fun entry member => (found entry member).1
    nodup := by
      rw [Clight.ProgramInput.renameLocals_names]
      exact contains.nodup
    compositeTypes := by
      refine contains.compositeTypes.trans ?_
      rw [whole.file_eq left, part.file_eq right]
      rfl
    main := by
      refine contains.main.trans ?_
      rw [whole.file_eq left, part.file_eq right]
      rfl
    runtime := fun entry member => (found entry member).2 }

/-- The name of a function of the header or of a helper of CompCert has not the form of a local variable. -/
theorem isLocal_of_sharedName {name : Ident} (shared : sharedName name = true) :
    name.isLocal = false := by
  have of_all {α : Type} {entries : List α} {test : α → Bool} {names : α → Ident}
      (all : entries.all (fun entry => !(names entry).isLocal) = true)
      (named : ∀ entry, test entry = true → names entry = name) (any : entries.any test = true) :
      name.isLocal = false := by
    obtain ⟨entry, member, found⟩ := List.any_eq_true.mp any
    have apart := List.all_eq_true.mp all entry member
    rwa [named entry found, Bool.not_eq_true'] at apart
  simp only [sharedName, runtimeIdentifier, Bool.or_eq_true] at shared
  rcases shared with helper | (header | header) | symbol
  · exact of_all (names := Prod.fst) (by decide +kernel) (fun _ => of_decide_eq_true) helper
  · exact of_all (names := Prod.fst) (by decide +kernel) (fun _ => of_decide_eq_true) header
  · exact of_all (names := Prod.fst) (by decide +kernel) (fun _ => of_decide_eq_true) header
  · exact of_all (names := fun symbol => (LP64ClightContext.context.identifier symbol).getD .one)
      (by decide +kernel) (fun _ found => by rw [of_decide_eq_true found]; rfl) symbol

/-! ## Names of C sources -/

/-- The identifiers of source names. -/
abbrev sourceNames (names : List String) : List Ident :=
  names.map LP64ClightContext.sourceIdentifier

/-- **The C file of an input defines no name of the form of a local variable** when none of its own
definitions has one: their names are the identifiers of the source names `names`, and none of these
starts with `v_`. -/
theorem noLocalNames_of_names {input : Input} (inline : input.inlineClosure = true) {names : List String}
    (same : input.ownDefinitions.map Prod.fst = sourceNames names)
    (apart : names.all (fun name => !Utf8.startsWith name "v_") = true) : NoLocalNames input.file := by
  intro entry member
  rcases input.shared_or_own inline member with ⟨shared, -⟩ | own
  · exact isLocal_of_sharedName shared
  · obtain ⟨name, listed, named⟩ := List.mem_map.mp (same ▸ List.mem_map_of_mem own)
    have apart := List.all_eq_true.mp apart name listed
    rwa [← named, Ident.isLocal_sourceIdentifier, ← Bool.not_eq_true']

/-! ## Functions with their names as arguments -/

/-- Whether the source names are distinct and all start with `v_`. -/
def distinctLocals (names : List String) : Bool :=
  names.all (Utf8.startsWith · "v_") && decide (sourceNames names).Nodup

/-- The conditions of `distinctLocals` on the identifiers. -/
theorem distinctLocals_iff {names : List String} : distinctLocals names = true ↔
    (sourceNames names).all Ident.isLocal = true ∧ (sourceNames names).Nodup := by
  simp only [distinctLocals, Bool.and_eq_true, decide_eq_true_eq, List.all_map]
  refine and_congr_left fun _ => ?_
  rw [show Ident.isLocal ∘ LP64ClightContext.sourceIdentifier = (Utf8.startsWith · "v_") from
    funext Ident.isLocal_sourceIdentifier]

/-- **A function of the C file of `whole` with its names as arguments**: the function `template` at the
names of its local variables `locals`, the other source names `others` and the temporaries
`temporaries`. -/
structure FunctionIn (whole : Input) (name : Ident) where
  template : Clight.Function.Template
  locals : List String
  others : List String
  temporaries : List Ident
  member :
    (name, .function (.internal
      (template.apply (sourceNames locals ++ (sourceNames others ++ temporaries))))) ∈
        whole.ownDefinitions

/-- The names `locals` of the function are distinct and start with `v_`, its other names have another form, and no
function of the header and no helper of CompCert has the name of the function. -/
noncomputable def FunctionIn.check {whole : Input} {name : Ident} (function : whole.FunctionIn name) :
    Bool :=
  distinctLocals function.locals &&
    function.others.all (fun name => !Utf8.startsWith name "v_") &&
      function.temporaries.all (fun name => !name.isLocal) && !sharedName name

/-- Functions of a C file with their names. -/
abbrev FunctionsIn (whole : Input) := List (Σ name, whole.FunctionIn name)

/-- `FunctionIn.check` for each function of the list. One kernel evaluation reads each name and the header
once for all of them. -/
noncomputable def FunctionsIn.check {whole : Input} (functions : whole.FunctionsIn) : Bool :=
  functions.all fun function => function.2.check

/-- The check of a function of the list, at its position. -/
theorem FunctionsIn.check_at {whole : Input} {functions : whole.FunctionsIn}
    (checked : functions.check = true) {name : Ident} {function : whole.FunctionIn name}
    {position : Nat} (found : functions[position]? = some ⟨name, function⟩) : function.check = true :=
  have all : ∀ function ∈ functions, function.2.check = true := List.all_eq_true.mp checked
  all ⟨name, function⟩ (List.mem_of_getElem? found)

/-- **The C file has the function with any other distinct names of local variables.** -/
theorem FunctionIn.hasEntry {whole : Input} {name : Ident} (function : whole.FunctionIn name)
    (checked : function.check = true) {names : List String} (distinct : distinctLocals names = true)
    (length : function.locals.length = names.length) :
    whole.HasEntry (name, .function (.internal (function.template.apply
      (sourceNames names ++ (sourceNames function.others ++ function.temporaries))))) := by
  simp only [FunctionIn.check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨locals, others⟩, temporaries⟩, unshared⟩ := checked
  obtain ⟨locals, nodup⟩ := distinctLocals_iff.mp locals
  obtain ⟨moved, distinct⟩ := distinctLocals_iff.mp distinct
  have stay : ∀ name ∈ sourceNames function.others ++ function.temporaries, name.isLocal = false :=
    List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr fun name member => by
      rw [Ident.isLocal_sourceIdentifier, others name member], temporaries⟩
  refine ⟨_, function.member, .inl ⟨.between (sourceNames function.locals) (sourceNames names),
    Renaming.onlyLocals_between locals moved, fun named => ?_, ?_⟩⟩
  · rw [unshared] at named
    cases named
  · exact congrArg (fun function => GlobDef.function (.internal function))
      (function.template.renameLocals_between nodup distinct
        (by simpa only [sourceNames, List.length_map] using length) locals moved stay)

end CertiLean.EndToEnd.Closing.Input
