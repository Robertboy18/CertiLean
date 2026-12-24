/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/AST.v, common/Linking.v, cfrontend/Ctypes.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Relocate
import CertiLean.CompCert.V318.TypeEq
import CertiLean.Base.Utf8

/-!
# The link of two Clight programs

CompCert 3.18 links two Clight programs by `Ctypes.link_program` (cfrontend/Ctypes.v:1857) over
`Linking.link_prog` (common/Linking.v:276). This file states its acceptance condition and the
definition map of its result for all programs, and a link that keeps the definitions in place,
which is not CompCert's link:

* `Clight.definitionMap` is CompCert's `prog_defmap` (common/AST.v:355,
  `PTree_Properties.of_list`): of several definitions of one name the last one wins
  (`definitionMap_cons`); on distinct names it is `List.lookup` (`definitionMap_eq_lookup`).
* `Clight.ProgramInput.Linkable first second` is CompCert's condition for the link to succeed,
  over the definition maps of both programs: the two `main`s are equal, every name that both
  programs define is public in both and its two definitions link (`GlobDef.link?`, CompCert's
  `link_def`; `link_prog_check` under `PTree_Properties.for_all`), and two composite definitions
  with one name are equal (`check_compat_composite`). For programs whose composite environments
  build, as those of every checked program do, CompCert's `link_program` is `None` exactly when
  `Linkable` fails (the composite environment of the link then builds,
  `link_build_composite_env`).
* `Clight.ProgramInput.merge first second` has the definitions of `first`, in order, each linked
  with the definition of `second` at its name in the definition map of `second`
  (`Clight.linkEntry`), then the definitions of `second` whose names `first` does not define; the
  composite types of `first` and those of `second` that `first` does not name (CompCert's
  `link_composite_defs`); the public names of both; the `main` of `first`. On linkable programs
  its definition map is at every name CompCert's `link_prog_merge` of the definition maps of
  `first` and `second` (`ProgramInput.definitionMap_merge`), which is the definition map of
  CompCert's link (`prog_defmap_elements`, common/Linking.v:316).
* `Clight.ProgramInput.linkInPlace? first second` is the merge on linkable programs and `none`
  otherwise. It is not CompCert's link: CompCert lists the definitions of the link as
  `PTree.elements` of the combined definition map, one per name, in the order of the tree, where
  the in-place link keeps the definitions of `first` in their order, repeated names included,
  then those of `second`. The two agree on acceptance, public names, `main`, composite types and
  definition map, but not on the order of the definitions, so the blocks that `Global.ofProgram`
  numbers in list order are not those of CompCert's linked program.

Definitions link as follows:

* two functions (`Fundef.link?`, CompCert's `link_fundef`, cfrontend/Ctypes.v:1798): two internal
  definitions never link; two external declarations link, to the first, when their external
  functions, argument types, result types and calling conventions are equal; an internal
  definition and an external declaration link, in either order, to the internal definition when
  the declaration's external function is an `EF_external` (`ExternalFunction.external`), whatever
  the declaration's types; no other pair links;
* two variables (`GlobVar.link?`, CompCert's `link_vardef`, common/Linking.v:144) link when their
  types and their read-only and volatile flags are equal and their initializers link
  (`linkInitializers?`, CompCert's `link_varinit`, common/Linking.v:101);
* a function and a variable never link.

`ProgramInput.linkableCheck` and `ProgramInput.keepCheck` are Boolean tests that the kernel
evaluates, with C types compared by `typeBeq` and composite definitions by
`CompositeDefinition.beq`. `linkableCheck` accepts exactly the linkable programs
(`ProgramInput.linkableCheck_eq_true_iff`), so their in-place link is their merge, and when
`keepCheck` accepts them the link changes no definition of the first
(`ProgramInput.linkEntry_eq_of_keepCheck`). `keepCheck` rejects two variables of one name unless the
second has no initializers, so it is not complete: an initialized variable links with a common
variable of its size to itself (`GlobDef.exists_link?_eq_self_keepCheck_eq_false`).

The C files of two Lean modules both define the non-public (`static`) variable `_G_initialized` of
Lean's module initializer (`emitLegacyInitFn`, Lean/Compiler/LCNF/EmitC.lean:1063), so CompCert
does not link them (`ProgramInput.not_linkable_of_private`;
tests/CertiLeanTest/Certify/LinkCaller.lean).

The lemmas below are about the global environment of the merge, in its numbering of the blocks,
not in CompCert's. The global environment of the merge keeps the blocks of `first`:

* `Global.ofProgram_merge_findSymbol`: every symbol of `first` has its block of `first`;
* `Global.ofProgram_merge_findDefinition`: every block of `first` that holds an internal function
  holds it, so `Global.ofProgram_merge_findFunction` resolves every internal function of `first`
  at its pointer;
* `Global.ofProgram_merge_member`: every definition of `second` that `first` does not name
  resolves at a block of its symbol, after those of `first`;
* `Global.ofProgram_merge_resolved`: an `EF_external` declaration of `first` of a name at which
  `second` defines an internal function resolves to that function.

`Global.ofProgram_linkInPlace_findSymbol`, `ofProgram_linkInPlace_findFunction`,
`ofProgram_linkInPlace_member` and
`ofProgram_linkInPlace_resolved` state the same for a successful in-place link. When the link
changes no definition of `first` (`Clight.linkEntry` keeps each one: `second` defines no internal
function that `first` declares), every function of `first`, external declarations included, is
found at its pointer
(`Global.ofProgram_linkInPlace_findFunction_of_linkEntry_eq`). The semantics reads the global
environment only through `findSymbol` and `findFunction` (`EvalLValue.global`, `Step.call`), so
these move the runs of `first` into the link (`Steps.ofProgramExtension`,
CertiLean/Simulation/Main/RuntimeExtension.lean; `ModuleCertified.ofLinkInPlace`,
CertiLean/EndToEnd/Closing/Link.lean). With `keepCheck`, the initial memory of the merge is that
of `first` with the other globals of `second` allocated after it (`Global.initialMemory_merge`).
The runs of `second` move to other blocks: `Global.mergeSecondBlocks` renumbers them, the merge
holds every symbol of `second` at its renumbered block (`Global.ofProgram_merge_findSymbol_second`),
and for a `second` of distinct names the renumbering is injective and takes the next block to the
next block of the merge (`Global.mergeSecondBlocks_injective`,
`Global.mergeSecondBlocks_nextBlock`),
so the memory operations follow it (`Memory.State.Relocates`,
CertiLean/CompCert/V318/Concrete/Relocate.lean). Steps and runs follow a renumbering when the
renumbered program finds the same functions and external calls (`StepRelocation.steps`); no theorem
yet meets those premises for a run of `second` in the merge, and CompCert's link numbers the blocks
of both programs otherwise.
-/

namespace CertiLean.CompCert.V318.Clight

/-- Whether a global definition is an internal function. -/
def GlobDef.isInternal : GlobDef → Bool
  | .function (.internal _) => true
  | _ => false

/-- Whether a global definition is the declaration of an external function of kind `EF_external`
(`ExternalFunction.external`), the declarations that CompCert links with an internal
definition. -/
def GlobDef.isExternalDeclaration : GlobDef → Bool
  | .function (.external (.external _ _) _ _ _) => true
  | _ => false

open Classical in
/-- CompCert 3.18's `link_fundef` (cfrontend/Ctypes.v:1798): two internal definitions do not
link; two external declarations link, to the first, when their external functions, argument
types, result types and calling conventions are equal; an internal definition and an external
declaration of kind `EF_external` link, in either order, to the internal definition, without
comparing the types of the declaration; no other pair links. -/
noncomputable def Fundef.link? : Fundef → Fundef → Option Fundef
  | .internal _, .internal _ => none
  | .external function arguments result convention,
      .external function' arguments' result' convention' =>
      if function = function' ∧ arguments = arguments' ∧ result = result' ∧
          convention = convention' then
        some (.external function arguments result convention)
      else none
  | .internal definition, .external (.external _ _) _ _ _ => some (.internal definition)
  | .external (.external _ _) _ _ _, .internal definition => some (.internal definition)
  | _, _ => none

/-- CompCert 3.18's `link_varinit` (common/Linking.v:101) over `classify_init`: an empty
initializer list (an `extern` variable) links to the other list; a single `space` of `size` bytes
(a common variable) links to the other list when that list has `size` bytes
(`Global.initDataListSize`); no other pair links. -/
def linkInitializers? : List InitData → List InitData → Option (List InitData)
  | [], second => some second
  | first, [] => some first
  | [.space size], second =>
      if size = Concrete.Global.initDataListSize second then some second else none
  | first, [.space size] =>
      if size = Concrete.Global.initDataListSize first then some first else none
  | _, _ => none

open Classical in
/-- CompCert 3.18's `link_vardef` (common/Linking.v:144) for Clight, whose variable information
is a type linked by equality (`Linker_types`, cfrontend/Ctypes.v:1585): two variables link when
their types and their read-only and volatile flags are equal and their initializers link
(`linkInitializers?`), to the first variable with the linked initializers. -/
noncomputable def GlobVar.link? (first second : GlobVar CType) : Option (GlobVar CType) :=
  if first.info = second.info ∧ first.readonly = second.readonly ∧
      first.volatile = second.volatile then
    (linkInitializers? first.initializers second.initializers).map fun initializers =>
      { first with initializers }
  else none

/-- CompCert 3.18's `link_def` (common/Linking.v:201): two functions link by `Fundef.link?`, two
variables by `GlobVar.link?`, and a function and a variable do not link. -/
noncomputable def GlobDef.link? : GlobDef → GlobDef → Option GlobDef
  | .function first, .function second => (first.link? second).map .function
  | .variable first, .variable second => (first.link? second).map .variable
  | _, _ => none

/-- Every link keeps an internal function: its link with any definition is the function itself or
nothing. -/
theorem GlobDef.link?_getD_of_isInternal {definition : GlobDef}
    (internal : definition.isInternal = true) (other : GlobDef) :
    (definition.link? other).getD definition = definition := by
  match definition, internal with
  | .function (.internal _), _ =>
      cases other with
      | «variable» _ => rfl
      | function other =>
          cases other with
          | internal _ => rfl
          | external function _ _ _ => cases function <;> rfl

/-- An `EF_external` declaration links with an internal function to that function. -/
theorem GlobDef.link?_of_isExternalDeclaration {definition : GlobDef}
    (declaration : definition.isExternalDeclaration = true) (function : Function) :
    definition.link? (.function (.internal function)) = some (.function (.internal function)) := by
  match definition, declaration with
  | .function (.external (.external _ _) _ _ _), _ => rfl

/-- CompCert's `PTree.set` of the entry `entry` over the definition map `map`, the step of
`PTree_Properties.of_list`: the definition of `entry` at its name, and `map` at every other
name. -/
def setDefinition (map : Ident → Option GlobDef) (entry : Ident × GlobDef) :
    Ident → Option GlobDef :=
  fun identifier => if identifier = entry.1 then some entry.2 else map identifier

/-- CompCert 3.18's `prog_defmap` (common/AST.v:355) of the definition list `definitions`:
`PTree_Properties.of_list`, which sets the entries of the list in turn over the empty tree
(`setDefinition`), so that of several definitions of one name the last one wins. -/
def definitionMap (definitions : List (Ident × GlobDef)) : Ident → Option GlobDef :=
  definitions.foldl setDefinition fun _ => none

/-- The definition map of no definitions defines no name. -/
@[simp]
theorem definitionMap_nil (identifier : Ident) : definitionMap [] identifier = none :=
  rfl

/-- Setting the entries of `definitions` in turn over the map `map` gives the definition map of
`definitions` at the names it defines, and `map` at the others. -/
theorem foldl_setDefinition (definitions : List (Ident × GlobDef))
    (map : Ident → Option GlobDef) (identifier : Ident) :
    definitions.foldl setDefinition map identifier =
      (definitionMap definitions identifier).or (map identifier) := by
  induction definitions generalizing map with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      simp only [definitionMap, List.foldl_cons] at inductionHypothesis ⊢
      rw [inductionHypothesis, inductionHypothesis (setDefinition _ entry), Option.or_assoc]
      unfold setDefinition
      by_cases same : identifier = entry.1 <;> simp [same]

/-- The definition map of `entry :: rest` is that of `rest`, then the definition of `entry` at
its name: a later definition of a name wins. -/
theorem definitionMap_cons (entry : Ident × GlobDef) (rest : List (Ident × GlobDef))
    (identifier : Ident) :
    definitionMap (entry :: rest) identifier =
      (definitionMap rest identifier).or
        (if identifier = entry.1 then some entry.2 else none) :=
  foldl_setDefinition rest _ identifier

/-- The definition map of `first ++ second` is that of `second`, then that of `first`. -/
theorem definitionMap_append (first second : List (Ident × GlobDef)) (identifier : Ident) :
    definitionMap (first ++ second) identifier =
      (definitionMap second identifier).or (definitionMap first identifier) := by
  unfold definitionMap
  rw [List.foldl_append, foldl_setDefinition]
  rfl

/-- The definition map has no definition exactly at the names that the list does not define. -/
theorem definitionMap_eq_none_iff {definitions : List (Ident × GlobDef)} {identifier : Ident} :
    definitionMap definitions identifier = none ↔ identifier ∉ definitions.map Prod.fst := by
  induction definitions with
  | nil => simp [definitionMap]
  | cons entry rest inductionHypothesis =>
      rw [definitionMap_cons, Option.or_eq_none_iff, inductionHypothesis]
      by_cases same : identifier = entry.1 <;> simp [same, eq_comm]

/-- **On distinct names the definition map is the lookup.** When the names of `definitions` are
distinct, its definition map (CompCert's `prog_defmap`) is `List.lookup`, the first definition of
each name. -/
theorem definitionMap_eq_lookup {definitions : List (Ident × GlobDef)}
    (namesNodup : (definitions.map Prod.fst).Nodup) (identifier : Ident) :
    definitionMap definitions identifier = definitions.lookup identifier := by
  induction definitions with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      obtain ⟨name, definition⟩ := entry
      rw [List.map_cons, List.nodup_cons] at namesNodup
      rw [definitionMap_cons, inductionHypothesis namesNodup.2, List.lookup_cons]
      by_cases same : identifier = name
      · subst same
        have absent : definitionMap rest identifier = none :=
          definitionMap_eq_none_iff.mpr namesNodup.1
        rw [inductionHypothesis namesNodup.2] at absent
        simp [absent]
      · have different : (identifier == name) = false := beq_eq_false_iff_ne.mpr same
        simp [same, different]

/-- Rewriting each definition of a list by a function of its name and definition rewrites its
definition map so. -/
theorem definitionMap_map (rewrite : Ident → GlobDef → GlobDef)
    (definitions : List (Ident × GlobDef)) (identifier : Ident) :
    definitionMap (definitions.map fun entry => (entry.1, rewrite entry.1 entry.2)) identifier =
      (definitionMap definitions identifier).map (rewrite identifier) := by
  induction definitions with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      rw [List.map_cons, definitionMap_cons, definitionMap_cons, inductionHypothesis,
        Option.map_or]
      by_cases same : identifier = entry.1
      · subst same
        simp
      · simp [same]

/-- A filter that keeps every entry of a name keeps the definition map at that name. -/
theorem definitionMap_filter {keep : Ident × GlobDef → Bool}
    {definitions : List (Ident × GlobDef)} {identifier : Ident}
    (kept : ∀ entry ∈ definitions, entry.1 = identifier → keep entry = true) :
    definitionMap (definitions.filter keep) identifier = definitionMap definitions identifier := by
  induction definitions with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      have restKept := fun entry member => kept entry (List.mem_cons_of_mem _ member)
      rw [List.filter_cons]
      split
      · rw [definitionMap_cons, definitionMap_cons, inductionHypothesis restKept]
      · next dropped =>
          have other : identifier ≠ entry.1 := fun same =>
            dropped (kept entry List.mem_cons_self same.symm)
          rw [definitionMap_cons, inductionHypothesis restKept]
          simp [other]

/-- CompCert 3.18's `link_prog_merge` (common/Linking.v:268), the function that
`PTree.combine` applies at every name of two definition maps: the definition of the one map that
defines the name, or the link of the two definitions (`GlobDef.link?`) when both do. -/
noncomputable def combineDefinitions : Option GlobDef → Option GlobDef → Option GlobDef
  | none, second => second
  | first, none => first
  | some first, some second => first.link? second

/-- The entry that the link with a program of definitions `definitions` gives the entry `entry` of
the first program: its definition linked (`GlobDef.link?`) with the definition at its name in the
definition map of `definitions` (`definitionMap`, CompCert's `prog_defmap`), or kept when
`definitions` does not define the name or the two do not link. -/
noncomputable def linkEntry (definitions : List (Ident × GlobDef)) (entry : Ident × GlobDef) :
    Ident × GlobDef :=
  (entry.1, ((definitionMap definitions entry.1).bind entry.2.link?).getD entry.2)

/-- The global definition `definition` declares the internal function `function`: it is an
external function of kind `EF_external` whose argument types are the parameter types of
`function`, whose result type is its return type and whose calling convention is its calling
convention. CompCert's `link_fundef` does not compare these types when it links such a declaration
with an internal definition (it compares them only between two external declarations); a call
through the declaration's type reaches the internal function only when they agree, since
`Step.call` compares the type of the called function with the type of the call. -/
def GlobDef.DeclaresFunction : GlobDef → Function → Prop
  | .function (.external (.external _ _) arguments result convention), target =>
      arguments = target.parameters.map Prod.snd ∧ result = target.returnType ∧
        convention = target.callingConvention
  | _, _ => False

/-- A definition that declares a function is an `EF_external` declaration. -/
theorem GlobDef.DeclaresFunction.isExternalDeclaration {definition : GlobDef}
    {function : Function} (declares : definition.DeclaresFunction function) :
    definition.isExternalDeclaration = true := by
  unfold DeclaresFunction at declares
  split at declares
  · rfl
  · exact declares.elim

/-- `linkEntry` keeps the name of the entry. -/
@[simp]
theorem linkEntry_fst (definitions : List (Ident × GlobDef)) (entry : Ident × GlobDef) :
    (linkEntry definitions entry).1 = entry.1 :=
  rfl

/-- `linkEntry` keeps an entry whose definition every link keeps. -/
theorem linkEntry_of_link?_getD {definitions : List (Ident × GlobDef)}
    {entry : Ident × GlobDef} (kept : ∀ other, (entry.2.link? other).getD entry.2 = entry.2) :
    linkEntry definitions entry = entry := by
  unfold linkEntry
  cases definitionMap definitions entry.1 with
  | none => rfl
  | some definition =>
      show (entry.1, (entry.2.link? definition).getD entry.2) = entry
      rw [kept]

/-- `linkEntry` replaces an `EF_external` declaration by the internal function that the definition
map of the other program has at its name. -/
theorem linkEntry_of_isExternalDeclaration {definitions : List (Ident × GlobDef)}
    {entry : Ident × GlobDef} (declaration : entry.2.isExternalDeclaration = true)
    {function : Function}
    (found : definitionMap definitions entry.1 = some (.function (.internal function))) :
    linkEntry definitions entry = (entry.1, .function (.internal function)) := by
  unfold linkEntry
  rw [found]
  show (entry.1, (entry.2.link? _).getD entry.2) = _
  rw [GlobDef.link?_of_isExternalDeclaration declaration]
  rfl

/-- CompCert 3.18's conditions for the link of `first` and `second` (`Ctypes.link_program`,
cfrontend/Ctypes.v:1857) to succeed, for all programs: the `main`s are equal; at every name at
which the definition maps of both programs (`definitionMap`, CompCert's `prog_defmap`, the last
definition of a repeated name) have a definition, the name is public in both and the two
definitions link (`PTree_Properties.for_all` of `link_prog_check`, common/Linking.v:260); and
every composite definition of `first` equals every composite definition of `second` with its name
(`check_compat_composite`, cfrontend/Ctypes.v:1598). CompCert's composite environment of the link
builds whenever those of `first` and `second` do (`link_build_composite_env`), so for programs
whose composite environments build CompCert's `link_program` succeeds exactly when `Linkable`
holds. -/
structure ProgramInput.Linkable (first second : ProgramInput) : Prop where
  main_eq : first.main = second.main
  definitions :
    ∀ identifier definition definition',
      definitionMap first.definitions identifier = some definition →
        definitionMap second.definitions identifier = some definition' →
          identifier ∈ first.publicNames ∧ identifier ∈ second.publicNames ∧
            (definition.link? definition').isSome
  compositeTypes :
    ∀ composite ∈ first.compositeTypes, ∀ composite' ∈ second.compositeTypes,
      composite'.name = composite.name → composite = composite'

/--
The merge of the programs `first` and `second`, the result of their in-place link when it
succeeds: the definitions of `first`, in order, with each one linked with the definition of
`second` at its name in the definition map of `second` (`linkEntry`), then the definitions of
`second` whose names `first` does not define; the composite types of `first` and those of
`second` that `first` does not name (CompCert's `link_composite_defs`); the public names of both;
the `main` of `first`. On a name whose definitions do not link it keeps the definition of `first`,
and on a composite name it keeps the composite of `first`, where the link fails. CompCert's link
has the definition map of the merge on linkable programs (`definitionMap_merge`) but lists its
definitions in the order of `PTree.elements`, one per name.
-/
noncomputable def ProgramInput.merge (first second : ProgramInput) : ProgramInput where
  compositeTypes :=
    first.compositeTypes ++ second.compositeTypes.filter fun composite =>
      composite.name ∉ first.compositeTypes.map CompositeDefinition.name
  definitions :=
    first.definitions.map (linkEntry second.definitions) ++
      second.definitions.filter fun entry => entry.1 ∉ first.definitions.map Prod.fst
  publicNames := first.publicNames ++ second.publicNames
  main := first.main

/-- Merging two duplicate-free definition lists preserves distinct global names. -/
theorem ProgramInput.merge_names_nodup {first second : ProgramInput}
    (left : (first.definitions.map Prod.fst).Nodup)
    (right : (second.definitions.map Prod.fst).Nodup) :
    ((first.merge second).definitions.map Prod.fst).Nodup := by
  simp only [merge, List.map_append, List.map_map, Function.comp_def, linkEntry_fst,
    List.nodup_append]
  refine ⟨left, (List.filter_sublist.map Prod.fst).nodup right, ?_⟩
  intro name named other kept equal
  obtain ⟨entry, entryKept, rfl⟩ := List.mem_map.mp kept
  exact (of_decide_eq_true (List.mem_filter.mp entryKept).2) (equal ▸ named)

/-- An internal definition on the left remains in the merged program at its original identifier. -/
theorem ProgramInput.internal_mem_merge {first second : ProgramInput} {entry : Ident × GlobDef}
    (member : entry ∈ first.definitions) (internal : entry.2.isInternal = true) :
    entry ∈ (first.merge second).definitions := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨entry, member, linkEntry_of_link?_getD (GlobDef.link?_getD_of_isInternal internal)⟩

/-- **The merge has the definition map of CompCert's link.** When `first` and `second` are
`Linkable`, the definition map of their merge (`definitionMap`, CompCert's `prog_defmap`) is at
every name `combineDefinitions` (CompCert's `link_prog_merge`) of the definition maps of `first`
and `second`: the definition map `PTree.combine link_prog_merge` that CompCert's `link_prog`
lists by `PTree.elements`, and so the definition map of CompCert's linked program
(`prog_defmap_elements`, common/Linking.v:316). -/
theorem ProgramInput.definitionMap_merge {first second : ProgramInput}
    (linkable : first.Linkable second) (identifier : Ident) :
    definitionMap (first.merge second).definitions identifier =
      combineDefinitions (definitionMap first.definitions identifier)
        (definitionMap second.definitions identifier) := by
  have linked : definitionMap (first.definitions.map (linkEntry second.definitions)) identifier =
      (definitionMap first.definitions identifier).map fun definition =>
        ((definitionMap second.definitions identifier).bind definition.link?).getD definition :=
    definitionMap_map
      (fun name definition =>
        ((definitionMap second.definitions name).bind definition.link?).getD definition)
      first.definitions identifier
  rw [show (first.merge second).definitions =
      first.definitions.map (linkEntry second.definitions) ++
        second.definitions.filter (fun entry => entry.1 ∉ first.definitions.map Prod.fst) from rfl,
    definitionMap_append, linked]
  cases found : definitionMap first.definitions identifier with
  | none =>
      have absent := definitionMap_eq_none_iff.mp found
      rw [definitionMap_filter fun entry _ named => by subst named; exact decide_eq_true absent]
      simp [combineDefinitions]
  | some definition =>
      have named : identifier ∈ first.definitions.map Prod.fst :=
        Classical.not_not.mp fun absent => by
          rw [definitionMap_eq_none_iff.mpr absent] at found
          cases found
      have outside : definitionMap (second.definitions.filter
          fun entry => entry.1 ∉ first.definitions.map Prod.fst) identifier = none := by
        rw [definitionMap_eq_none_iff]
        intro mem
        obtain ⟨entry, member, rfl⟩ := List.mem_map.mp mem
        exact of_decide_eq_true (List.mem_filter.mp member).2 named
      rw [outside, Option.none_or, Option.map_some]
      cases found' : definitionMap second.definitions identifier with
      | none => rfl
      | some definition' =>
          obtain ⟨linkedDefinition, linkedFound⟩ := Option.isSome_iff_exists.mp
            (linkable.definitions identifier definition definition' found found').2.2
          simp [combineDefinitions, linkedFound]

open Classical in
/-- The in-place link of the programs `first` and `second`: their merge when they are `Linkable`,
and `none` otherwise. It succeeds exactly when CompCert 3.18's link (`Ctypes.link_program` over
`Linking.link_prog`) does, for programs whose composite environments build, and its result has
the public names, `main`, composite types and definition map of CompCert's
(`definitionMap_merge`), but it is not CompCert's link: it keeps the definitions of `first` in
their order, then those of `second`, where CompCert lists one definition per name in the order of
`PTree.elements`, so the global environments of the two number the blocks differently. -/
noncomputable def ProgramInput.linkInPlace? (first second : ProgramInput) : Option ProgramInput :=
  if first.Linkable second then some (first.merge second) else none

/-- The in-place link succeeds exactly on linkable programs, with their merge. -/
theorem ProgramInput.linkInPlace?_eq_some_iff {first second linked : ProgramInput} :
    first.linkInPlace? second = some linked ↔
      first.Linkable second ∧ first.merge second = linked := by
  unfold linkInPlace?
  split <;> simp_all

/-- The in-place link fails exactly on programs that are not linkable. -/
theorem ProgramInput.linkInPlace?_eq_none_iff {first second : ProgramInput} :
    first.linkInPlace? second = none ↔ ¬ first.Linkable second := by
  unfold linkInPlace?
  split <;> simp_all

/-- **Two programs that both define a name that the first does not make public are not
linkable** (`link_prog_check` requires the name to be public in both, as for every `static`
definition of a C file), so CompCert does not link them and their in-place link fails
(`linkInPlace?_eq_none_iff`). -/
theorem ProgramInput.not_linkable_of_private {first second : ProgramInput} {identifier : Ident}
    (inFirst : (first.definitions.lookup identifier).isSome)
    (inSecond : (second.definitions.lookup identifier).isSome)
    (notPublic : identifier ∉ first.publicNames) :
    ¬ first.Linkable second := by
  intro linkable
  have defined : ∀ {definitions : List (Ident × GlobDef)},
      (definitions.lookup identifier).isSome → (definitionMap definitions identifier).isSome := by
    intro definitions found
    rw [Option.isSome_iff_ne_none, ne_eq, definitionMap_eq_none_iff, Classical.not_not]
    obtain ⟨pair, member, same⟩ := List.lookup_isSome_iff.mp found
    rw [beq_iff_eq.mp same]
    exact List.mem_map_of_mem member
  obtain ⟨definition, found⟩ := Option.isSome_iff_exists.mp (defined inFirst)
  obtain ⟨definition', found'⟩ := Option.isSome_iff_exists.mp (defined inSecond)
  exact notPublic (linkable.definitions identifier definition definition' found found').1

open CertiLean.Source.Claim (typeBeq typesBeq eq_of_typeBeq)

/-- Lists are equal when `test` holds of the elements at each position and `test` implies
equality (`List.isEqv`). -/
theorem _root_.List.eq_of_isEqv {α : Type _} {test : α → α → Bool}
    (sound : ∀ {first second}, test first second = true → first = second) :
    ∀ {first second : List α}, first.isEqv second test = true → first = second
  | [], [], _ => rfl
  | _ :: _, _ :: _, check => by
      simp only [List.isEqv, Bool.and_eq_true] at check
      rw [sound check.1, List.eq_of_isEqv sound check.2]
  | [], _ :: _, check | _ :: _, [], check => by simp [List.isEqv] at check

/-- A list is `List.isEqv` to itself under a reflexive test. -/
theorem _root_.List.isEqv_self_of_reflexive {α : Type _} {test : α → α → Bool}
    (reflexive : ∀ element, test element element = true) :
    ∀ elements : List α, elements.isEqv elements test = true
  | [] => rfl
  | element :: elements => by
      simp [List.isEqv, reflexive, List.isEqv_self_of_reflexive reflexive elements]

/-- `typeBeq` is reflexive. -/
theorem typeBeq_self : ∀ type : CType, typeBeq type type = true := by
  intro type
  induction type using CType.rec (motive_2 := fun types => typesBeq types types = true) with
  | void => simp [typeBeq]
  | int => simp [typeBeq]
  | long => simp [typeBeq]
  | float => simp [typeBeq]
  | pointer _ _ ih => simp [typeBeq, ih]
  | array _ _ _ ih => simp [typeBeq, ih]
  | function _ _ _ ih ih' => simp [typeBeq, ih, ih']
  | struct => simp [typeBeq]
  | union => simp [typeBeq]
  | nil => simp [typesBeq]
  | cons _ _ ih ih' => simp [typesBeq, ih, ih']

deriving instance DecidableEq for ExternalType, LowType, MemoryChunk, Signature, StructOrUnion

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The derived decidable equality of external functions compares their names, texts and clobbered registers by
their UTF-8 bytes (`EmitC.Utf8.decEq`, which is `instDecidableEqString` by `EmitC.Utf8.decEq_eq`), so that a kernel
evaluation of a test of `Fundef.link?` or of an entry check does not decide `String.decEq`. -/
deriving instance DecidableEq for ExternalFunction

end ByteComparisons

/-- A test of `Fundef.link?` on two function definitions, with the types of two external
declarations compared by `typeBeq`: it accepts exactly the definitions that link
(`Fundef.isSome_link?_of_linkCheck`, `Fundef.linkCheck_of_isSome_link?`). -/
def Fundef.linkCheck : Fundef → Fundef → Bool
  | .internal _, .internal _ => false
  | .external function arguments result convention,
      .external function' arguments' result' convention' =>
      decide (function = function') && arguments.isEqv arguments' typeBeq &&
        typeBeq result result' && decide (convention = convention')
  | .internal _, .external (.external _ _) _ _ _ => true
  | .external (.external _ _) _ _ _, .internal _ => true
  | _, _ => false

/-- Two function definitions that `Fundef.linkCheck` accepts link. -/
theorem Fundef.isSome_link?_of_linkCheck {first second : Fundef}
    (check : first.linkCheck second = true) : (first.link? second).isSome := by
  unfold linkCheck at check
  split at check
  · exact absurd check Bool.false_ne_true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨rfl, arguments⟩, result⟩, rfl⟩ := check
    rw [List.eq_of_isEqv eq_of_typeBeq arguments, eq_of_typeBeq result]
    simp [link?]
  · rfl
  · rfl
  · exact absurd check Bool.false_ne_true

/-- A test of `GlobVar.link?` on two variables, with their types compared by `typeBeq`: it
accepts exactly the variables that link (`GlobVar.isSome_link?_of_linkCheck`,
`GlobVar.linkCheck_of_isSome_link?`). -/
def GlobVar.linkCheck (first second : GlobVar CType) : Bool :=
  typeBeq first.info second.info && first.readonly == second.readonly &&
    first.volatile == second.volatile &&
      (linkInitializers? first.initializers second.initializers).isSome

/-- Two variables that `GlobVar.linkCheck` accepts link. -/
theorem GlobVar.isSome_link?_of_linkCheck {first second : GlobVar CType}
    (check : first.linkCheck second = true) : (first.link? second).isSome := by
  simp only [linkCheck, Bool.and_eq_true, beq_iff_eq] at check
  unfold link?
  split
  · rw [Option.isSome_map]
    exact check.2
  · next different => exact absurd ⟨eq_of_typeBeq check.1.1.1, check.1.1.2, check.1.2⟩ different

/-- A test of `GlobDef.link?` on two global definitions: it accepts exactly the definitions that
link (`GlobDef.isSome_link?_of_linkCheck`, `GlobDef.linkCheck_of_isSome_link?`). -/
def GlobDef.linkCheck : GlobDef → GlobDef → Bool
  | .function first, .function second => first.linkCheck second
  | .variable first, .variable second => first.linkCheck second
  | _, _ => false

/-- Two global definitions that `GlobDef.linkCheck` accepts link. -/
theorem GlobDef.isSome_link?_of_linkCheck :
    ∀ {first second : GlobDef}, first.linkCheck second = true → (first.link? second).isSome
  | .function _, .function _, check => by
      simpa [link?] using Fundef.isSome_link?_of_linkCheck check
  | .variable _, .variable _, check => by
      simpa [link?] using GlobVar.isSome_link?_of_linkCheck check
  | .function _, .variable _, check | .variable _, .function _, check => by
      simp [linkCheck] at check

/-- `Fundef.linkCheck` accepts every two function definitions that link. -/
theorem Fundef.linkCheck_of_isSome_link? :
    ∀ {first second : Fundef}, (first.link? second).isSome → first.linkCheck second = true
  | .internal _, .internal _, linked => by simp [link?] at linked
  | .external function arguments result convention,
      .external function' arguments' result' convention', linked => by
      simp only [link?] at linked
      split at linked
      · next same =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := same
          simp [linkCheck, List.isEqv_self_of_reflexive typeBeq_self, typeBeq_self]
      · simp at linked
  | .internal _, .external kind _ _ _, linked
  | .external kind _ _ _, .internal _, linked => by
      cases kind <;> first | rfl | simp [link?] at linked

/-- `GlobVar.linkCheck` accepts every two variables that link. -/
theorem GlobVar.linkCheck_of_isSome_link? {first second : GlobVar CType}
    (linked : (first.link? second).isSome) : first.linkCheck second = true := by
  unfold link? at linked
  split at linked
  · next same =>
      obtain ⟨info, readonly, volatile⟩ := same
      rw [Option.isSome_map] at linked
      simp [linkCheck, info, readonly, volatile, typeBeq_self, linked]
  · simp at linked

/-- `GlobDef.linkCheck` accepts every two global definitions that link. -/
theorem GlobDef.linkCheck_of_isSome_link? :
    ∀ {first second : GlobDef}, (first.link? second).isSome → first.linkCheck second = true
  | .function _, .function _, linked => by
      simp only [link?, Option.isSome_map] at linked
      exact Fundef.linkCheck_of_isSome_link? linked
  | .variable _, .variable _, linked => by
      simp only [link?, Option.isSome_map] at linked
      exact GlobVar.linkCheck_of_isSome_link? linked
  | .function _, .variable _, linked | .variable _, .function _, linked => by
      simp [link?] at linked

/-- A test that the link of the definition `definition` with the definition `other` keeps
`definition`: it accepts every pair except an `EF_external` declaration with an internal function,
which replaces it, and, of two variables, accepts only those where `other` has no initializers (an
`extern` variable). The link keeps every `definition` it accepts
(`GlobDef.link?_getD_of_keepCheck`). -/
def GlobDef.keepCheck : GlobDef → GlobDef → Bool
  | .variable _, .variable other => other.initializers.isEmpty
  | definition, other => !(definition.isExternalDeclaration && other.isInternal)

/-- The link of a definition with another that `GlobDef.keepCheck` accepts keeps the definition. -/
theorem GlobDef.link?_getD_of_keepCheck :
    ∀ {definition other : GlobDef}, definition.keepCheck other = true →
      (definition.link? other).getD definition = definition
  | .function (.internal _), other, _ => link?_getD_of_isInternal rfl other
  | .function (.external kind _ _ _), .function (.internal _), check => by
      cases kind <;> first | rfl | simp [keepCheck, isExternalDeclaration, isInternal] at check
  | .function (.external _ _ _ _), .function (.external _ _ _ _), _ => by
      simp only [link?, Fundef.link?]
      split <;> rfl
  | .function _, .variable _, _ => rfl
  | .variable _, .function _, _ => rfl
  | .variable ⟨info, initializers, readonly, volatile⟩, .variable second, check => by
      have empty : second.initializers = [] := List.isEmpty_iff.mp check
      have kept : linkInitializers? initializers second.initializers = some initializers := by
        rw [empty]
        cases initializers <;> rfl
      simp only [link?, GlobVar.link?, kept]
      split <;> rfl

/-- **`GlobDef.keepCheck` is not complete.** An initialized variable links with a common variable
(a single `space`) of its size and of the same type and flags to itself, which `keepCheck`
rejects, since the second variable has initializers. -/
theorem GlobDef.exists_link?_eq_self_keepCheck_eq_false :
    ∃ definition other : GlobDef, definition.link? other = some definition ∧
      definition.keepCheck other = false := by
  refine ⟨.variable ⟨.void, [.int8 0], false, false⟩, .variable ⟨.void, [.space 1], false, false⟩,
    ?_, rfl⟩
  simp [link?, GlobVar.link?, linkInitializers?, Concrete.Global.initDataListSize,
    Concrete.Global.initDataSize]

/-- Member equality by `typeBeq` on the types of plain members. -/
def Member.beq : Member → Member → Bool
  | .plain name type, .plain name' type' => decide (name = name') && typeBeq type type'
  | .bitfield name size signedness attr width padding,
      .bitfield name' size' signedness' attr' width' padding' =>
      decide (name = name' ∧ size = size' ∧ signedness = signedness' ∧ attr = attr' ∧
        width = width' ∧ padding = padding')
  | _, _ => false

/-- `Member.beq` implies equality. -/
theorem Member.eq_of_beq :
    ∀ {member member' : Member}, member.beq member' = true → member = member'
  | .plain _ _, .plain _ _, check => by
      simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at check
      rw [check.1, eq_of_typeBeq check.2]
  | .bitfield .., .bitfield .., check => by
      simp only [beq, decide_eq_true_eq] at check
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := check
      rfl
  | .plain _ _, .bitfield .., check | .bitfield .., .plain _ _, check => by simp [beq] at check

/-- `Member.beq` is reflexive. -/
theorem Member.beq_self : ∀ member : Member, member.beq member = true
  | .plain _ _ => by simp [beq, typeBeq_self]
  | .bitfield .. => by simp [beq]

/-- Composite equality by `Member.beq` on the members. -/
def CompositeDefinition.beq (composite composite' : CompositeDefinition) : Bool :=
  decide (composite.name = composite'.name ∧ composite.kind = composite'.kind ∧
    composite.attr = composite'.attr) && composite.members.isEqv composite'.members Member.beq

/-- `CompositeDefinition.beq` implies equality. -/
theorem CompositeDefinition.eq_of_beq {composite composite' : CompositeDefinition}
    (check : composite.beq composite' = true) : composite = composite' := by
  obtain ⟨name, kind, members, attr⟩ := composite
  obtain ⟨name', kind', members', attr'⟩ := composite'
  simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨rfl, rfl, rfl⟩, members⟩ := check
  rw [List.eq_of_isEqv Member.eq_of_beq members]

/-- `CompositeDefinition.beq` is reflexive. -/
theorem CompositeDefinition.beq_self (composite : CompositeDefinition) :
    composite.beq composite = true := by
  simp [beq, List.isEqv_self_of_reflexive Member.beq_self]

/-- A lookup table keyed by identifier number, with the last definition at each name first. -/
def numberedDefinitions (definitions : List (Ident × GlobDef)) : List (Nat × GlobDef) :=
  (definitions.map fun entry => (entry.1.toNat, entry.2)).reverse

/-- Numeric lookup preserves CompCert's definition map even when a name occurs twice. -/
theorem lookup_numberedDefinitions (definitions : List (Ident × GlobDef))
    (identifier : Ident) :
    (numberedDefinitions definitions).lookup identifier.toNat = definitionMap definitions identifier := by
  induction definitions with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
    simp only [numberedDefinitions, List.map_cons, List.reverse_cons, List.lookup_append,
      List.lookup_cons, List.lookup_nil, definitionMap_cons, ← inductionHypothesis]
    by_cases equal : identifier = entry.1
    · simp [equal]
    · have different : identifier.toNat ≠ entry.1.toNat := fun same =>
        equal (Positive.toNat_injective same)
      simp [equal, beq_eq_false_iff_ne.mpr different]

private theorem mem_numberedNames (names : List Ident) (identifier : Ident) :
    identifier.toNat ∈ names.map Positive.toNat ↔ identifier ∈ names := by
  constructor
  · intro member
    obtain ⟨other, present, same⟩ := List.mem_map.mp member
    exact Positive.toNat_injective same ▸ present
  · exact fun present => List.mem_map.mpr ⟨identifier, present, rfl⟩

/-- A test of CompCert 3.18's linkability, which accepts exactly the linkable programs
(`ProgramInput.linkableCheck_eq_true_iff`): the `main`s are equal; at every name of `first` at
which the definition maps of both programs have a definition, the name is public in both and
`GlobDef.linkCheck` accepts the two definitions; two
composite definitions of one name are equal by `CompositeDefinition.beq`. Look up identifiers
by their natural numbers, in reverse definition order so the last definition of each name wins. -/
def ProgramInput.linkableCheck (first second : ProgramInput) : Bool :=
  let left := numberedDefinitions first.definitions
  let right := numberedDefinitions second.definitions
  let leftNames := first.publicNames.map Positive.toNat
  let rightNames := second.publicNames.map Positive.toNat
  decide (first.main = second.main) &&
    (first.definitions.map Prod.fst).all (fun identifier =>
      match left.lookup identifier.toNat, right.lookup identifier.toNat with
      | some definition, some definition' =>
          decide (identifier.toNat ∈ leftNames) && decide (identifier.toNat ∈ rightNames) &&
            definition.linkCheck definition'
      | _, _ => true) &&
    first.compositeTypes.all fun composite => second.compositeTypes.all fun composite' =>
      !decide (composite'.name = composite.name) || composite.beq composite'

/-- **Programs that `linkableCheck` accepts are linkable.** -/
theorem ProgramInput.linkable_of_linkableCheck {first second : ProgramInput}
    (check : first.linkableCheck second = true) : first.Linkable second := by
  simp only [linkableCheck, lookup_numberedDefinitions, mem_numberedNames, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at check
  obtain ⟨⟨main, definitions⟩, composites⟩ := check
  refine ⟨main, fun identifier definition definition' found found' => ?_, ?_⟩
  · have named : identifier ∈ first.definitions.map Prod.fst :=
      Classical.not_not.mp fun absent => by
        rw [definitionMap_eq_none_iff.mpr absent] at found
        cases found
    have accepted := definitions identifier named
    rw [found, found'] at accepted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨accepted.1.1, accepted.1.2, GlobDef.isSome_link?_of_linkCheck accepted.2⟩
  · intro composite member composite' member' named
    have accepted := composites composite member composite' member'
    simp only [named, decide_true, Bool.not_true, Bool.false_or] at accepted
    exact CompositeDefinition.eq_of_beq accepted

/-- **`linkableCheck` accepts every two linkable programs.** -/
theorem ProgramInput.linkableCheck_of_linkable {first second : ProgramInput}
    (linkable : first.Linkable second) : first.linkableCheck second = true := by
  simp only [linkableCheck, lookup_numberedDefinitions, mem_numberedNames, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨linkable.main_eq, fun identifier _ => ?_⟩, fun composite member composite' member' => ?_⟩
  · split
    · next definition definition' found found' =>
        obtain ⟨publicFirst, publicSecond, linked⟩ :=
          linkable.definitions identifier definition definition' found found'
        simp [publicFirst, publicSecond, GlobDef.linkCheck_of_isSome_link? linked]
    · rfl
  · by_cases named : composite'.name = composite.name
    · rw [linkable.compositeTypes composite member composite' member' named]
      simp [CompositeDefinition.beq_self]
    · simp [named]

/-- **`linkableCheck` decides CompCert 3.18's linkability.** -/
theorem ProgramInput.linkableCheck_eq_true_iff {first second : ProgramInput} :
    first.linkableCheck second = true ↔ first.Linkable second :=
  ⟨linkable_of_linkableCheck, linkableCheck_of_linkable⟩

/-- The in-place link of programs that `linkableCheck` accepts is their merge. -/
theorem ProgramInput.linkInPlace?_eq_some_of_linkableCheck {first second : ProgramInput}
    (check : first.linkableCheck second = true) :
    first.linkInPlace? second = some (first.merge second) :=
  linkInPlace?_eq_some_iff.mpr ⟨linkable_of_linkableCheck check, rfl⟩

/-- A test that the link with `second` keeps every definition of `first`: `GlobDef.keepCheck`
accepts each definition of `first` with the definition of `second` at its name. When it holds,
`linkEntry` keeps every definition of `first` (`ProgramInput.linkEntry_eq_of_keepCheck`). -/
def ProgramInput.keepCheck (first second : ProgramInput) : Bool :=
  first.definitions.all fun entry => match definitionMap second.definitions entry.1 with
    | some other => entry.2.keepCheck other
    | none => true

/-- **When `keepCheck` accepts two programs, `linkEntry` keeps every definition of the first**,
the premise of `ModuleCertified.ofLinkInPlace`. -/
theorem ProgramInput.linkEntry_eq_of_keepCheck {first second : ProgramInput}
    (check : first.keepCheck second = true) :
    ∀ entry ∈ first.definitions, linkEntry second.definitions entry = entry := by
  intro entry member
  have kept := List.all_eq_true.mp check entry member
  unfold linkEntry
  revert kept
  cases definitionMap second.definitions entry.1 with
  | none => intro _; rfl
  | some other =>
      intro kept
      show (entry.1, (entry.2.link? other).getD entry.2) = entry
      rw [GlobDef.link?_getD_of_keepCheck kept]

/-- The function that a link with the internal functions `imports` makes of a function: an
external function to which `imports` assigns an internal function is that function, and every other
function is kept. -/
def Fundef.resolveImport (imports : Fundef → Option Function) : Fundef → Fundef
  | .internal function => .internal function
  | function@(.external ..) =>
      match imports function with
      | some definition => .internal definition
      | none => function

/-- The function that a link with `imports` makes of an external function is the external
function, when `imports` assigns it none, or the internal function that `imports` assigns it. -/
theorem Fundef.resolveImport_external (imports : Fundef → Option Function)
    (external : ExternalFunction) (arguments : List CType) (result : CType)
    (callingConvention : CallingConvention) :
    (imports (.external external arguments result callingConvention) = none ∧
        (Fundef.external external arguments result callingConvention).resolveImport imports =
          .external external arguments result callingConvention) ∨
      ∃ function, imports (.external external arguments result callingConvention) = some function ∧
        (Fundef.external external arguments result callingConvention).resolveImport imports =
          .internal function := by
  cases assigned : imports (.external external arguments result callingConvention) with
  | none => exact .inl ⟨rfl, by simp only [resolveImport, assigned]⟩
  | some function => exact .inr ⟨function, rfl, by simp only [resolveImport, assigned]⟩

end CertiLean.CompCert.V318.Clight

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The environment `second` resolves the environment `first`: the same symbols and next block,
and the definition of `first` at every block whose definition every link keeps
(`Clight.GlobDef.link?_getD_of_isInternal`). -/
structure Environment.Resolves (first second : Environment) : Prop where
  findSymbol_eq : ∀ identifier, second.findSymbol identifier = first.findSymbol identifier
  nextBlock_eq : second.nextBlock = first.nextBlock
  findDefinition_eq :
    ∀ block definition, first.findDefinition block = some definition →
      (∀ other, (definition.link? other).getD definition = definition) →
        second.findDefinition block = some definition

/-- Two environments without globals resolve each other, whatever their public names. -/
theorem Environment.Resolves.empty (publicNames others : List Clight.Ident) :
    (empty publicNames).Resolves (empty others) where
  findSymbol_eq _ := rfl
  nextBlock_eq := rfl
  findDefinition_eq _ _ found := by simp at found

/-- Adding an entry to `first` and its link (`Clight.linkEntry`) to `second` keeps `Resolves`. -/
theorem Environment.Resolves.add {first second : Environment} (resolves : first.Resolves second)
    (definitions : List (Clight.Ident × Clight.GlobDef)) (entry : Clight.Ident × Clight.GlobDef) :
    (first.add entry).Resolves (second.add (Clight.linkEntry definitions entry)) where
  findSymbol_eq identifier := by
    by_cases same : identifier = entry.1
    · subst same
      have self := add_findSymbol_self second (Clight.linkEntry definitions entry)
      rw [Clight.linkEntry_fst] at self
      rw [self, add_findSymbol_self, resolves.nextBlock_eq]
    · rw [add_findSymbol_of_ne _ _ _ (by rwa [Clight.linkEntry_fst]),
        add_findSymbol_of_ne _ _ _ same, resolves.findSymbol_eq]
  nextBlock_eq := by rw [add_nextBlock, add_nextBlock, resolves.nextBlock_eq]
  findDefinition_eq block definition found kept := by
    by_cases next : block = first.nextBlock
    · subst next
      rw [add_findDefinition_self] at found
      cases found
      rw [Clight.linkEntry_of_link?_getD kept, ← resolves.nextBlock_eq, add_findDefinition_self]
    · rw [add_findDefinition_of_ne _ _ _ next] at found
      rw [add_findDefinition_of_ne _ _ _ (resolves.nextBlock_eq ▸ next)]
      exact resolves.findDefinition_eq block definition found kept

/-- Folding the entries `entries` into `first` and their links into `second` keeps `Resolves`. -/
theorem Environment.Resolves.foldl {first second : Environment} (resolves : first.Resolves second)
    (definitions entries : List (Clight.Ident × Clight.GlobDef)) :
    (entries.foldl Environment.add first).Resolves
      ((entries.map (Clight.linkEntry definitions)).foldl Environment.add second) := by
  induction entries generalizing first second with
  | nil => exact resolves
  | cons entry rest inductionHypothesis =>
      exact inductionHypothesis (resolves.add definitions entry)

/-- Folding definitions keeps every definition block below the next block. -/
theorem DefinitionsBelowFrontier.foldl {environment : Environment}
    (invariant : DefinitionsBelowFrontier environment)
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    DefinitionsBelowFrontier (definitions.foldl Environment.add environment) := by
  induction definitions generalizing environment with
  | nil => exact invariant
  | cons entry rest inductionHypothesis => exact inductionHypothesis (invariant.add entry)

/-- The environment of the linked definitions of `first`, the part of the merge before the
definitions of `second`, resolves the environment of `first`. -/
theorem resolves_merge (first second : Clight.ProgramInput) :
    (ofProgram first).Resolves
      ((first.definitions.map (Clight.linkEntry second.definitions)).foldl Environment.add
        (empty (first.merge second).publicNames)) :=
  (Environment.Resolves.empty _ _).foldl second.definitions first.definitions

/-- The global environment of the merge of `first` and `second` is that of the linked definitions
of `first` with the definitions of `second` that `first` does not name added. -/
theorem ofProgram_merge (first second : Clight.ProgramInput) :
    ofProgram (first.merge second) =
      (second.definitions.filter fun entry => entry.1 ∉ first.definitions.map Prod.fst).foldl
        Environment.add
        ((first.definitions.map (Clight.linkEntry second.definitions)).foldl Environment.add
          (empty (first.merge second).publicNames)) :=
  List.foldl_append ..

/-- **The merge keeps the symbols of the first program.** Every symbol of `first` has its block of
`first` in the global environment of `first.merge second`. -/
theorem ofProgram_merge_findSymbol {first second : Clight.ProgramInput}
    {identifier : Clight.Ident} {block : Block}
    (found : (ofProgram first).findSymbol identifier = some block) :
    (ofProgram (first.merge second)).findSymbol identifier = some block := by
  have named : identifier ∈ first.definitions.map Prod.fst :=
    foldl_findSymbol_some_implies_name_mem _ _ identifier block rfl found
  rw [ofProgram_merge, foldl_findSymbol_of_name_not_mem _ _ identifier fun mem => by
      obtain ⟨entry, entryMem, rfl⟩ := List.mem_map.mp mem
      exact (of_decide_eq_true (List.mem_filter.mp entryMem).2) named,
    (resolves_merge first second).findSymbol_eq, found]

/-- **The merge keeps the definitions of the first program that every link keeps.** Every block
of `first` whose definition every link keeps (an internal function,
`Clight.GlobDef.link?_getD_of_isInternal`) has that definition in the global environment of
`first.merge second`. -/
theorem ofProgram_merge_findDefinition {first second : Clight.ProgramInput} {block : Block}
    {definition : Clight.GlobDef} (found : (ofProgram first).findDefinition block = some definition)
    (kept : ∀ other, (definition.link? other).getD definition = definition) :
    (ofProgram (first.merge second)).findDefinition block = some definition := by
  have below : block.toNat < (ofProgram first).nextBlock.toNat :=
    (DefinitionsBelowFrontier.empty _).foldl first.definitions block definition found
  rw [ofProgram_merge, foldl_findDefinition_of_below _ _ block
    (by rwa [(resolves_merge first second).nextBlock_eq])]
  exact (resolves_merge first second).findDefinition_eq block definition found kept

/-- The merge resolves every internal function of the first program at its pointer. -/
theorem ofProgram_merge_findFunction {first second : Clight.ProgramInput} {value : Value}
    {function : Clight.Function}
    (found : (ofProgram first).findFunction value = some (.internal function)) :
    (ofProgram (first.merge second)).findFunction value = some (.internal function) := by
  unfold Environment.findFunction Environment.findFunctionPointer at found ⊢
  split at found
  · next block offset =>
      split at found
      · next zero =>
          rw [ite_eq_left zero]
          split at found
          · next definition resolved =>
              cases found
              rw [ofProgram_merge_findDefinition resolved
                (Clight.GlobDef.link?_getD_of_isInternal rfl)]
          · cases found
      · cases found
  · cases found

/-- **The merge resolves the definitions of the second program.** When the names of `second` are
distinct, every definition of `second` whose name `first` does not define resolves at the block
of its symbol in the global environment of `first.merge second`. -/
theorem ofProgram_merge_member {first second : Clight.ProgramInput}
    (namesNodup : (second.definitions.map Prod.fst).Nodup) {identifier : Clight.Ident}
    {definition : Clight.GlobDef} (member : (identifier, definition) ∈ second.definitions)
    (absent : identifier ∉ first.definitions.map Prod.fst) :
    ∃ block, (ofProgram (first.merge second)).findSymbol identifier = some block ∧
      (ofProgram (first.merge second)).findDefinition block = some definition := by
  rw [ofProgram_merge]
  refine foldl_member_resolution _
    ((DefinitionsBelowFrontier.empty _).foldl _)
    _ (namesNodup.sublist (List.filter_sublist.map Prod.fst)) identifier definition
    (List.mem_filter.mpr ⟨member, decide_eq_true absent⟩) ?_
  rw [(resolves_merge first second).findSymbol_eq]
  cases found : (ofProgram first).findSymbol identifier with
  | none => rfl
  | some block =>
      exact absurd (foldl_findSymbol_some_implies_name_mem _ _ identifier block rfl found) absent

/-- **The merge resolves an external declaration of the first program.** When `first`, whose
names are distinct, has an `EF_external` declaration at an identifier at which the definition map
of `second` (`Clight.definitionMap`) has an internal function, the global environment of the
merge has a block at that identifier that holds that function. -/
theorem ofProgram_merge_resolved {first second : Clight.ProgramInput}
    (namesNodup : (first.definitions.map Prod.fst).Nodup) {identifier : Clight.Ident}
    {definition : Clight.GlobDef} (member : (identifier, definition) ∈ first.definitions)
    (declaration : definition.isExternalDeclaration = true) {function : Clight.Function}
    (found :
      Clight.definitionMap second.definitions identifier = some (.function (.internal function))) :
    ∃ block, (ofProgram (first.merge second)).findSymbol identifier = some block ∧
      (ofProgram (first.merge second)).findDefinition block =
        some (.function (.internal function)) := by
  have resolved : Clight.linkEntry second.definitions (identifier, definition) =
      (identifier, .function (.internal function)) :=
    Clight.linkEntry_of_isExternalDeclaration declaration found
  have mappedNodup :
      ((first.definitions.map (Clight.linkEntry second.definitions)).map Prod.fst).Nodup := by
    simpa only [List.map_map, Function.comp_def, Clight.linkEntry_fst] using namesNodup
  obtain ⟨block, symbol, definitionFound⟩ := foldl_member_resolution _
    (DefinitionsBelowFrontier.empty (first.merge second).publicNames) _ mappedNodup identifier _
    (resolved ▸ List.mem_map_of_mem (f := Clight.linkEntry second.definitions) member)
    (empty_findSymbol _ _)
  have absent : identifier ∉ (second.definitions.filter
      fun entry => entry.1 ∉ first.definitions.map Prod.fst).map Prod.fst := by
    intro mem
    obtain ⟨entry, entryMember, named⟩ := List.mem_map.mp mem
    have outside := of_decide_eq_true (List.mem_filter.mp entryMember).2
    exact outside (named ▸ List.mem_map_of_mem (f := Prod.fst) member)
  rw [ofProgram_merge]
  refine ⟨block, ?_, ?_⟩
  · rw [foldl_findSymbol_of_name_not_mem _ _ _ absent]
    exact symbol
  · rw [foldl_findDefinition_of_below _ _ _
      ((DefinitionsBelowFrontier.empty _).foldl _ _ _ definitionFound)]
    exact definitionFound

/-- **The in-place link keeps the symbols of the first program.** When the in-place link of
`first` and `second` is `linked`, every symbol of `first` has its block of `first` in the global
environment of `linked` (not in that of CompCert's link, which numbers the blocks otherwise). -/
theorem ofProgram_linkInPlace_findSymbol {first second linked : Clight.ProgramInput}
    (link : first.linkInPlace? second = some linked) {identifier : Clight.Ident} {block : Block}
    (found : (ofProgram first).findSymbol identifier = some block) :
    (ofProgram linked).findSymbol identifier = some block := by
  obtain ⟨-, rfl⟩ := Clight.ProgramInput.linkInPlace?_eq_some_iff.mp link
  exact ofProgram_merge_findSymbol found

/-- When the in-place link of `first` and `second` is `linked`, the global environment of `linked`
resolves every internal function of `first` at its pointer. -/
theorem ofProgram_linkInPlace_findFunction {first second linked : Clight.ProgramInput}
    (link : first.linkInPlace? second = some linked) {value : Value} {function : Clight.Function}
    (found : (ofProgram first).findFunction value = some (.internal function)) :
    (ofProgram linked).findFunction value = some (.internal function) := by
  obtain ⟨-, rfl⟩ := Clight.ProgramInput.linkInPlace?_eq_some_iff.mp link
  exact ofProgram_merge_findFunction found

/-- **The in-place link resolves the definitions of the second program.** When the in-place link
of `first` and `second` is `linked` and the names of `second` are distinct, every definition of
`second` whose name `first` does not define resolves at the block of its symbol in the global
environment of `linked`. -/
theorem ofProgram_linkInPlace_member {first second linked : Clight.ProgramInput}
    (link : first.linkInPlace? second = some linked)
    (namesNodup : (second.definitions.map Prod.fst).Nodup) {identifier : Clight.Ident}
    {definition : Clight.GlobDef} (member : (identifier, definition) ∈ second.definitions)
    (absent : identifier ∉ first.definitions.map Prod.fst) :
    ∃ block, (ofProgram linked).findSymbol identifier = some block ∧
      (ofProgram linked).findDefinition block = some definition := by
  obtain ⟨-, rfl⟩ := Clight.ProgramInput.linkInPlace?_eq_some_iff.mp link
  exact ofProgram_merge_member namesNodup member absent

/-- **The in-place link resolves an external declaration of the first program.** When the
in-place link of `first`, whose names are distinct, and `second` is `linked`, and `first` has an
`EF_external` declaration at an identifier at which the definition map of `second` has an internal
function, the global environment of `linked` has a block at that identifier that holds that
function. -/
theorem ofProgram_linkInPlace_resolved {first second linked : Clight.ProgramInput}
    (link : first.linkInPlace? second = some linked)
    (namesNodup : (first.definitions.map Prod.fst).Nodup) {identifier : Clight.Ident}
    {definition : Clight.GlobDef} (member : (identifier, definition) ∈ first.definitions)
    (declaration : definition.isExternalDeclaration = true) {function : Clight.Function}
    (found :
      Clight.definitionMap second.definitions identifier = some (.function (.internal function))) :
    ∃ block, (ofProgram linked).findSymbol identifier = some block ∧
      (ofProgram linked).findDefinition block = some (.function (.internal function)) := by
  obtain ⟨-, rfl⟩ := Clight.ProgramInput.linkInPlace?_eq_some_iff.mp link
  exact ofProgram_merge_resolved namesNodup member declaration found

/-- The environment `second` holds the links of the definitions of `first`: the same next block,
and at every block of `first` the link with the definitions `definitions` (`Clight.linkEntry`) of
the definition of `first` under the name of a member of `members`. -/
private def LinksDefinitions (definitions members : List (Clight.Ident × Clight.GlobDef))
    (first second : Environment) : Prop :=
  second.nextBlock = first.nextBlock ∧
    ∀ block definition, first.findDefinition block = some definition →
      ∃ identifier, (identifier, definition) ∈ members ∧
        second.findDefinition block =
          some (Clight.linkEntry definitions (identifier, definition)).2

private theorem LinksDefinitions.add {definitions members : List (Clight.Ident × Clight.GlobDef)}
    {first second : Environment} (related : LinksDefinitions definitions members first second)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ members) :
    LinksDefinitions definitions members (first.add entry)
      (second.add (Clight.linkEntry definitions entry)) := by
  obtain ⟨next, linked⟩ := related
  refine ⟨by rw [add_nextBlock, add_nextBlock, next], fun block definition found => ?_⟩
  by_cases same : block = first.nextBlock
  · subst same
    rw [add_findDefinition_self] at found
    cases found
    refine ⟨entry.1, member, ?_⟩
    rw [← next, add_findDefinition_self]
  · rw [add_findDefinition_of_ne _ _ _ same] at found
    rw [add_findDefinition_of_ne _ _ _ (next ▸ same)]
    exact linked block definition found

private theorem LinksDefinitions.foldl {definitions members : List (Clight.Ident × Clight.GlobDef)}
    (entries : List (Clight.Ident × Clight.GlobDef)) (inside : ∀ entry ∈ entries, entry ∈ members) :
    ∀ {first second : Environment}, LinksDefinitions definitions members first second →
      LinksDefinitions definitions members (entries.foldl Environment.add first)
        ((entries.map (Clight.linkEntry definitions)).foldl Environment.add second) := by
  induction entries with
  | nil => exact fun related => related
  | cons entry rest ih =>
      exact fun related =>
        ih (fun other mem => inside other (List.mem_cons_of_mem _ mem))
          (related.add (inside entry List.mem_cons_self))

/-- **The merge holds the link of every definition of the first program.** Every block of the
global environment of `first` holds, in that of `first.merge second`, the link with the
definitions of `second` (`Clight.linkEntry`) of its definition under the name of a definition of
`first`. -/
theorem ofProgram_merge_findDefinition_linkEntry {first second : Clight.ProgramInput}
    {block : Block} {definition : Clight.GlobDef}
    (found : (ofProgram first).findDefinition block = some definition) :
    ∃ identifier, (identifier, definition) ∈ first.definitions ∧
      (ofProgram (first.merge second)).findDefinition block =
        some (Clight.linkEntry second.definitions (identifier, definition)).2 := by
  have related : LinksDefinitions second.definitions first.definitions (ofProgram first)
      ((first.definitions.map (Clight.linkEntry second.definitions)).foldl Environment.add
        (empty (first.merge second).publicNames)) :=
    LinksDefinitions.foldl first.definitions (fun _ mem => mem)
      ⟨rfl, fun _ _ absent => by simp at absent⟩
  have below : block.toNat < (ofProgram first).nextBlock.toNat :=
    (DefinitionsBelowFrontier.empty _).foldl first.definitions block definition found
  rw [ofProgram_merge, foldl_findDefinition_of_below _ _ block (by rwa [related.1])]
  exact related.2 block definition found

/-- **The merge holds the resolution of every function of the first program.** When the link with
the definitions of `second` (`Clight.linkEntry`) of each function definition of `first` is the
definition of the function's resolution by `resolve`, the global environment of
`first.merge second` has at the pointer of each function of `first` its resolution. -/
theorem ofProgram_merge_findFunction_of_linkEntry {first second : Clight.ProgramInput}
    {resolve : Clight.Fundef → Clight.Fundef}
    (linked : ∀ identifier function,
      (identifier, .function function) ∈ first.definitions →
        (Clight.linkEntry second.definitions (identifier, .function function)).2 =
          .function (resolve function))
    {value : Value} {function : Clight.Fundef}
    (found : (ofProgram first).findFunction value = some function) :
    (ofProgram (first.merge second)).findFunction value = some (resolve function) := by
  unfold Environment.findFunction Environment.findFunctionPointer at found ⊢
  split at found
  · next block offset =>
      split at found
      · next zero =>
          rw [ite_eq_left zero]
          split at found
          · next definition resolved =>
              cases found
              obtain ⟨identifier, member, linkedFound⟩ :=
                ofProgram_merge_findDefinition_linkEntry (second := second) resolved
              rw [linkedFound, linked identifier _ member]
          · cases found
      · cases found
  · cases found

/-- **The in-place link holds the resolution of every function of the first program.** When the
in-place link of `first` and `second` is `linked` and the link with the definitions of `second`
(`Clight.linkEntry`) of each function definition of `first` is the definition of the function's
resolution by `resolve`, the global environment of `linked` has at the pointer of each function
of `first` its resolution (`ofProgram_merge_findFunction_of_linkEntry`). -/
theorem ofProgram_linkInPlace_findFunction_of_linkEntry {first second linked : Clight.ProgramInput}
    (link : first.linkInPlace? second = some linked) {resolve : Clight.Fundef → Clight.Fundef}
    (linkedEntries : ∀ identifier function,
      (identifier, .function function) ∈ first.definitions →
        (Clight.linkEntry second.definitions (identifier, .function function)).2 =
          .function (resolve function))
    {value : Value} {function : Clight.Fundef}
    (found : (ofProgram first).findFunction value = some function) :
    (ofProgram linked).findFunction value = some (resolve function) := by
  obtain ⟨-, rfl⟩ := Clight.ProgramInput.linkInPlace?_eq_some_iff.mp link
  exact ofProgram_merge_findFunction_of_linkEntry linkedEntries found

/-- **The in-place link keeps the functions of the first program that the link leaves.** When
the in-place link of `first` and `second` is `linked` and the link with the definitions of
`second` leaves every entry of `first` (`Clight.linkEntry`: `second` does not define its name, or
the link of the two definitions is that of `first`), the global environment of `linked` resolves
every function of `first`, internal or external, at its pointer
(`ofProgram_linkInPlace_findFunction_of_linkEntry`). -/
theorem ofProgram_linkInPlace_findFunction_of_linkEntry_eq
    {first second linked : Clight.ProgramInput} (link : first.linkInPlace? second = some linked)
    (unchanged : ∀ entry ∈ first.definitions, Clight.linkEntry second.definitions entry = entry)
    {value : Value} {function : Clight.Fundef}
    (found : (ofProgram first).findFunction value = some function) :
    (ofProgram linked).findFunction value = some function :=
  ofProgram_linkInPlace_findFunction_of_linkEntry (resolve := id) link
    (fun _ _ member => by rw [unchanged _ member]; rfl) found

/-- Allocating the globals of an appended list allocates those of the first part, then those of
the second from the memory it leaves. -/
theorem allocateGlobals_append (environment : Environment) (memory : Memory.State)
    (first second : List (Clight.Ident × Clight.GlobDef)) :
    allocateGlobals environment memory (first ++ second) =
      (allocateGlobals environment memory first).bind fun allocated =>
        allocateGlobals environment allocated second := by
  induction first generalizing memory with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      simp only [List.cons_append, allocateGlobals]
      cases allocateGlobal environment memory entry with
      | none => rfl
      | some allocated => exact inductionHypothesis allocated

/-- **The merge allocates the globals of the first program as its initial memory does.** The
global environment of `first.merge second` holds every symbol of `first` at its block
(`ofProgram_merge_findSymbol`), so allocating the definitions of `first` in it from the empty
memory gives the initial memory of `first` (`allocateGlobals_relocate` at the identity). -/
theorem allocateGlobals_merge_first {first second : Clight.ProgramInput} {memory : Memory.State}
    (initial : initialMemory first = some memory) :
    allocateGlobals (ofProgram (first.merge second)) Memory.empty first.definitions =
      some memory := by
  have allocating :
      allocateGlobals (ofProgram first) Memory.empty first.definitions = some memory := initial
  obtain ⟨allocated, relocatedAllocating, relocates⟩ :=
    allocateGlobals_relocate (blocks := id) (fun _ _ found => ofProgram_merge_findSymbol found)
      first.definitions (Memory.State.Relocates.refl Memory.empty) allocating
  rw [relocatedAllocating, relocates.eq_of_id]

/-- **The initial memory of a merge that keeps the first program.** When `keepCheck` accepts the
link (it keeps every definition of `first`), the initial memory of `first.merge second` is the
initial memory of `first` with the definitions of `second` that `first` does not name allocated
after it, in the global environment of the merge. -/
theorem initialMemory_merge {first second : Clight.ProgramInput}
    (check : first.keepCheck second = true) {memory : Memory.State}
    (initial : initialMemory first = some memory) :
    initialMemory (first.merge second) =
      allocateGlobals (ofProgram (first.merge second)) memory
        (second.definitions.filter fun entry => entry.1 ∉ first.definitions.map Prod.fst) := by
  have kept : first.definitions.map (Clight.linkEntry second.definitions) = first.definitions :=
    (List.map_congr_left (Clight.ProgramInput.linkEntry_eq_of_keepCheck check)).trans
      (List.map_id _)
  show allocateGlobals (ofProgram (first.merge second)) Memory.empty
      (first.definitions.map (Clight.linkEntry second.definitions) ++
        second.definitions.filter fun entry => entry.1 ∉ first.definitions.map Prod.fst) = _
  rw [kept, allocateGlobals_append, allocateGlobals_merge_first initial]
  rfl

/-- The symbols of an environment are below its next block and name pairwise distinct blocks
(instance: `ofProgram_symbolsDistinct`). -/
structure Environment.SymbolsDistinct (environment : Environment) : Prop where
  below : ∀ identifier block, environment.findSymbol identifier = some block →
    block.toNat < environment.nextBlock.toNat
  injective : ∀ identifier other block, environment.findSymbol identifier = some block →
    environment.findSymbol other = some block → identifier = other

/-- An environment without globals has distinct symbols. -/
theorem Environment.SymbolsDistinct.empty (publicNames : List Clight.Ident) :
    (empty publicNames).SymbolsDistinct where
  below _ _ found := by simp [empty_findSymbol] at found
  injective _ _ _ found := by simp [empty_findSymbol] at found

/-- Adding a global at the next block keeps the symbols distinct. -/
theorem Environment.SymbolsDistinct.add {environment : Environment}
    (distinct : environment.SymbolsDistinct) (entry : Clight.Ident × Clight.GlobDef) :
    (environment.add entry).SymbolsDistinct where
  below identifier block found := by
    rw [add_nextBlock, FrontendHelpers.positiveSucc_toNat]
    by_cases same : identifier = entry.1
    · subst same
      rw [add_findSymbol_self] at found
      cases found
      omega
    · rw [add_findSymbol_of_ne _ _ _ same] at found
      have := distinct.below identifier block found
      omega
  injective identifier other block found otherFound := by
    by_cases same : identifier = entry.1 <;> by_cases otherSame : other = entry.1
    · rw [same, otherSame]
    · subst same
      rw [add_findSymbol_self] at found
      cases found
      rw [add_findSymbol_of_ne _ _ _ otherSame] at otherFound
      have := distinct.below other _ otherFound
      omega
    · subst otherSame
      rw [add_findSymbol_self] at otherFound
      cases otherFound
      rw [add_findSymbol_of_ne _ _ _ same] at found
      have := distinct.below identifier _ found
      omega
    · rw [add_findSymbol_of_ne _ _ _ same] at found
      rw [add_findSymbol_of_ne _ _ _ otherSame] at otherFound
      exact distinct.injective identifier other block found otherFound

/-- Folding globals keeps the symbols distinct. -/
theorem Environment.SymbolsDistinct.foldl {environment : Environment}
    (distinct : environment.SymbolsDistinct) (definitions : List (Clight.Ident × Clight.GlobDef)) :
    (definitions.foldl Environment.add environment).SymbolsDistinct := by
  induction definitions generalizing environment with
  | nil => exact distinct
  | cons entry rest inductionHypothesis => exact inductionHypothesis (distinct.add entry)

/-- **The global environment of a program has distinct symbols**, each below its next block. -/
theorem ofProgram_symbolsDistinct (program : Clight.ProgramInput) :
    (ofProgram program).SymbolsDistinct :=
  (Environment.SymbolsDistinct.empty _).foldl _

/-- Folding globals moves the next block up by their number. -/
theorem foldl_nextBlock_toNat (environment : Environment)
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    (definitions.foldl Environment.add environment).nextBlock.toNat =
      environment.nextBlock.toNat + definitions.length := by
  induction definitions generalizing environment with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      rw [List.foldl_cons, inductionHypothesis, add_nextBlock, FrontendHelpers.positiveSucc_toNat,
        List.length_cons]
      omega

/-- Folding globals of distinct new names keeps every block below the next block a symbol. -/
theorem foldl_findSymbol_of_lt (environment : Environment)
    (named : ∀ block, block.toNat < environment.nextBlock.toNat →
      ∃ identifier, environment.findSymbol identifier = some block)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (nodup : (definitions.map Prod.fst).Nodup)
    (absent : ∀ identifier ∈ definitions.map Prod.fst, environment.findSymbol identifier = none) :
    ∀ block, block.toNat < (definitions.foldl Environment.add environment).nextBlock.toNat →
      ∃ identifier, (definitions.foldl Environment.add environment).findSymbol identifier =
        some block := by
  induction definitions generalizing environment with
  | nil => exact named
  | cons entry rest inductionHypothesis =>
      rw [List.map_cons, List.nodup_cons] at nodup
      refine inductionHypothesis (environment.add entry) (fun block below => ?_) nodup.2
        (fun identifier member => ?_)
      · rw [add_nextBlock, FrontendHelpers.positiveSucc_toNat] at below
        by_cases last : block = environment.nextBlock
        · exact ⟨entry.1, by rw [add_findSymbol_self, last]⟩
        · have notLast : block.toNat ≠ environment.nextBlock.toNat :=
            fun same => last (Clight.Positive.toNat_injective same)
          obtain ⟨identifier, found⟩ := named block (by omega)
          have different : identifier ≠ entry.1 := by
            intro same
            rw [same, absent entry.1 (by simp)] at found
            cases found
          exact ⟨identifier, by rw [add_findSymbol_of_ne _ _ _ different, found]⟩
      · have different : identifier ≠ entry.1 := fun same => nodup.1 (same ▸ member)
        rw [add_findSymbol_of_ne _ _ _ different]
        exact absent identifier (List.mem_cons_of_mem _ member)

/-- In the global environment of a program of distinct names, every block below the next block
is the block of a symbol. -/
theorem ofProgram_findSymbol_of_lt {program : Clight.ProgramInput}
    (nodup : (program.definitions.map Prod.fst).Nodup) {block : Block}
    (below : block.toNat < (ofProgram program).nextBlock.toNat) :
    ∃ identifier, (ofProgram program).findSymbol identifier = some block :=
  foldl_findSymbol_of_lt (empty program.publicNames)
    (fun block below => absurd below (Nat.not_lt.mpr (Clight.Positive.toNat_pos block)))
    program.definitions nodup (fun identifier _ => empty_findSymbol _ identifier) block below

/-- Every name of the second program of a merge is a name of the merge. -/
theorem mem_merge_names_of_second {first second : Clight.ProgramInput}
    {identifier : Clight.Ident} (member : identifier ∈ second.definitions.map Prod.fst) :
    identifier ∈ (first.merge second).definitions.map Prod.fst := by
  show identifier ∈ (first.definitions.map (Clight.linkEntry second.definitions) ++
    second.definitions.filter fun entry => entry.1 ∉ first.definitions.map Prod.fst).map Prod.fst
  rw [List.map_append, List.mem_append, List.map_map]
  by_cases named : identifier ∈ first.definitions.map Prod.fst
  · left
    have names : (Prod.fst ∘ Clight.linkEntry second.definitions) = Prod.fst :=
      funext fun entry => Clight.linkEntry_fst _ entry
    rw [names]
    exact named
  · right
    obtain ⟨entry, entryMem, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨entryMem, decide_eq_true named⟩, rfl⟩

/-- **The renumbering of the blocks of the second program of a merge.** The block of each
symbol of `second` goes to the block of that symbol in the global environment of
`first.merge second`, and every other block moves up by the difference of the next blocks of the
two environments. -/
noncomputable def mergeSecondBlocks (first second : Clight.ProgramInput) (block : Block) : Block :=
  match second.definitions.find? fun entry =>
      (ofProgram second).findSymbol entry.1 = some block with
  | some entry => ((ofProgram (first.merge second)).findSymbol entry.1).getD block
  | none => FrontendHelpers.positiveAdvance block
      ((ofProgram (first.merge second)).nextBlock.toNat - (ofProgram second).nextBlock.toNat)

/-- **The merge holds every symbol of the second program at its renumbered block.** -/
theorem ofProgram_merge_findSymbol_second {first second : Clight.ProgramInput}
    {identifier : Clight.Ident} {block : Block}
    (found : (ofProgram second).findSymbol identifier = some block) :
    (ofProgram (first.merge second)).findSymbol identifier =
      some (mergeSecondBlocks first second block) := by
  have member : identifier ∈ second.definitions.map Prod.fst :=
    ofDefinitions_findSymbol_some_implies_name_mem _ _ identifier block found
  obtain ⟨mergedBlock, mergedFound⟩ :=
    ofDefinitions_findSymbol_of_name_mem (first.merge second).publicNames
      (first.merge second).definitions identifier
      (mem_merge_names_of_second (first := first) member)
  unfold mergeSecondBlocks
  cases located : second.definitions.find?
      (fun entry => (ofProgram second).findSymbol entry.1 = some block) with
  | none =>
      exfalso
      obtain ⟨entry, entryMem, rfl⟩ := List.mem_map.mp member
      exact List.find?_eq_none.mp located entry entryMem (decide_eq_true found)
  | some entry =>
      have holds := List.find?_some located
      have same : entry.1 = identifier :=
        (ofProgram_symbolsDistinct second).injective _ _ _ (of_decide_eq_true holds) found
      show _ = some (((ofProgram (first.merge second)).findSymbol entry.1).getD block)
      rw [same]
      change (ofProgram (first.merge second)).findSymbol identifier = some mergedBlock
        at mergedFound
      rw [mergedFound]
      rfl

/-- The merge has at least as many globals as a second program of distinct names. -/
theorem nextBlock_le_merge {first second : Clight.ProgramInput}
    (nodup : (second.definitions.map Prod.fst).Nodup) :
    (ofProgram second).nextBlock.toNat ≤ (ofProgram (first.merge second)).nextBlock.toNat := by
  have secondNext := foldl_nextBlock_toNat (empty second.publicNames) second.definitions
  have mergedNext := foldl_nextBlock_toNat (empty (first.merge second).publicNames)
    (first.merge second).definitions
  have length := nodup.length_le_of_subset (l₂ := (first.merge second).definitions.map Prod.fst)
    fun _ member => mem_merge_names_of_second (first := first) member
  rw [List.length_map, List.length_map] at length
  change (second.definitions.foldl Environment.add (empty second.publicNames)).nextBlock.toNat ≤
    ((first.merge second).definitions.foldl Environment.add
      (empty (first.merge second).publicNames)).nextBlock.toNat
  rw [secondNext, mergedNext]
  have secondEmpty : (empty second.publicNames).nextBlock.toNat = 1 := rfl
  have mergedEmpty : (empty (first.merge second).publicNames).nextBlock.toNat = 1 := rfl
  omega

/-- At and above the next block of the second program, the renumbering moves each block up by
the difference of the next blocks. -/
theorem mergeSecondBlocks_of_le {first second : Clight.ProgramInput} {block : Block}
    (above : (ofProgram second).nextBlock.toNat ≤ block.toNat) :
    mergeSecondBlocks first second block = FrontendHelpers.positiveAdvance block
      ((ofProgram (first.merge second)).nextBlock.toNat - (ofProgram second).nextBlock.toNat) := by
  unfold mergeSecondBlocks
  cases located : second.definitions.find?
      (fun entry => (ofProgram second).findSymbol entry.1 = some block) with
  | none => rfl
  | some entry =>
      have holds := List.find?_some located
      have below := (ofProgram_symbolsDistinct second).below _ _ (of_decide_eq_true holds)
      omega

/-- **The renumbering takes the next block of the second program to that of the merge.** -/
theorem mergeSecondBlocks_nextBlock {first second : Clight.ProgramInput}
    (nodup : (second.definitions.map Prod.fst).Nodup) :
    mergeSecondBlocks first second (ofProgram second).nextBlock =
      (ofProgram (first.merge second)).nextBlock := by
  rw [mergeSecondBlocks_of_le (Nat.le_refl _)]
  apply Clight.Positive.toNat_injective
  rw [FrontendHelpers.positiveAdvance_toNat]
  have := nextBlock_le_merge (first := first) nodup
  omega

/-- **The renumbering of a second program of distinct names is injective.** -/
theorem mergeSecondBlocks_injective {first second : Clight.ProgramInput}
    (nodup : (second.definitions.map Prod.fst).Nodup) :
    Function.Injective (mergeSecondBlocks first second) := by
  have symbolOrAbove : ∀ block, (∃ identifier, (ofProgram second).findSymbol identifier =
      some block) ∨ (ofProgram second).nextBlock.toNat ≤ block.toNat := fun block => by
    by_cases below : block.toNat < (ofProgram second).nextBlock.toNat
    · exact Or.inl (ofProgram_findSymbol_of_lt nodup below)
    · exact Or.inr (by omega)
  have mergedBelow := (ofProgram_symbolsDistinct (first.merge second)).below
  have advanced : ∀ block, (ofProgram second).nextBlock.toNat ≤ block.toNat →
      (ofProgram (first.merge second)).nextBlock.toNat ≤
        (mergeSecondBlocks first second block).toNat := fun block above => by
    rw [mergeSecondBlocks_of_le above, FrontendHelpers.positiveAdvance_toNat]
    have := nextBlock_le_merge (first := first) nodup
    omega
  intro left right same
  rcases symbolOrAbove left with ⟨leftName, leftFound⟩ | leftAbove <;>
    rcases symbolOrAbove right with ⟨rightName, rightFound⟩ | rightAbove
  · have leftMerged := ofProgram_merge_findSymbol_second (first := first) leftFound
    have rightMerged := ofProgram_merge_findSymbol_second (first := first) rightFound
    rw [same] at leftMerged
    have names := (ofProgram_symbolsDistinct (first.merge second)).injective _ _ _ leftMerged
      rightMerged
    subst names
    rw [leftFound] at rightFound
    exact Option.some.inj rightFound
  · have leftLow := mergedBelow _ _ (ofProgram_merge_findSymbol_second (first := first) leftFound)
    have rightHigh := advanced right rightAbove
    rw [same] at leftLow
    omega
  · have rightLow :=
      mergedBelow _ _ (ofProgram_merge_findSymbol_second (first := first) rightFound)
    have leftHigh := advanced left leftAbove
    rw [same] at leftHigh
    omega
  · rw [mergeSecondBlocks_of_le leftAbove, mergeSecondBlocks_of_le rightAbove] at same
    apply Clight.Positive.toNat_injective
    have := congrArg Clight.Positive.toNat same
    rw [FrontendHelpers.positiveAdvance_toNat, FrontendHelpers.positiveAdvance_toNat] at this
    omega

end CertiLean.CompCert.V318.Concrete.Global
