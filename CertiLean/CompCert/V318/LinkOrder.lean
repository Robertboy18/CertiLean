/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/Linking.v, cfrontend/Ctypes.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Eval

/-!
# A C file in a program that it is linked into

`unit.LinksInto program own`: the C file `unit` is one of the files that are linked into `program`.
Every definition of `unit` has a definition of `program` at its name (`GlobDef.LinksTo`): the same
one, or, where `unit` only declares a function or a variable, the definition of the file that
defines it. This is CertiLean's own containment relation, derived from CompCert's `linkorder`
(common/Linking.v, cfrontend/Ctypes.v). It is neither uniformly stronger nor uniformly weaker.

It asks for more than `linkorder` in four points:

* a function that resolves a declaration has the declared type, which CompCert does not compare;
* only a variable without initializers is a declaration. CompCert also lets a common variable, one
  with the single initializer `Init_space`, resolve to an initialized variable of the same size;
* the composite types of the program are those of the file, where CompCert lets a program have more;
* the definition names of the program are distinct.

It asks for less in two points:

* `own` says of which functions the program may have another body of the same type. With `own` false
  everywhere there are none;
* it says nothing about public names. In CompCert the public names of the file are public in the
  program, and at a name that is not public in the program there is the definition of the file.

A certificate of a generated C file (`Program.Certificate`) holds in every program that the file is
linked into. The simulation reads a program through the definitions that the file itself gives
(`LinksInto.mem_of_isFinal`), the symbols of the functions and variables that it declares, the
distinct names and the composite types.

Every program with distinct names links into itself (`LinksInto.refl`), and the relation is
transitive (`LinksInto.trans`). The order of the definitions, and with it the block numbers of the
global environment, may differ, and nothing is asked of the other definitions of the program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-- Whether a global definition is the declaration of an external function of kind `EF_external`
(`ExternalFunction.external`), the declarations that CompCert links with an internal
definition. -/
def GlobDef.isExternalDeclaration : GlobDef → Bool
  | .function (.external (.external _ _) _ _ _) => true
  | _ => false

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

/-- A declaration of a function declares every function of the same type. -/
theorem GlobDef.DeclaresFunction.of_type {definition : GlobDef} {function other : Function}
    (declares : definition.DeclaresFunction function)
    (type : ClightSemantics.functionType other = ClightSemantics.functionType function) :
    definition.DeclaresFunction other := by
  obtain ⟨arguments, result, convention⟩ := CType.function.inj type
  unfold DeclaresFunction at declares ⊢
  split at declares
  · obtain ⟨rfl, rfl, rfl⟩ := declares
    exact ⟨arguments.symm, result.symm, convention.symm⟩
  · exact declares.elim

/-- Whether a link keeps the definition: it is not the `EF_external` declaration of a function, no
function that every file has for itself (`own`), and no variable without initializers, which declares
a variable of another file. -/
def GlobDef.isFinal (own : Function → Bool) : GlobDef → Bool
  | .function (.external (.external _ _) _ _ _) => false
  | .function (.internal body) => !own body
  | .function _ => true
  | .variable definition => !definition.initializers.isEmpty

/-- A link keeps an internal function that is not one of `own`. -/
theorem GlobDef.isFinal_internal {own : Function → Bool} {function : Function}
    (ordinary : own function = false) :
    (GlobDef.function (.internal function)).isFinal own = true := by
  simp only [isFinal, ordinary, Bool.not_false]

/-- **Where a C file has `declaration` at a name, a program that it is linked into has
`definition`**: the same definition (`same`), an internal function of the declared type for a
function that the file declares (`function`), a function of `own` of the same type for one of `own`
(`own`), or a variable of the same type and flags for a variable that the file declares
(`variable`). -/
inductive GlobDef.LinksTo (own : Function → Bool) : GlobDef → GlobDef → Prop
  | same (definition : GlobDef) : LinksTo own definition definition
  | function {declaration : GlobDef} {function : Function}
      (declares : declaration.DeclaresFunction function) :
      LinksTo own declaration (.function (.internal function))
  | own {function other : Function} (is : own function = true) (kept : own other = true)
      (type : ClightSemantics.functionType other = ClightSemantics.functionType function) :
      LinksTo own (.function (.internal function)) (.function (.internal other))
  | variable {declaration definition : GlobVar CType} (declared : declaration.initializers = [])
      (info : definition.info = declaration.info)
      (readonly : definition.readonly = declaration.readonly)
      (volatile : definition.volatile = declaration.volatile) :
      LinksTo own (.variable declaration) (.variable definition)

/-- A link keeps every definition that is neither a declaration nor a function of `own`. -/
theorem GlobDef.LinksTo.eq_of_isFinal {own : Function → Bool} {declaration definition : GlobDef}
    (links : declaration.LinksTo own definition) (final : declaration.isFinal own = true) :
    definition = declaration := by
  cases links with
  | same => rfl
  | function declares =>
    unfold DeclaresFunction at declares
    split at declares
    · exact absurd final Bool.false_ne_true
    · exact declares.elim
  | own is => simp [isFinal, is] at final
  | «variable» declared => simp [isFinal, declared] at final

/-- A definition that resolves a definition that resolves a declaration resolves the declaration. -/
theorem GlobDef.LinksTo.trans {own : Function → Bool} {first second third : GlobDef}
    (inner : first.LinksTo own second) (outer : second.LinksTo own third) :
    first.LinksTo own third := by
  cases inner with
  | same => exact outer
  | function declares =>
    cases outer with
    | same => exact .function declares
    | function never => exact never.elim
    | own _ _ type => exact .function (declares.of_type type)
  | own is _ type =>
    cases outer with
    | same definition => exact .own is ‹_› type
    | function never => exact never.elim
    | own _ kept type' => exact .own is kept (type'.trans type)
  | «variable» declared info readonly volatile =>
    cases outer with
    | same => exact .variable declared info readonly volatile
    | function declares => exact declares.elim
    | «variable» _ info' readonly' volatile' =>
      exact .variable declared (info'.trans info) (readonly'.trans readonly)
        (volatile'.trans volatile)

/-- What a program has where a file has a function is a function of the same type. -/
theorem GlobDef.LinksTo.fundefType {own : Function → Bool} {declared : Fundef}
    {definition : GlobDef} (links : (GlobDef.function declared).LinksTo own definition) :
    ∃ function, definition = .function function ∧
      ClightSemantics.fundefType function = ClightSemantics.fundefType declared := by
  cases links with
  | same => exact ⟨declared, rfl, rfl⟩
  | @function _ function declares =>
    refine ⟨.internal function, rfl, ?_⟩
    unfold DeclaresFunction at declares
    split at declares
    · rename_i same
      cases same
      obtain ⟨rfl, rfl, rfl⟩ := declares
      rfl
    · exact declares.elim
  | own _ _ type => exact ⟨_, rfl, type⟩

/-- What a program has where a file has a variable is a variable of the same type and flags. -/
theorem GlobDef.LinksTo.variable_eq {own : Function → Bool} {declared : GlobVar CType}
    {definition : GlobDef} (links : (GlobDef.variable declared).LinksTo own definition) :
    ∃ resolved, definition = .variable resolved ∧ resolved.info = declared.info ∧
      resolved.readonly = declared.readonly ∧ resolved.volatile = declared.volatile := by
  cases links with
  | same => exact ⟨declared, rfl, rfl, rfl, rfl⟩
  | function declares => exact declares.elim
  | «variable» _ info readonly volatile => exact ⟨_, rfl, info, readonly, volatile⟩

/-- **The C file `unit` is linked into the program `program`**, which may have other bodies for the
functions of `own`: the program has a definition for every definition of the file (`definitions`), its
definition names are distinct (`nodup`), and it has the composite types and the `main` of the file.
Nothing is asked of the other definitions of the program, of the order of its definitions or of its
public names. -/
structure ProgramInput.LinksInto (unit program : ProgramInput)
    (own : Function → Bool := fun _ => false) : Prop where
  definitions : ∀ entry ∈ unit.definitions, ∃ definition,
    (entry.1, definition) ∈ program.definitions ∧ entry.2.LinksTo own definition
  nodup : (program.definitions.map Prod.fst).Nodup
  compositeTypes : program.compositeTypes = unit.compositeTypes
  main : program.main = unit.main

namespace ProgramInput.LinksInto

variable {own : Function → Bool}

/-- A program with distinct definition names links into itself. -/
theorem refl {program : ProgramInput} (nodup : (program.definitions.map Prod.fst).Nodup) :
    program.LinksInto program own :=
  ⟨fun entry member => ⟨entry.2, member, .same entry.2⟩, nodup, rfl, rfl⟩

/-- A file that is linked into a program is linked into every program that this one is linked
into. -/
theorem trans {first second third : ProgramInput} (inner : first.LinksInto second own)
    (outer : second.LinksInto third own) : first.LinksInto third own where
  definitions entry member := by
    obtain ⟨definition, inSecond, links⟩ := inner.definitions entry member
    obtain ⟨resolved, inThird, linksOn⟩ := outer.definitions _ inSecond
    exact ⟨resolved, inThird, links.trans linksOn⟩
  nodup := outer.nodup
  compositeTypes := outer.compositeTypes.trans inner.compositeTypes
  main := outer.main.trans inner.main

/-- A program has every definition of a file linked into it that is neither a declaration nor a
function of `own`. -/
theorem mem_of_isFinal {unit program : ProgramInput} (links : unit.LinksInto program own)
    {entry : Ident × GlobDef} (member : entry ∈ unit.definitions)
    (final : entry.2.isFinal own = true) : entry ∈ program.definitions := by
  obtain ⟨definition, outer, linksTo⟩ := links.definitions entry member
  cases linksTo.eq_of_isFinal final
  exact outer

/-- A program has a definition at every name of a file linked into it. -/
theorem name_mem {unit program : ProgramInput} (links : unit.LinksInto program own)
    {name : Ident} (member : name ∈ unit.definitions.map Prod.fst) :
    name ∈ program.definitions.map Prod.fst := by
  obtain ⟨entry, inUnit, rfl⟩ := List.mem_map.mp member
  obtain ⟨definition, outer, -⟩ := links.definitions entry inUnit
  exact List.mem_map.mpr ⟨_, outer, rfl⟩

/-- **A program has one definition at each name of a file linked into it**: what it has at the name
of a definition that is not a declaration is that definition. -/
theorem eq_of_mem {unit program : ProgramInput} (links : unit.LinksInto program own)
    {name : Ident} {definition other : GlobDef}
    (member : (name, definition) ∈ program.definitions)
    (inner : (name, other) ∈ program.definitions) : definition = other := by
  have nodup := links.nodup
  generalize program.definitions = definitions at member inner nodup
  induction definitions with
  | nil => cases member
  | cons entry rest inductionHypothesis =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with rfl | inRest
    · rcases List.mem_cons.mp inner with same | innerRest
      · exact (Prod.mk.inj same).2.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) innerRest) nodup.1
    · rcases List.mem_cons.mp inner with rfl | innerRest
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) inRest) nodup.1
      · exact inductionHypothesis inRest innerRest nodup.2

end ProgramInput.LinksInto

end CertiLean.CompCert.V318.Clight
