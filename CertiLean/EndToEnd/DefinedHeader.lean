/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation
public import CertiLean.Runtime.Header.Inline.OfBitVecUnit

import all CertiLean.EndToEnd.Config

/-!
# Certificates against the header without the declarations a unit defines

A unit can define, as an internal function, a function that the header declares external.
`OfNatClight.ofBitVecUnit` is one: it defines `lean_dec`, and the LP64 header declares
`lean_dec` external. `Program.assemble` then fails with `duplicateGlobalIdentifier`. So
`Evaluation.Checks` does not hold for such a unit: its `disjoint` field fails for `lean_dec`.
`Program.HeaderBoundary.withoutDefined` drops those declarations from the header. This module
states the program certificate against that filtered header.

* `Program.Certificate.mem_or_defined`: for every certificate against
  `header.withoutDefined lowered` whose unit has the definitions `lowered`, every definition of
  `header` either is in the program, or is an external declaration such that the program has the
  lowered internal function with its identifier, parameter types, return type and calling
  convention.
* `Evaluation.DefinedChecks`: `Evaluation.Checks` with the filtered header in `disjoint` and
  `resolved`.
* `Program.HeaderBoundary.withoutDefined_eq_self`: a header none of whose definitions the
  lowered unit defines is its own filtered header.
* `Evaluation.Checks.withoutDefined_eq`: a unit whose checks hold defines no header declaration,
  so its filtered header is the header. This equation moves the profiles and certificates of
  every route at the header to the filtered header with no per-row check.
* `Evaluation.Checks.defined`: every `Evaluation.Checks` gives `Evaluation.DefinedChecks`, by
  `withoutDefined_eq`. This is the concrete instance of the premise (`identityChecks.defined`
  in the tests).
* `Evaluation.Valid.definedCertificate`, `definedProgram` and `mem_definedProgram`: the
  certificate, its checked program and its header membership, built as
  `Evaluation.Valid.programCertificate` but against the filtered header.
* `lp64OfBitVecUnit_defined` (by the kernel): against the LP64 header,
  `OfNatClight.ofBitVecUnit` of the LP64 context defines exactly one header declaration, the
  external `lean_dec`, under `declarationTypeBEq`. No other name of the unit is a header name.

These results hold for every configuration, recording and evaluation, except
`lp64OfBitVecUnit_defined`, which is about the LP64 header and context. Every `certify` route goes
through this module: the certificate of every closing input, `Closing.Input.programCertificate`, is
`definedCertificate`. For a unit that defines no header declaration the filtered header is the
header (`withoutDefined_eq`); `Closing.Input.ofDefinedChecks` takes the units that do.

Scope: the OfBitVec development models lean.h:2254's sequence (the borrowed conversion, then
`lean_dec`, then the scalar) and restricts itself to tagged inputs below `2^63`, with no claim for
the heap-backed decrement case.
-/

@[expose] public section

namespace CertiLean.EmitC.Program

open Lean
open CertiLean.CompCert.V318

/-- Lowered definitions with no internal function at the identifier of `entry` do not define
`entry`. -/
theorem definesDeclaration_eq_false {lowered : List (Clight.Ident × Clight.GlobDef)}
    {entry : Clight.Ident × Clight.GlobDef}
    (fresh : ∀ function, (entry.1, .function (.internal function)) ∉ lowered) :
    definesDeclaration lowered entry = false := by
  cases defines : definesDeclaration lowered entry with
  | false => rfl
  | true =>
      obtain ⟨-, -, -, -, function, -, member, -⟩ := exists_of_definesDeclaration defines
      exact absurd member (fresh function)

/--
A header none of whose definitions the lowered definitions `lowered` define (`kept`) is its own
filtered header: `withoutDefined` keeps every definition and every public name. This holds for
every header and every lowered unit.
-/
theorem HeaderBoundary.withoutDefined_eq_self {header : HeaderBoundary}
    {lowered : List (Clight.Ident × Clight.GlobDef)}
    (kept : ∀ entry ∈ header.definitions, definesDeclaration lowered entry = false) :
    header.withoutDefined lowered = header := by
  have definitions :
      (header.definitions.filter fun entry => !definesDeclaration lowered entry) =
        header.definitions :=
    List.filter_eq_self.mpr fun entry member => by rw [kept entry member]; rfl
  have names :
      (header.publicInDefinitionOrder.filter fun name =>
        !header.definitions.any fun entry => entry.1 == name && definesDeclaration lowered entry) =
        header.publicInDefinitionOrder :=
    List.filter_eq_self.mpr fun name _ => by
      rw [List.any_eq_false.mpr fun entry member => by simp [kept entry member]]
      rfl
  show HeaderBoundary.mk _ _ _ = header
  rw [definitions, names]

/--
Take a certificate assembled against `header.withoutDefined lowered`, where its lowered unit has
the definitions `lowered`. Each definition of `header` satisfies one of two cases:

* it is in the program;
* it is an external declaration that `lowered` defines, and the program has the lowered internal
  function with its identifier, its parameter types, its return type and its calling convention.
-/
theorem Certificate.mem_or_defined
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : HeaderBoundary} {main : Clight.Ident}
    {lowered : List (Clight.Ident × Clight.GlobDef)}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime context
        (header.withoutDefined lowered) main)
    (lowered_eq : certificate.clight.lowered.definitions = lowered)
    (same : ∀ function, certificate.own function = false)
    {definition : Clight.Ident × Clight.GlobDef} (member : definition ∈ header.definitions) :
    definition ∈ certificate.program.definitions ∨
      ∃ external arguments result convention function,
        definition.2 = .function (.external external arguments result convention) ∧
          (definition.1, .function (.internal function)) ∈ certificate.program.definitions ∧
          function.parameters.map Prod.snd = arguments ∧ function.returnType = result ∧
          function.callingConvention = convention := by
  cases kept : definesDeclaration lowered definition with
  | false => exact .inl (certificate.headerDefinition_mem (header.mem_withoutDefined member kept))
  | true =>
      obtain ⟨external, arguments, result, convention, function, entry_eq, internal, types⟩ :=
        exists_of_definesDeclaration kept
      rw [← lowered_eq] at internal
      exact .inr ⟨external, arguments, result, convention, function, entry_eq,
        certificate.loweredDefinition_mem internal (Clight.GlobDef.isFinal_internal (same function)),
        types⟩

end CertiLean.EmitC.Program

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The checks of `Evaluation.Checks`, but against the header of `facts` without the external
declarations that the lowered definitions of `e` define
(`Program.HeaderBoundary.withoutDefined`):

* `render_eq` and `own` are as in `Evaluation.Checks`;
* `disjoint`: the CompCert helpers and the filtered header define none of the string globals and
  lowered definitions, other than the external declarations that the filtered header repeats;
* `resolved`: every direct call of a lowered function to a function whose prototype the lowering
  drops names a definition of the helpers, the string globals, the filtered header or the lowered
  unit (checked by the kernel when omitted).
-/
structure Evaluation.DefinedChecks {cfg : Config} (facts : cfg.Facts) (r : Recording)
    (e : Evaluation) : Prop where
  render_eq : e.sections.render = r.initializationText
  own : ((e.lowered.stringGlobals ++ e.lowered.definitions).map Prod.fst).Nodup
  disjoint :
    ∀ name ∈ (e.lowered.stringGlobals ++
        Program.withoutRepeatedDeclarations
          (facts.header.withoutDefined e.lowered.definitions).definitions
          e.lowered.definitions).map Prod.fst,
      name ∉ (facts.helpers ++
        (facts.header.withoutDefined e.lowered.definitions).definitions).map Prod.fst
  resolved :
    Program.unresolvedHeaderCallees cfg.context e.lowered.definitions
      (facts.helpers ++ e.lowered.stringGlobals ++
        (facts.header.withoutDefined e.lowered.definitions).definitions ++
          e.lowered.definitions) = [] := by decide +kernel

/--
The lowered definitions of an evaluation whose checks hold define no definition of the header of
`facts` (`Program.definesDeclaration` is `false` at each): by `disjoint`, no lowered internal
function has a header identifier. It holds for every configuration, recording and evaluation.
-/
theorem Evaluation.Checks.definesDeclaration_eq_false {cfg : Config} {facts : cfg.Facts}
    {r : Recording} {e : Evaluation} (checks : e.Checks facts r)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ facts.header.definitions) :
    Program.definesDeclaration e.lowered.definitions entry = false :=
  Program.definesDeclaration_eq_false fun _ internal =>
    checks.disjoint entry.1
      (List.mem_map.mpr
        ⟨_, List.mem_append_right _ (List.mem_filter.mpr ⟨internal, rfl⟩), rfl⟩)
      (List.mem_map.mpr ⟨_, List.mem_append_right _ member, rfl⟩)

/--
The header of a unit whose checks hold is its own filtered header: the lowered unit defines no
header declaration (`Evaluation.Checks.definesDeclaration_eq_false`,
`Program.HeaderBoundary.withoutDefined_eq_self`). This equation moves every profile and
certificate of a route at `facts.header` to `facts.header.withoutDefined e.lowered.definitions`
without a per-row check. It holds for every configuration, recording and evaluation.
-/
theorem Evaluation.Checks.withoutDefined_eq {cfg : Config} {facts : cfg.Facts} {r : Recording}
    {e : Evaluation} (checks : e.Checks facts r) :
    facts.header.withoutDefined e.lowered.definitions = facts.header :=
  Program.HeaderBoundary.withoutDefined_eq_self fun _ member =>
    checks.definesDeclaration_eq_false member

/--
Every `Evaluation.Checks` gives `Evaluation.DefinedChecks`, since the filtered header is the
header (`Evaluation.Checks.withoutDefined_eq`).
-/
theorem Evaluation.Checks.defined {cfg : Config} {facts : cfg.Facts} {r : Recording}
    {e : Evaluation} (checks : e.Checks facts r) : e.DefinedChecks facts r := by
  have same := checks.withoutDefined_eq
  refine ⟨checks.render_eq, checks.own, ?_, ?_⟩
  · rw [same]
    exact checks.disjoint
  · rw [same]
    exact checks.resolved

namespace Evaluation.Valid

variable {cfg : Config} {r : Recording} {e : Evaluation}

/--
The complete-program certificate of `e.output r` against `header`, the header of `facts` without
the external declarations that `e.lowered` defines (`header_eq`). Its program is
`Program.assembled` of the helpers, `header` and `e.lowered`. It is built as
`programCertificate`; the prelude names stay distinct because the filtered header is a sublist of
the header. `header_eq` is `rfl` at the filtered header itself; an input whose `Checks` hold
passes the header of `facts` (`Evaluation.Checks.withoutDefined_eq`).
-/
def definedCertificate (valid : e.Valid cfg r) (facts : cfg.Facts)
    (checks : e.DefinedChecks facts r) {header : Program.HeaderBoundary}
    (header_eq : facts.header.withoutDefined e.lowered.definitions = header) :
    Program.Certificate r.moduleName r.declarationNames (e.output r)
      valid.section r.runtime cfg.context header cfg.main :=
  .ofUnit (valid.clightFile checks.render_eq) (strings e)
    (Program.assembled facts.helpers header e.lowered (strings e) cfg.main) <| by
    subst header_eq
    refine Program.assemble_eq_ok facts.helpers_eq ?_ checks.resolved
    have nodup := Program.nodup_of_prelude
      (headerDefinitions := (facts.header.withoutDefined e.lowered.definitions).definitions)
      (((List.filter_sublist.append_left facts.helpers).map Prod.fst).nodup facts.prelude_nodup)
      ((((Program.withoutRepeatedDeclarations_sublist
        (facts.header.withoutDefined e.lowered.definitions).definitions
          e.lowered.definitions).append_left e.lowered.stringGlobals).map Prod.fst).nodup
            checks.own)
      checks.disjoint
    rwa [Program.withoutRepeatedDeclarations_idem] at nodup

/--
The program of `valid.definedCertificate facts checks header_eq` with the composite environment of
`facts`. The filtered header keeps the composite types of the header.
-/
def definedProgram (valid : e.Valid cfg r) (facts : cfg.Facts)
    (checks : e.DefinedChecks facts r) {header : Program.HeaderBoundary}
    (header_eq : facts.header.withoutDefined e.lowered.definitions = header) :
    Concrete.CheckedProgram where
  input := (valid.definedCertificate facts checks header_eq).program
  composites := facts.composites
  compositeCheck := by
    subst header_eq
    exact facts.composites_eq

/--
Every definition of the header of `facts` is in `valid.definedProgram facts checks rfl`, or it is
an external declaration that `e.lowered` defines, and the program has the lowered internal function
with its identifier, its parameter types, its return type and its calling convention
(`Program.Certificate.mem_or_defined`).
-/
theorem mem_definedProgram (valid : e.Valid cfg r) (facts : cfg.Facts)
    (checks : e.DefinedChecks facts r) {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ facts.header.definitions) :
    definition ∈ (valid.definedProgram facts checks rfl).input.definitions ∨
      ∃ external arguments result convention function,
        definition.2 = .function (.external external arguments result convention) ∧
          (definition.1, .function (.internal function)) ∈
            (valid.definedProgram facts checks rfl).input.definitions ∧
          function.parameters.map Prod.snd = arguments ∧ function.returnType = result ∧
          function.callingConvention = convention :=
  (valid.definedCertificate facts checks rfl).mem_or_defined rfl (fun _ => rfl) member

end Evaluation.Valid

/--
By the kernel, for the LP64 header (`lp64Header`, the header of `Config.lp64Facts`) and the
ofBitVec unit `OfNatClight.ofBitVecUnit` of the LP64 context, two facts hold:

* the unit defines exactly one header declaration (`Program.definesDeclaration`, which compares
  the Clight types with `declarationTypeBEq`), the external `lean_dec`;
* every other name of the unit is a name of no header definition.
-/
theorem lp64OfBitVecUnit_defined :
    (match OfNatClight.ofBitVecUnit Config.lp64.context,
        UIntHeaderClight.identifierIn Config.lp64.context "lean_dec" with
      | .ok unit, .ok dec =>
          (lp64Header.definitions.filter (Program.definesDeclaration unit)).map Prod.fst ==
              [dec] &&
            (unit.map Prod.fst).all fun name =>
              name == dec || !lp64Header.definitions.any (·.1 == name)
      | _, _ => false) = true := by
  decide +kernel

end CertiLean.EndToEnd
