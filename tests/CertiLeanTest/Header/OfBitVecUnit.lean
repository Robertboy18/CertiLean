/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Link
import CertiLean.EndToEnd.DefinedHeader
import CertiLeanTest.Certify.Evaluation

/-!
# Tests for a `UIntN.ofBitVec` unit with a `lean_dec` of its own

`OfNatClight.ofBitVecUnit` lists definitions with which a unit can call `lean_uintN_of_nat_mk`:

* the adapted `lean_is_scalar`;
* the five bodies of `lean_uintN_of_nat`;
* the five bodies of `lean_uintN_of_nat_mk`;
* an internal `lean_dec`.

The LP64 header declares `lean_dec` external.

* By the interpreter (`#guard`), these definitions are added to the unit of `identity`
  (`CertiLean.Tactic.EvaluationTests`). Against the LP64 header without the declarations the
  unit defines (`Program.HeaderBoundary.withoutDefined`), the unit assembles, and the program's
  one `lean_dec` is the internal one. Against the whole LP64 header, assembly fails with
  `duplicateGlobalIdentifier`.
* By the kernel (`example`), `identityChecks.defined` is an `Evaluation.DefinedChecks` of
  `identity`, the concrete instance of the premise of `Evaluation.Valid.definedCertificate`. The
  examples after it apply `definedProgram` and `mem_definedProgram` to it.

These tests cover the one example `identity` and the LP64 configuration.

Scope: the OfBitVec development models lean.h:2254's sequence (the borrowed conversion, then
`lean_dec`, then the scalar) and restricts itself to tagged inputs below `2^63`, with no claim for
the heap-backed decrement case. The lowering adds no such `lean_dec`: `CertiLeanTest.Header.OfBitVec`
checks the definitions that it adds for a unit that declares `lean_uint8_of_nat_mk`.
-/

namespace CertiLeanTest.Header.OfBitVecUnit

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.EvaluationTests

/-- Add `OfNatClight.ofBitVecUnit` of the context of `cfg` to the unit of the recording `record`
under `cfg`, and assemble it. With `filtered`, assemble against the header of `cfg` without the
declarations the unit defines; otherwise assemble against the whole header. The result is:

* `some true` when it assembles and the program has exactly one definition at the identifier of
  `lean_dec`, an internal function;
* `some false` when assembly fails with `duplicateGlobalIdentifier`;
* `none` otherwise. -/
def assemblesOfBitVec (cfg : Config) (record : Recording) (filtered : Bool) : Option Bool :=
  match cfg.header, evaluate cfg record, OfNatClight.ofBitVecUnit cfg.context,
      UIntHeaderClight.identifierIn cfg.context "lean_dec" with
  | .ok header, .ok evaluation, .ok unit, .ok dec =>
      let lowered := { evaluation.lowered with
        definitions := evaluation.lowered.definitions ++ unit }
      let header := if filtered then header.withoutDefined lowered.definitions else header
      match Program.assemble cfg.context header lowered
          ⟨lowered.stringGlobals, List.Perm.refl _⟩ cfg.main with
      | .ok program =>
          some ((program.definitions.filter (·.1 == dec)).length == 1 &&
            program.definitions.any fun global => global.1 == dec && global.2.isInternal)
      | .error .duplicateGlobalIdentifier => some false
      | .error _ => none
  | _, _, _, _ => none

-- Against the LP64 header without `lean_dec`, the unit assembles with its internal `lean_dec`.
#guard assemblesOfBitVec Config.lp64 identity.certified.record true == some true

-- Against the whole LP64 header, the internal `lean_dec` clashes with the external one.
#guard assemblesOfBitVec Config.lp64 identity.certified.record false == some false

/-- The concrete instance of `Evaluation.DefinedChecks`: the checks of `identity`. -/
example : identityEvaluation.DefinedChecks Config.lp64Facts identity.certified.record :=
  identityChecks.defined

/-- The checked program of `identity` against the filtered LP64 header. -/
noncomputable example : CertiLean.CompCert.V318.Concrete.CheckedProgram :=
  identityValid.definedProgram Config.lp64Facts identityChecks.defined rfl

/-- Every LP64 header definition is in that program, or the unit defines it. -/
example {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ Config.lp64Facts.header.definitions) :
    definition ∈
        (identityValid.definedProgram Config.lp64Facts identityChecks.defined
          rfl).input.definitions ∨
      ∃ external arguments result convention function,
        definition.2 = .function (.external external arguments result convention) ∧
          (definition.1, .function (.internal function)) ∈
            (identityValid.definedProgram Config.lp64Facts identityChecks.defined
              rfl).input.definitions ∧
          function.parameters.map Prod.snd = arguments ∧ function.returnType = result ∧
          function.callingConvention = convention :=
  identityValid.mem_definedProgram Config.lp64Facts identityChecks.defined member

end CertiLeanTest.Header.OfBitVecUnit
