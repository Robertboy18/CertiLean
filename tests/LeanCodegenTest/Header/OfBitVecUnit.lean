/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Concrete.Link
import LeanCodegen.EndToEnd.DefinedHeader
import LeanCodegenTest.Codegen.Evaluation

/-!
# Tests for the `UIntN.ofBitVec` unit against the LP64 header

`OfNatClight.ofBitVecUnit` lists the definitions that a unit calling `lean_uintN_of_nat_mk` needs:

* the adapted `lean_is_scalar`;
* the five bodies of `lean_uintN_of_nat`;
* the five bodies of `lean_uintN_of_nat_mk`;
* an internal `lean_dec`.

The LP64 header declares `lean_dec` external.

* By the interpreter (`#guard`), these definitions are added to the unit of `identity`
  (`LeanCodegen.Tactic.EvaluationTests`). Against the LP64 header without the declarations the
  unit defines (`Program.HeaderBoundary.withoutDefined`), the unit assembles, and the program's
  one `lean_dec` is the internal one. Against the whole LP64 header, assembly fails with
  `duplicateGlobalIdentifier`.
* By the kernel (`example`), `identityChecks.defined` is an `Evaluation.DefinedChecks` of
  `identity`, the concrete instance of the premise of `Evaluation.Valid.definedCertificate`. The
  examples after it apply `definedProgram` and `mem_definedProgram` to it.

These tests cover the one example `identity` and the LP64 configuration.

Scope: the OfBitVec development models lean.h:2156's sequence (the borrowed conversion, then
`lean_dec`, then the scalar) and restricts itself to tagged inputs below `2^63`, with no claim for
the heap-backed decrement case. The last tests check, by the interpreter, which definitions the
lowering (`ToClight.headerDefinitions`) adds for a unit that declares `lean_uint8_of_nat_mk`.
-/

namespace LeanCodegenTest.Header.OfBitVecUnit

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.EvaluationTests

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
#guard assemblesOfBitVec Config.lp64 identity.codegen.record true == some true

-- Against the whole LP64 header, the internal `lean_dec` clashes with the external one.
#guard assemblesOfBitVec Config.lp64 identity.codegen.record false == some false

/-- The concrete instance of `Evaluation.DefinedChecks`: the checks of `identity`. -/
example : identityEvaluation.DefinedChecks Config.lp64Facts identity.codegen.record :=
  identityChecks.defined

/-- The checked program of `identity` against the filtered LP64 header. -/
noncomputable example : LeanCodegen.CompCert.V318.Concrete.CheckedProgram :=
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

/-- A unit that declares `lean_uint8_of_nat_mk`, the C function of `UInt8.ofBitVec`, and defines
no function. -/
def mkItems : List Surface.ExternalItem :=
  [.functionDeclaration
    { linkage := .external, result := .uint8, name := "lean_uint8_of_nat_mk",
      parameters := [{ type := .leanObject, name := some "a" }] }]

-- The lowering of `mkItems` defines `lean_uint8_of_nat_mk` and the internal `lean_dec` its body
-- calls (`ToClight.ofBitVecSymbols`), the conversion `lean_uint8_of_nat` its body calls
-- (`ToClight.ofNatBodies`), and the adapted `lean_is_scalar` (`ToClight.ofNatIsScalarNames`).
#guard ToClight.ofBitVecSymbols mkItems == ["lean_uint8_of_nat_mk", "lean_dec"]
#guard (ToClight.ofNatBodies mkItems).map (·.symbol) == ["lean_uint8_of_nat"]
#guard ToClight.ofNatIsScalarNames mkItems == [NatCompareClight.isScalarName]
#guard ["lean_uint8_of_nat_mk", "lean_dec", "lean_uint8_of_nat",
    NatCompareClight.isScalarName].all (ToClight.definedFunctionNames mkItems).contains

-- A unit that defines `lean_dec` itself gets the body of `lean_uint8_of_nat_mk` only.
#guard ToClight.ofBitVecSymbols
    (mkItems ++ [.functionDefinition
      { linkage := .plain, result := .void, name := "lean_dec", parameters := [], body := [] }]) ==
  ["lean_uint8_of_nat_mk"]

-- In the LP64 context, `ToClight.ofBitVecUnitDefinitions` builds two definitions: the body of
-- `lean_uint8_of_nat_mk`, then the internal `lean_dec` at the identifier of the last definition
-- of `OfNatClight.ofBitVecUnit`.
#guard match ToClight.ofBitVecUnitDefinitions Config.lp64.context mkItems,
    OfNatClight.ofBitVecUnit Config.lp64.context with
  | .ok definitions, .ok unit =>
      definitions.length == 2 &&
        definitions.getLast?.map (·.1) == unit.getLast?.map (·.1) &&
        definitions.all (·.2.isInternal)
  | _, _ => false

-- `ToClight.headerDefinitions` of `mkItems` adds them after the adapted `lean_is_scalar` (an
-- external function, `AdaptedHeader.isScalarFundef`) and the body of `lean_uint8_of_nat`: four
-- definitions in all, the last three internal functions.
#guard match ToClight.headerDefinitions Config.lp64.context mkItems with
  | .ok definitions =>
      definitions.length == 4 && !(definitions.take 1).any (·.2.isInternal) &&
        (definitions.drop 1).all (·.2.isInternal)
  | .error _ => false

end LeanCodegenTest.Header.OfBitVecUnit
