/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.FilteredInput
import LeanCodegen.EndToEnd.Closing.Ground
import LeanCodegen.Tactic.Codegen.Certify

/-!
# The filtered input of a unit that defines `lean_dec`

`ofBits` calls `UInt8.ofBitVec`, the C function `lean_uint8_of_nat_mk`. Its lowered unit under
`Config.lp64` defines the body of `lean_uint8_of_nat_mk` and the internal `lean_dec` that the body
calls (`ToClight.ofBitVecUnitDefinitions`); the LP64 header declares `lean_dec` external, so the
unit fails the tests of `Evaluation.globalsCheck` and has no `Evaluation.Checks`. Against the LP64
header without the declarations that the unit defines, it passes
`Evaluation.definedGlobalsTest`, and `Closing.Input.ofDefinedChecks` gives its `filtered` input,
whose header has every LP64 header declaration but the external `lean_dec`.

The tests below build that input by hand (the kernel checks the test and the lookups) and run
`certify_codegen ofBits`, which takes the same input in phase K
(`Evaluation.definedChecks_of_definedGlobalsTest_of_eq`) and certifies the unit: the contract route
selects `UInt8.ofBitVec` (`Calls.ofBitVecSelection`) and states the contract profile at the
filtered header (`ContractHeader.runtimeProfileOf`).
-/

namespace LeanCodegenTest.Header.FilteredHeader

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd

/-- `UInt8.ofBitVec` on a bit vector: one call of `lean_uint8_of_nat_mk`. -/
def ofBits (x : BitVec 8) : UInt8 := UInt8.ofBitVec x

record_codegen ofBits

kernel_eval ofBitsEvaluation : Evaluation := evaluate Config.lp64 ofBits.codegen.record

/-- The stage facts of `ofBitsEvaluation`. -/
theorem ofBitsValid : ofBitsEvaluation.Valid Config.lp64 ofBits.codegen.record :=
  evaluate_valid ofBitsEvaluation_eq

/-- The typed sections built for the recording of `ofBits`. -/
kernel_eval ofBitsSections : LeanCodegen.EmitC.Clight.GeneratedSections :=
  LeanCodegen.EmitC.Clight.build ofBits.codegen.record.moduleName
    ofBits.codegen.record.emitEnvironment ofBits.codegen.record.localDeclarations

/-- The typed sections of `ofBitsEvaluation` render to the initialization text of `ofBits`. -/
theorem ofBitsRender :
    ofBitsEvaluation.sections.render = ofBits.codegen.record.initializationText :=
  ofBitsValid.render_eq_of_build ofBitsSections_eq <| by
    simp only [ofBitsSections, LeanCodegen.EmitC.Clight.GeneratedSections.render,
      LeanCodegen.EmitC.InitializationClight.Program.render,
      LeanCodegen.EmitC.InitializationClight.Section.render,
      LeanCodegen.EmitC.InitializationClight.importedDeclarationText,
      LeanCodegen.EmitC.InitializationClight.renderStatements,
      LeanCodegen.EmitC.InitializationClight.Statement.render,
      LeanCodegen.EmitC.Surface.Expr.render, LeanCodegen.EmitC.Surface.IntegerSuffix.render,
      List.map_cons, List.map_nil]
    decide +kernel

-- The interpreter: the unit fails the first tests of `Evaluation.globalsCheck`, and passes
-- `Evaluation.definedGlobalsTest`.
#guard match evaluate Config.lp64 ofBits.codegen.record with
  | .ok evaluation =>
      (LeanCodegen.Tactic.Codegen.globalsRejection? evaluation false ``Config.lp64).isSome
  | .error _ => false

#guard match Config.lp64.header, Program.helperDefinitions Config.lp64.context,
    evaluate Config.lp64 ofBits.codegen.record with
  | .ok header, .ok helpers, .ok evaluation =>
      Evaluation.definedGlobalsTest Config.lp64.context helpers header evaluation
  | _, _, _ => false

/-- `Evaluation.definedGlobalsTest` passes on `ofBitsEvaluation` (the kernel evaluates it). -/
theorem ofBitsDefinedGlobalsTest :
    Evaluation.definedGlobalsTest Config.lp64.context Config.lp64Facts.helpers
      Config.lp64Facts.header ofBitsEvaluation = true := by
  decide +kernel

/-- The checks of `ofBits` against the filtered LP64 header, and the `definesOnly` check, from
`Evaluation.definedGlobalsTest`. -/
theorem ofBitsChecks :
    ofBitsEvaluation.DefinedChecks Config.lp64Facts ofBits.codegen.record ∧
      Config.lp64Facts.header.definesOnly LP64ClightContext.context
        ofBitsEvaluation.lowered.definitions Closing.definableHeaderNames = true :=
  Evaluation.definedChecks_of_definedGlobalsTest ofBitsRender ofBitsDefinedGlobalsTest

/-- The same checks by `Evaluation.definedChecks_of_definedGlobalsTest_of_eq`, the form phase K of
`certify_codegen` uses (there `e'` is the evaluation term of the kernel). -/
example :
    ofBitsEvaluation.DefinedChecks Config.lp64Facts ofBits.codegen.record ∧
      Config.lp64Facts.header.definesOnly LP64ClightContext.context
        ofBitsEvaluation.lowered.definitions Closing.definableHeaderNames = true :=
  Evaluation.definedChecks_of_definedGlobalsTest_of_eq ofBitsRender rfl ofBitsDefinedGlobalsTest

/-- The `filtered` input of `ofBits` (`Closing.Input.ofDefinedChecks`). -/
noncomputable def ofBitsInput : Closing.Input :=
  Closing.Input.ofDefinedChecks ofBits.codegen.record ofBitsEvaluation ofBitsValid
    ofBitsChecks.1 ofBitsChecks.2 0 (by decide +kernel)

example : ofBitsInput.filtered = true := rfl

example : ofBitsInput.filtered = true :=
  Closing.Input.ofDefinedChecks_filtered ofBits.codegen.record ofBitsEvaluation ofBitsValid
    ofBitsChecks.1 ofBitsChecks.2 0 (by decide +kernel)

/-- The identifier of `lean_dec`. -/
def decIdentifier : Clight.Ident := LP64ClightContext.sourceIdentifier "lean_dec"

/-- The LP64 header declares `lean_dec`. -/
example : (lp64Header.definitions.lookup decIdentifier).isSome = true := by
  decide +kernel

/-- The lowered unit of `ofBits` defines `lean_dec` as an internal function. -/
example :
    (ofBitsEvaluation.lowered.definitions.lookup decIdentifier).any (·.isInternal) = true := by
  decide +kernel

/-- The header of the filtered input of `ofBits` has no declaration at `lean_dec`. -/
example : (ofBitsInput.header.definitions.lookup decIdentifier).isNone = true := by
  decide +kernel

/-- The identifier of `lean_unbox`. -/
def unboxIdentifier : Clight.Ident := LP64ClightContext.sourceIdentifier "lean_unbox"

/-- The LP64 header declares `lean_unbox`. -/
theorem unboxLookup : (lp64Header.definitions.lookup unboxIdentifier).isSome = true := by
  decide +kernel

/-- The filtered input of `ofBits` keeps the LP64 declaration of `lean_unbox`
(`Closing.Input.header_mem_of_kept`, the membership the contract builders take for a filtered
input): its premises hold, `lean_unbox` is not defined by the lowered unit. -/
example :
    (unboxIdentifier, (lp64Header.definitions.lookup unboxIdentifier).get unboxLookup) ∈
      ofBitsInput.program.input.definitions :=
  Closing.Input.header_mem_of_kept ofBitsInput rfl (Option.eq_some_of_isSome unboxLookup)
    (by decide +kernel)

/-- The header of the filtered input has one definition fewer than the LP64 header: the filter
removes the external `lean_dec` only. -/
example : ofBitsInput.header.definitions.length + 1 = lp64Header.definitions.length := by
  decide +kernel

/-- The filtered input of `ofBits` has an initial memory (`Closing.Input.initialMemory_exists`) and
its header supplies the `lean_box` and literal boundaries (`Closing.Input.headerCertificates`). -/
example : (∃ memory, Global.initialMemory ofBitsInput.program.input = some memory) ∧
    Nonempty
        (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context
          ofBitsInput.header) ∧
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          ofBitsInput.header) :=
  ⟨ofBitsInput.initialMemory_exists, ofBitsInput.headerCertificates⟩

/-! `certify_codegen ofBits` passes phase K: the unit fails `Decision.globalsRejection?` under
`Config.lp64` (it defines `lean_dec`), passes `Evaluation.definedGlobalsTest`, and gets the
filtered input `Closing.Input.ofDefinedChecks`. The contract route selects the `UInt8.ofBitVec`
node (`Calls.ofBitVecSelection`: the lowered unit defines `lean_dec`, the slices of the
`lean_uint8_of_nat_mk` body are found, and the `lean_uint8_of_nat` node is among the `OfNat`
nodes), and states the body profile at the filtered header (`BodyProfile.withoutDefined`, by
`ContractHeader.runtimeProfileOf`), where the input's program certificate is stated. -/

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen ofBits

/-- The claim of `ofBits`: its Clight function refines its body under the contracts. -/
theorem ofBits_contractCallRefines :
    LeanCodegen.EndToEnd.ContractCallRefines ofBits.codegen.program ofBits.codegen.function
      ofBits.codegen.declaration ofBits.codegen.code :=
  ofBits.codegen.refines

/-- The input of the claim is the filtered input. -/
example : ofBits.codegen.input.filtered = true := rfl

/-! A closed term whose initializer calls `UInt64.ofBitVec` (`Float.Model.inf` again): its
unit declares `lean_uint64_of_nat_mk`, so its lowered unit defines the internal `lean_dec` and it
gets the filtered input. The once route states its body profiles (the dispatcher's and that of the
cold claim) at the filtered header (`Module.profileAtInput`), where the input's program certificate
is stated; with a profile at the LP64 header, `BodyModule.validate_sound` would leave the
elaborator to unfold the two headers, to the maximum recursion depth. -/

set_option compiler.postponeCompile false in
/-- A structure of this module with a `UInt64` field (`Float.Model` again). -/
structure OfBitVecModel where
  toBits : UInt64
  valid : True

set_option compiler.postponeCompile false in
/-- The model of an unpacked binary64 float (`Float.Model.pack` again). -/
def OfBitVecModel.pack (f : Float.Model.UnpackedFloat) : OfBitVecModel where
  toBits := UInt64.ofBitVec (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64 f)
  valid := trivial

set_option compiler.postponeCompile false in
/-- The positive infinity (`Float.Model.inf` again). -/
def ofBitVecInf : OfBitVecModel := OfBitVecModel.pack (.infinity .positive)

#guard_msgs (drop warning, drop info) in
certify_codegen ofBitVecInf

/-- The input of `ofBitVecInf` is the filtered input. -/
example : ofBitVecInf.codegen.input.filtered = true := rfl

/-- `ofBitVecInf` is certified: `certify_codegen` states its claim. -/
example := @ofBitVecInf.codegen.refines

end LeanCodegenTest.Header.FilteredHeader
