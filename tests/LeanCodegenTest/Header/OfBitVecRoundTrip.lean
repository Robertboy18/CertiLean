/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract.OfBitVecRoute
import LeanCodegenTest.Header.OfBitVecSelection

/-!
# The `roundTrip` fixture of the `ofBitVec` call route

`roundTrip x = UInt8.ofBitVec x.toBitVec` has a scalar signature, unlike `ofBits`
(`LeanCodegenTest.Header.FilteredHeader`, whose parameter is a `BitVec 8`), and calls the narrow
conversion `UInt8.toBitVec` (`lean_uint8_to_nat`) and `UInt8.ofBitVec` (`lean_uint8_of_nat_mk`).
Its lowered unit under `Config.lp64` defines `lean_uint8_of_nat_mk` and the internal `lean_dec`, so
it has the `filtered` input `Closing.Input.ofDefinedChecks`, built here as for `ofBits`.

* The node family of the five widths, from one table (`Contract.OfNat.kinds`): at
  `roundTripInput`, `Calls.ofBitVecNodes` selects `uint8` alone with the name `UInt8.ofBitVec`, and
  the kernel accepts the slices of that selection and the call-route refinement
  `Contract.OfBitVec.callsRefine_ofBitVec` over them at every runtime
  `ContractLayer.extend (IsScalarRuntimeLayer.extend base) ghost`.
* `callsRefine_ofBitVec_slicesProgram`: the premises of `callsRefine_ofBitVec` hold together at
  every kind of the table (`Contract.OfBitVec.ofBitVecSlicesProgram`), every base runtime and every
  ghost (non-vacuity).
* `roundTrip_small`: the argument of the `UInt8.ofBitVec` call of `roundTrip` is below
  `smallNatBound lean64` at every `x`, so the small domain of the source step
  (`Source.Model.Prim.uintOfBitVec`) holds at every argument of `roundTrip`.

No route uses the call-route refinement (a filtered total through these functions needs an Entry
form over a runtime family, LeanCodegen/Runtime/Contract/OfBitVecRoute.lean), so no certify
verdict depends on it.
-/

namespace LeanCodegenTest.Header.OfBitVecRoundTrip

open Lean Meta
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen.Calls

/-- `UInt8.ofBitVec` of `UInt8.toBitVec`: the identity on `UInt8`, through one call of
`lean_uint8_to_nat` and one of `lean_uint8_of_nat_mk`. -/
def roundTrip (x : UInt8) : UInt8 := UInt8.ofBitVec x.toBitVec

/-- `roundTrip` is the identity. -/
theorem roundTrip_eq (x : UInt8) : roundTrip x = x := rfl

/-- The argument of the `UInt8.ofBitVec` call of `roundTrip` is below `smallNatBound lean64`. -/
theorem roundTrip_small (x : UInt8) :
    x.toBitVec.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 := by
  rw [LeanCodegen.Runtime.smallNatBound_lean64]
  exact Nat.lt_of_lt_of_le x.toBitVec.isLt (by decide)

record_codegen roundTrip

kernel_eval roundTripEvaluation : Evaluation := evaluate Config.lp64 roundTrip.codegen.record

/-- The stage facts of `roundTripEvaluation`. -/
theorem roundTripValid : roundTripEvaluation.Valid Config.lp64 roundTrip.codegen.record :=
  evaluate_valid roundTripEvaluation_eq

/-- The typed sections built for the recording of `roundTrip`. -/
kernel_eval roundTripSections : LeanCodegen.EmitC.Clight.GeneratedSections :=
  LeanCodegen.EmitC.Clight.build roundTrip.codegen.record.moduleName
    roundTrip.codegen.record.emitEnvironment roundTrip.codegen.record.localDeclarations

/-- The typed sections of `roundTripEvaluation` render to the initialization text of
`roundTrip`. -/
theorem roundTripRender :
    roundTripEvaluation.sections.render = roundTrip.codegen.record.initializationText :=
  roundTripValid.render_eq_of_build roundTripSections_eq <| by
    simp only [roundTripSections, LeanCodegen.EmitC.Clight.GeneratedSections.render,
      LeanCodegen.EmitC.InitializationClight.Program.render,
      LeanCodegen.EmitC.InitializationClight.Section.render,
      LeanCodegen.EmitC.InitializationClight.importedDeclarationText,
      LeanCodegen.EmitC.InitializationClight.renderStatements,
      LeanCodegen.EmitC.InitializationClight.Statement.render,
      LeanCodegen.EmitC.Surface.Expr.render, LeanCodegen.EmitC.Surface.IntegerSuffix.render,
      List.map_cons, List.map_nil]
    decide +kernel

/-- `Evaluation.definedGlobalsTest` passes on `roundTripEvaluation` (the kernel evaluates it). -/
theorem roundTripDefinedGlobalsTest :
    Evaluation.definedGlobalsTest Config.lp64.context Config.lp64Facts.helpers
      Config.lp64Facts.header roundTripEvaluation = true := by
  decide +kernel

/-- The checks of `roundTrip` against the filtered LP64 header, and the `definesOnly` check. -/
theorem roundTripChecks :
    roundTripEvaluation.DefinedChecks Config.lp64Facts roundTrip.codegen.record ∧
      Config.lp64Facts.header.definesOnly LP64ClightContext.context
        roundTripEvaluation.lowered.definitions Closing.definableHeaderNames = true :=
  Evaluation.definedChecks_of_definedGlobalsTest roundTripRender roundTripDefinedGlobalsTest

/-- The `filtered` input of `roundTrip` (`Closing.Input.ofDefinedChecks`). -/
noncomputable def roundTripInput : Closing.Input :=
  Closing.Input.ofDefinedChecks roundTrip.codegen.record roundTripEvaluation roundTripValid
    roundTripChecks.1 roundTripChecks.2 0 (by decide +kernel)

example : roundTripInput.filtered = true := rfl

/-- **Non-vacuity of the call-route refinement at every width of the table.** The premises of
`Contract.OfBitVec.callsRefine_ofBitVec` hold together: at `Contract.OfBitVec.ofBitVecSlicesProgram`
with every kind selected (`Contract.OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram`), at the runtime
`ContractLayer.extend (IsScalarRuntimeLayer.extend base) ghost` of every base runtime and ghost. -/
theorem callsRefine_ofBitVec_slicesProgram (base : Runtime.Interface) (ghost : MpzGhost)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefine Contract.OfBitVec.ofBitVecSlicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) ghost) projectionIds []
      (Contract.OfBitVec.ofBitVecFunctions (fun _ => true) (fun _ => OfNatClight.sliceIdentifiers)
        Contract.OfBitVec.mkIdentifiers)
      LeanCodegen.Source.Model.prim :=
  Contract.OfBitVec.callsRefine_ofBitVec
    (fun kind _ => Contract.OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram kind)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includes_extend _ ghost)
    (Contract.OfBitVec.canonical_ne_ofBitVecName fun _ member => nomatch member)

/-- The runtime `ContractLayer.extend (IsScalarRuntimeLayer.extend base) ghost` includes the adapted
`lean_is_scalar`. -/
theorem isScalar_extend (base : Runtime.Interface) (ghost : MpzGhost) :
    IsScalarRuntimeLayer.Includes
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) ghost) :=
  (IsScalarRuntimeLayer.includes_extend base).lift _

/-- The empty module declares no `ofBitVec` extern. -/
theorem nil_undeclared :
    ∀ d ∈ ([] : List (Lean.Compiler.LCNF.Decl .impure)), ∀ kind : LeanCodegen.Source.ScalarKind,
      LeanCodegen.Source.canonical d.name ≠ kind.ofBitVecName :=
  fun _ member => nomatch member

/-- The evaluation of `roundTrip` under `Config.lp64` and its filtered input. -/
def roundTripEvaluationM : MetaM (Evaluation × Expr) := do
  let recording ← LeanCodegen.Tactic.Codegen.evalRecording
    ``LeanCodegenTest.Header.OfBitVecRoundTrip.roundTrip.codegen.record
  let .ok evaluation := evaluate Config.lp64 recording
    | throwError "the evaluation of roundTrip fails"
  return (evaluation, mkConst ``LeanCodegenTest.Header.OfBitVecRoundTrip.roundTripInput)

open LeanCodegenTest.Header.OfBitVecSelection in
/--
info: selected: [0] [[UInt8.ofBitVec]]
---
info: slices: accepted
---
info: call route: accepted
-/
#guard_msgs in
run_meta do
  let (evaluation, input) ← roundTripEvaluationM
  let nodes ← ofBitVecNodes evaluation input false (← ofNatNodes evaluation input false)
  logInfo m!"selected: {summary nodes}"
  let program := mkApp (mkConst ``Closing.Input.program) input
  let namesNodup ← mkAppOptM ``Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) input]
  let (selected, ids, mk, decIds, slices) ← ofBitVecSelection nodes program namesNodup
  let slicesType ← instantiateMVars (← inferType slices)
  let slicesDecl : Declaration := .thmDecl
    { name := `LeanCodegenTest.Header.OfBitVecRoundTrip.slices, levelParams := [],
      type := slicesType, value := slices }
  logInfo m!"slices: {← kernel slicesDecl}"
  -- `callsRefine_ofBitVec` over the selection at every base runtime and ghost, for no declaration
  let (type, value) ← withLocalDeclD `base (mkConst ``Runtime.Interface) fun base =>
    withLocalDeclD `ghost (mkConst ``MpzGhost) fun ghost =>
    withLocalDeclD `projectionIds (mkConst ``ProjectionHeaderClight.Identifiers) fun pids => do
      let scalarBase := mkApp (mkConst ``IsScalarRuntimeLayer.extend) base
      let value ← mkAppOptM ``Contract.OfBitVec.callsRefine_ofBitVec
        #[program, mkApp2 (mkConst ``ContractLayer.extend) scalarBase ghost, selected, ids, mk,
          decIds, slices, mkApp2 (mkConst ``isScalar_extend) base ghost, ghost,
          mkApp2 (mkConst ``ContractLayer.includes_extend) scalarBase ghost, pids, none,
          mkConst ``nil_undeclared]
      let type ← instantiateMVars (← inferType value)
      return (← mkForallFVars #[base, ghost, pids] type, ← mkLambdaFVars #[base, ghost, pids] value)
  let callsDecl : Declaration := .thmDecl
    { name := `LeanCodegenTest.Header.OfBitVecRoundTrip.calls, levelParams := [], type, value }
  logInfo m!"call route: {← kernel callsDecl}"

end LeanCodegenTest.Header.OfBitVecRoundTrip
