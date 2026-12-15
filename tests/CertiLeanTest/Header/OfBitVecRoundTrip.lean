/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.OfBitVecRoute
import CertiLeanTest.Header.OfBitVecSelection

/-!
# The `roundTrip` fixture of the `ofBitVec` call route

`roundTrip x = UInt8.ofBitVec x.toBitVec` has a scalar signature, unlike `ofBits`
(`CertiLeanTest.Header.FilteredHeader`, whose parameter is a `BitVec 8`), and calls the narrow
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
form over a runtime family, CertiLean/Runtime/Contract/OfBitVecRoute.lean), so no certify
verdict depends on it.
-/

namespace CertiLeanTest.Header.OfBitVecRoundTrip

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify.Calls

/-- `UInt8.ofBitVec` of `UInt8.toBitVec`: the identity on `UInt8`, through one call of
`lean_uint8_to_nat` and one of `lean_uint8_of_nat_mk`. -/
def roundTrip (x : UInt8) : UInt8 := UInt8.ofBitVec x.toBitVec

/-- `roundTrip` is the identity. -/
theorem roundTrip_eq (x : UInt8) : roundTrip x = x := rfl

/-- The argument of the `UInt8.ofBitVec` call of `roundTrip` is below `smallNatBound lean64`. -/
theorem roundTrip_small (x : UInt8) :
    x.toBitVec.toNat < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 := by
  rw [CertiLean.Runtime.smallNatBound_lean64]
  exact Nat.lt_of_lt_of_le x.toBitVec.isLt (by decide)

certilean_record roundTrip

kernel_eval roundTripEvaluation : Evaluation := evaluate Config.lp64 roundTrip.certified.record

/-- The stage facts of `roundTripEvaluation`. -/
theorem roundTripValid : roundTripEvaluation.Valid Config.lp64 roundTrip.certified.record :=
  evaluate_valid roundTripEvaluation_eq

/-- The typed sections built for the recording of `roundTrip`. -/
kernel_eval roundTripSections : CertiLean.EmitC.Clight.GeneratedSections :=
  CertiLean.EmitC.Clight.build roundTrip.certified.record.moduleName
    roundTrip.certified.record.emitEnvironment roundTrip.certified.record.localDeclarations

/-- The typed sections of `roundTripEvaluation` render to the initialization text of
`roundTrip`. -/
theorem roundTripRender :
    roundTripEvaluation.sections.render = roundTrip.certified.record.initializationText :=
  roundTripValid.render_eq_of_build roundTripSections_eq <| by
    simp only [roundTripSections, CertiLean.EmitC.Clight.GeneratedSections.render,
      CertiLean.EmitC.InitializationClight.Program.render,
      CertiLean.EmitC.InitializationClight.Section.render,
      CertiLean.EmitC.InitializationClight.importedDeclarationText,
      CertiLean.EmitC.InitializationClight.renderStatements,
      CertiLean.EmitC.InitializationClight.Statement.render,
      CertiLean.EmitC.Surface.Expr.render, CertiLean.EmitC.Surface.IntegerSuffix.render,
      List.map_cons, List.map_nil]
    decide +kernel

/-- `Evaluation.definedGlobalsTest` passes on `roundTripEvaluation` (the kernel evaluates it). -/
theorem roundTripDefinedGlobalsTest :
    Evaluation.definedGlobalsTest Config.lp64.context Config.lp64Facts.helpers
      Config.lp64Facts.header roundTripEvaluation = true := by
  decide +kernel

/-- The checks of `roundTrip` against the filtered LP64 header, and the `definesOnly` check. -/
theorem roundTripChecks :
    roundTripEvaluation.DefinedChecks Config.lp64Facts roundTrip.certified.record ∧
      Config.lp64Facts.header.definesOnly LP64ClightContext.context
        roundTripEvaluation.lowered.definitions Closing.definableHeaderNames = true :=
  Evaluation.definedChecks_of_definedGlobalsTest roundTripRender roundTripDefinedGlobalsTest

/-- The `filtered` input of `roundTrip` (`Closing.Input.ofDefinedChecks`). -/
noncomputable def roundTripInput : Closing.Input :=
  Closing.Input.ofDefinedChecks roundTrip.certified.record roundTripEvaluation roundTripValid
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
      CertiLean.Source.Model.prim :=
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
    ∀ d ∈ ([] : List (Lean.Compiler.LCNF.Decl .impure)), ∀ kind : CertiLean.Source.ScalarKind,
      CertiLean.Source.canonical d.name ≠ kind.ofBitVecName :=
  fun _ member => nomatch member

/-- The evaluation of `roundTrip` under `Config.lp64` and its filtered input. -/
def roundTripEvaluationM : MetaM (Evaluation × Expr) := do
  let recording ← CertiLean.Tactic.Certify.evalRecording
    ``CertiLeanTest.Header.OfBitVecRoundTrip.roundTrip.certified.record
  let .ok evaluation := evaluate Config.lp64 recording
    | throwError "the evaluation of roundTrip fails"
  return (evaluation, mkConst ``CertiLeanTest.Header.OfBitVecRoundTrip.roundTripInput)

open CertiLeanTest.Header.OfBitVecSelection in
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
    { name := `CertiLeanTest.Header.OfBitVecRoundTrip.slices, levelParams := [],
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
    { name := `CertiLeanTest.Header.OfBitVecRoundTrip.calls, levelParams := [], type, value }
  logInfo m!"call route: {← kernel callsDecl}"

end CertiLeanTest.Header.OfBitVecRoundTrip
