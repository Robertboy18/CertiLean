/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Byte.IndexRoute
import CertiLeanTest.CtorIdxCodeName

/-! # The safe and compiled constructor index functions -/

namespace CertiLeanTest.CtorIdxRecording

open Lean CertiLean.EndToEnd CertiLean.CompCert.V318 CtorIdxCodeName

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

run_cmd Elab.Command.liftTermElabM do
  match ← (CertiLean.Tactic.Certify.byteIndexRoute ``Color.ctorIdx ``Color.ctorIdx._impl).run with
  | .error rejection => throwError "{rejection.phase}: {rejection.reason}"
  | .ok certified =>
    let ns := ``Color.ctorIdx ++ `certified
    unless certified.kind == .refines && certified.refines == ns ++ `refines &&
        certified.total? == some (ns ++ `total) && certified.returnsValue? == some (ns ++ `returnsValue) &&
        certified.returns?.isNone do throwError "incorrect constructor-index certificate roles"
    let some ⟨.every, [.scalar], .taggedNat⟩ := certified.totalScope?
      | throwError "incorrect constructor-index total scope"
    let some claim := (← getEnv).find? (ns ++ `refines) | throwError "no refinement claim"
    unless claim.type.getAppFn.isConstOf ``Refines &&
        claim.type.appArg!.isConstOf ``CertiLean.Source.Model.ByteTagSound do
      throwError "the refinement claim is not under the byte laws"

private noncomputable abbrev prepared := Color.ctorIdx.certified.byteIndex

theorem safe_result (value : Color) :
    Returns Color.ctorIdx.certified.program Color.ctorIdx.certified.function [.uint8 value.ctorIdx.toUInt8]
      (.uint64 (Concrete.Runtime.taggedWord value.ctorIdx)) :=
  Color.ctorIdx.certified.returnsValue value

open CertiLean.Source.Claim Concrete in
theorem safe_total (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem Color.ctorIdx.certified.program runtime Color.ctorIdx.certified.function)
      (clightCallInputs Color.ctorIdx.certified.program runtime fun value : Color =>
        [scalarValue (.uint8 value.ctorIdx.toUInt8)])
      (clightValueOutputs Color.ctorIdx.certified.program runtime (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) Color.ctorIdx := Color.ctorIdx.certified.total runtime

-- The refinement claim at the source primitives, whose byte laws `prims_byteTagSound` proves.
example (runtime : Concrete.Runtime.Interface)
    (partialApply : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :=
  Color.ctorIdx.certified.refines runtime _ (CertiLean.Source.Model.prims_byteTagSound partialApply)

theorem same_program : prepared.certificate.program = prepared.linked.program.input := rfl

example : (ByteIndex.select? prepared.evaluation ``Color.ctorIdx).isNone := by decide +kernel

example : (ByteIndex.select? { prepared.evaluation with
    definitions := prepared.candidate.row :: prepared.evaluation.definitions } ``Color.ctorIdx._impl).isNone :=
  by decide +kernel

end CertiLeanTest.CtorIdxRecording
