/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Contract.Nodes
import CertiLean.Tactic.Certify.Calls.OfBitVec
import CertiLean.Contract.Rows.Nat.CallDropsModule

/-! # Scalar decrement wrappers over the Nat external table -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC CertiLean.Tactic.Header

/-- Preserve the Nat table and add a checked decrement when the lowered
unit implements the scalar guard but calls the LP64 heap helper. -/
noncomputable def BodyProfile.natCallMixedAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) (names : (program.input.definitions.map Prod.fst).Nodup)
    (ids : CtorReleaseHeaderClight.Identifiers) (site : DecRef.CheckedSite program ids)
    (helper : DecRef.ExternalHeader program ids) :
    BodyProfile program
      (ContractLayer.extend (NatExternal.extend (EndToEnd.dispatcher program) ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  let layers : DataRuntimeIncludes
      (ContractLayer.extend (NatExternal.extend (EndToEnd.dispatcher program) ghost) ghost)
      program EndToEnd.dispatcherIds :=
    (((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _).lift _
  { BodyProfile.natCallAt program globals ghost names with
    mixedDec := some ⟨⟨ids, layers.isScalar, layers.refCount, site, helper⟩⟩ }

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Reuse the two checked wrapper memberships of the conversion slice.
The external helper must additionally survive filtering in this program. -/
def OfBitVecNode.mixedRuntimeProfile (node : OfBitVecNode)
    (input member program globals entry entryHeap names : Expr) : MetaM (Expr × Expr) := do
  let ghost := mkApp (mkConst ``MpzGhost.headed)
    (mkApp2 (mkConst ``MpzGhost.withMalloc) entry entryHeap)
  let base ← mkAppM ``CertiLean.Tactic.Header.NatExternal.extend
    #[mkApp (mkConst ``EndToEnd.dispatcher) program, ghost]
  let runtime ← mkAppM ``ContractLayer.extend #[base, ghost]
  let ids := node.decIds
  let p := ids.projection
  let callFresh ← identifierNeProof p.callTemporary p.objectParameter
  let scalarFresh ← identifierNeProof ids.isScalar p.objectParameter
  let site := mkAppN (mkConst ``DecRef.CheckedSite.mk)
    #[program, quote ids,
      ← mkEqRefl (mkApp (mkConst ``RuntimeHeaderClight.objectPointerType)
        (mkConst ``LP64ClightContext.context)),
      ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.Ident) (quote ids.dec)),
      node.decMember, node.decIsScalarMember, callFresh, scalarFresh]
  let helper ← headerMember input ids.decRef (.function
    (GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef ids
      (DecRefRuntimeLayer.external LP64ClightContext.context)))
  let deps := mkAppN (mkConst ``DecRef.ExternalHeader.mk)
    #[program, quote ids, names, node.decIsScalarMember, helper, callFresh, scalarFresh,
      ← identifierNeProof ids.decRef p.objectParameter]
  let profile := mkAppN (mkConst ``BodyProfile.natCallMixedAt)
    #[program, globals, ghost, names, quote ids, site, deps]
  return (runtime, ← Module.profileAtInput member profile)

end CertiLean.Tactic.Certify.Calls
