/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Certify.ArrayCall

/-!
# The call step of `Array.size` at an extended runtime

The premise `includes` of `Tactic.Certify.ArrayCall.keptCallee_callRunAt` holds at every runtime
that extends a base runtime by the calls of the contracts of the table `ArrayCall.arrayEntries`
(`ContractLayer.includesOf_union`), so the theorem applies there to every source step of
`Array.size`, at the tie of the array route without the string tie (`RouteTie False`).
-/

namespace CertiLeanTest.Header.ArraySizeCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify.ArrayCall

/-- `keptCallee_callRunAt` at `Array.size` at the runtime that extends `base` by the calls of
`arrayEntries`, for every source step of `Array.size`. -/
example {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    (base : Runtime.Interface) (ghost : MpzGhost) {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .size values state finalState result) :
    FundefCallRunAt (RouteTie False) program
      (externalUnion base (ContractLayer.Call arrayEntries ghost base)) projectionIds
      (callee .size) (calleeParameters .size) (fun _ => True)
      (presentBy ArrayOp.size.dropped values) state finalState result := by
  exact keptCallee_callRunAt (ContractLayer.includesOf_union _ base ghost) .size rfl
    (fun tie => tie.1) (fun string => absurd string (by decide)) step trivial

end CertiLeanTest.Header.ArraySizeCall
